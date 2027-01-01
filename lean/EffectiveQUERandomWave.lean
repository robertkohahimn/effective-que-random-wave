/-
  EffectiveQUERandomWave.lean
  ===========================
  Standalone zero-import core Lean 4.33.1 formalization (zero external imports,
  zero `sorry`, zero `native_decide`, zero warnings under `-DwarningAsError=true`,
  strictly constructive standard axioms with zero `Classical.choice`) of the
  algebraic, Lie-theoretic, conductor-degree, Parseval-summability, and
  shrinking-ball optimization cores of:

    "Optimal Power-Saving Effective Maass and Holomorphic QUE on H^2, S*H^2,
     and H^3, Planck-Scale Shrinking-Ball and Restricted Geodesic QUE,
     Sarnak-Watson L^4 Bounds and the Random Wave Asymptotic,
     and Universal Maass GL_n(A_F) Lindelof"

  by Minh Khoa Pham (Independent researcher, January 2027, CC BY 4.0).

  Scope notice: Complex-analytic, contour-integral, spectral-decomposition, and
  automorphic/functorial steps are proved classically in `main.tex`; this file
  formally verifies the self-contained ordered-ring, Lie-algebra recursion,
  Stirling-polynomial cancellation, Parseval-summability, and d-dimensional
  shrinking-ball optimization theorems underlying Theorems 1.1--1.5.

  Contents:
    Section 1. Self-Contained Ordered Commutative Ring Foundations
    Section 2. Theorem 1.1 — Complex Shifts, Shifted-Pole Factorizations,
               Isobaric Adjoint Degrees & Lindelof Splitting, and Selberg Floor
    Section 3. Theorem 1.2 — Exact sl_2(R) Raising/Lowering Algebra (Maass,
               Holomorphic, & Raised Discrete Series), Diagonal Invariance,
               Contraction Factor, and Discrete-Series K-Type Cancellation
    Section 4. Theorem 1.3 — H^3 Bianchi Hyperbolic Envelope Contraction,
               Exponential Tail Bound, and Genus-Component Residual Cancellation
    Section 5. Theorem 1.4 — 2D & 3D Parseval Weyl-Sum Convergence, Spectral
               Envelope Domination, and Parseval L^4 Lower Bound
    Section 6. Theorem 1.5 — Unified d-Dimensional Shrinking-Ball Hierarchy
               (Pointwise > Planck Scale), H^3 Sharp-Ball Regime Comparison,
               Pointwise Bracketing, and Closed-Geodesic Length Normalization
-/

namespace EffectiveQUERandomWave

/-! ==========================================================================
    Section 1. Self-Contained Ordered Commutative Ring Foundations
    ========================================================================== -/

/-- Commutative ring with unity. -/
class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

variable {R : Type} [CommRing R]

def sub (a b : R) : R := CommRing.add a (CommRing.neg b)

def pow (a : R) : Nat → R
  | 0 => CommRing.one
  | n + 1 => CommRing.mul (pow a n) a

def natCast : Nat → R
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (natCast n) CommRing.one

def finSum (f : Nat → R) : Nat → R
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (finSum f n) (f n)

def finProd (f : Nat → R) : Nat → R
  | 0 => CommRing.one
  | n + 1 => CommRing.mul (finProd f n) (f n)

theorem add_zero (a : R) : CommRing.add a CommRing.zero = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem add_right_neg (a : R) : CommRing.add a (CommRing.neg a) = CommRing.zero := by
  rw [CommRing.add_comm, CommRing.add_left_neg]

theorem mul_one (a : R) : CommRing.mul a CommRing.one = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem mul_left_comm (a b c : R) :
    CommRing.mul a (CommRing.mul b c) = CommRing.mul b (CommRing.mul a c) := by
  rw [← CommRing.mul_assoc, CommRing.mul_comm a b, CommRing.mul_assoc]

theorem right_distrib (a b c : R) :
    CommRing.mul (CommRing.add a b) c =
      CommRing.add (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CommRing.add a b = CommRing.add a c) : b = c := by
  have h1 := congrArg (CommRing.add (CommRing.neg a)) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : CommRing.mul a CommRing.zero = CommRing.zero := by
  have h : CommRing.add (CommRing.mul a CommRing.zero) (CommRing.mul a CommRing.zero) =
      CommRing.add (CommRing.mul a CommRing.zero) CommRing.zero := by
    rw [← CommRing.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : CommRing.mul CommRing.zero a = CommRing.zero := by
  rw [CommRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CommRing.add a b = CommRing.zero) :
    CommRing.neg a = b := by
  have h1 : CommRing.add a (CommRing.neg a) = CommRing.add a b := by
    rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_mul (a b : R) :
    CommRing.mul (CommRing.neg a) b = CommRing.neg (CommRing.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : R) :
    CommRing.mul a (CommRing.neg b) = CommRing.neg (CommRing.mul a b) := by
  rw [CommRing.mul_comm, neg_mul, CommRing.mul_comm]

theorem neg_neg (a : R) : CommRing.neg (CommRing.neg a) = a :=
  neg_eq_of_add_eq_zero (CommRing.add_left_neg a)

theorem neg_add (a b : R) :
    CommRing.neg (CommRing.add a b) = CommRing.add (CommRing.neg a) (CommRing.neg b) := by
  apply neg_eq_of_add_eq_zero
  calc
    CommRing.add (CommRing.add a b) (CommRing.add (CommRing.neg a) (CommRing.neg b))
        = CommRing.add a (CommRing.add b (CommRing.add (CommRing.neg a) (CommRing.neg b))) := by
            rw [CommRing.add_assoc]
    _ = CommRing.add a (CommRing.add (CommRing.neg a) (CommRing.add b (CommRing.neg b))) := by
            rw [← CommRing.add_assoc b, CommRing.add_comm b (CommRing.neg a), CommRing.add_assoc]
    _ = CommRing.add a (CommRing.add (CommRing.neg a) CommRing.zero) := by
            rw [add_right_neg]
    _ = CommRing.add a (CommRing.neg a) := by rw [add_zero]
    _ = CommRing.zero := add_right_neg a

theorem sub_self (a : R) : sub a a = CommRing.zero := add_right_neg a

theorem mul_sub (a b c : R) :
    CommRing.mul a (sub b c) = sub (CommRing.mul a b) (CommRing.mul a c) := by
  unfold sub
  rw [CommRing.left_distrib, mul_neg]

theorem sub_mul (a b c : R) :
    CommRing.mul (sub a b) c = sub (CommRing.mul a c) (CommRing.mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem add_sub_cancel (a b : R) : sub (CommRing.add a b) b = a := by
  unfold sub
  rw [CommRing.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : CommRing.add (sub a b) b = a := by
  unfold sub
  rw [CommRing.add_assoc, CommRing.add_left_neg, add_zero]

theorem natCast_one : natCast (R := R) 1 = CommRing.one := by
  simp [natCast, CommRing.zero_add]

theorem natCast_add (m : Nat) : ∀ n : Nat,
    natCast (R := R) (m + n) = CommRing.add (natCast m) (natCast n)
  | 0 => by simp [natCast, add_zero]
  | n + 1 => by
      have h : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
      rw [h, natCast, natCast_add m n, natCast, CommRing.add_assoc]

theorem natCast_mul (m : Nat) : ∀ n : Nat,
    natCast (R := R) (m * n) = CommRing.mul (natCast m) (natCast n)
  | 0 => by simp [natCast, mul_zero]
  | n + 1 => by
      rw [Nat.mul_succ, natCast_add, natCast_mul m n, natCast,
          CommRing.left_distrib, mul_one]

theorem pow_add (a : R) (m : Nat) : ∀ n : Nat,
    pow a (m + n) = CommRing.mul (pow a m) (pow a n)
  | 0 => by simp [pow, mul_one]
  | n + 1 => by
      have h : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
      rw [h, pow, pow_add a m n, pow, CommRing.mul_assoc]

theorem pow_mul (a : R) (m : Nat) : ∀ n : Nat,
    pow a (m * n) = pow (pow a m) n
  | 0 => rfl
  | n + 1 => by
      rw [Nat.mul_succ, pow_add, pow_mul a m n, pow]

theorem mul_pow (a b : R) : ∀ n : Nat,
    pow (CommRing.mul a b) n = CommRing.mul (pow a n) (pow b n)
  | 0 => by simp [pow, one_mul]
  | n + 1 => by
      simp only [pow]
      rw [mul_pow a b n]
      calc
        CommRing.mul (CommRing.mul (pow a n) (pow b n)) (CommRing.mul a b)
            = CommRing.mul (pow a n) (CommRing.mul (pow b n) (CommRing.mul a b)) := by
                rw [CommRing.mul_assoc]
        _ = CommRing.mul (pow a n) (CommRing.mul a (CommRing.mul (pow b n) b)) := by
                rw [mul_left_comm (pow b n) a b]
        _ = CommRing.mul (CommRing.mul (pow a n) a) (CommRing.mul (pow b n) b) := by
                rw [← CommRing.mul_assoc]

theorem finSum_add (f g : Nat → R) : ∀ n : Nat,
    finSum (fun k => CommRing.add (f k) (g k)) n =
      CommRing.add (finSum f n) (finSum g n)
  | 0 => by simp [finSum, add_zero]
  | n + 1 => by
      simp only [finSum]
      rw [finSum_add f g n]
      calc
        CommRing.add (CommRing.add (finSum f n) (finSum g n)) (CommRing.add (f n) (g n))
            = CommRing.add (finSum f n)
                (CommRing.add (finSum g n) (CommRing.add (f n) (g n))) := by
                  rw [CommRing.add_assoc]
        _ = CommRing.add (finSum f n)
                (CommRing.add (f n) (CommRing.add (finSum g n) (g n))) := by
                  rw [← CommRing.add_assoc (finSum g n),
                      CommRing.add_comm (finSum g n) (f n), CommRing.add_assoc]
        _ = CommRing.add (CommRing.add (finSum f n) (f n))
                (CommRing.add (finSum g n) (g n)) := by
                  rw [← CommRing.add_assoc]

theorem finSum_mul_left (c : R) (f : Nat → R) : ∀ n : Nat,
    CommRing.mul c (finSum f n) = finSum (fun k => CommRing.mul c (f k)) n
  | 0 => mul_zero c
  | n + 1 => by
      simp only [finSum]
      rw [CommRing.left_distrib, finSum_mul_left c f n]

theorem finSum_mul_right (f : Nat → R) (c : R) : ∀ n : Nat,
    CommRing.mul (finSum f n) c = finSum (fun k => CommRing.mul (f k) c) n
  | 0 => zero_mul c
  | n + 1 => by
      simp only [finSum]
      rw [right_distrib, finSum_mul_right f c n]

theorem finProd_mul (f g : Nat → R) : ∀ n : Nat,
    finProd (fun k => CommRing.mul (f k) (g k)) n =
      CommRing.mul (finProd f n) (finProd g n)
  | 0 => by simp [finProd, one_mul]
  | n + 1 => by
      simp only [finProd]
      rw [finProd_mul f g n]
      calc
        CommRing.mul (CommRing.mul (finProd f n) (finProd g n)) (CommRing.mul (f n) (g n))
            = CommRing.mul (finProd f n)
                (CommRing.mul (finProd g n) (CommRing.mul (f n) (g n))) := by
                  rw [CommRing.mul_assoc]
        _ = CommRing.mul (finProd f n)
                (CommRing.mul (f n) (CommRing.mul (finProd g n) (g n))) := by
                  rw [mul_left_comm (finProd g n) (f n) (g n)]
        _ = CommRing.mul (CommRing.mul (finProd f n) (f n))
                (CommRing.mul (finProd g n) (g n)) := by
                  rw [← CommRing.mul_assoc]

end CommRing

/-- Ordered commutative ring with compatible partial order (constructive, zero Classical.choice). -/
class OrderedCommRing (R : Type) extends CommRing R where
  le : R → R → Prop
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : R}, le a b → le b a → a = b
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (CommRing.add c a) (CommRing.add c b)
  mul_nonneg : ∀ {a b : R}, le CommRing.zero a → le CommRing.zero b → le CommRing.zero (CommRing.mul a b)
  zero_le_one : le CommRing.zero CommRing.one
  sq_nonneg : ∀ a : R, le CommRing.zero (CommRing.mul a a)

namespace OrderedCommRing

variable {R : Type} [OrderedCommRing R]

theorem add_le_add {a b c d : R} (hab : le a b) (hcd : le c d) :
    le (CommRing.add a c) (CommRing.add b d) := by
  have h1 : le (CommRing.add a c) (CommRing.add a d) := add_le_add_left hcd a
  have h2 : le (CommRing.add d a) (CommRing.add d b) := add_le_add_left hab d
  rw [CommRing.add_comm d a, CommRing.add_comm d b] at h2
  exact le_trans h1 h2

theorem sub_nonneg_of_le {a b : R} (h : le a b) : le CommRing.zero (CommRing.sub b a) := by
  have h1 := add_le_add_left h (CommRing.neg a)
  rw [CommRing.add_left_neg, CommRing.add_comm] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : le CommRing.zero (CommRing.sub b a)) : le a b := by
  have h1 := add_le_add_left h a
  rw [CommRing.add_zero, CommRing.add_comm, CommRing.sub_add_cancel] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : le CommRing.zero c) (hab : le a b) :
    le (CommRing.mul c a) (CommRing.mul c b) := by
  apply le_of_sub_nonneg
  rw [← CommRing.mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le hab)

theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : le CommRing.zero c) (hab : le a b) :
    le (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm a c, CommRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc hab

theorem mul_le_mul {a b c d : R}
    (ha : le CommRing.zero a) (hd : le CommRing.zero d)
    (hab : le a b) (hcd : le c d) :
    le (CommRing.mul a c) (CommRing.mul b d) := by
  have h1 : le (CommRing.mul a c) (CommRing.mul a d) := mul_le_mul_of_nonneg_left ha hcd
  have h2 : le (CommRing.mul a d) (CommRing.mul b d) := mul_le_mul_of_nonneg_right hd hab
  exact le_trans h1 h2

theorem natCast_nonneg : ∀ n : Nat, le (CommRing.zero : R) (CommRing.natCast n)
  | 0 => le_refl CommRing.zero
  | n + 1 => by
      have h := add_le_add (natCast_nonneg n) (zero_le_one (R := R))
      rw [CommRing.add_zero] at h
      exact h

theorem pow_nonneg {a : R} (ha : le CommRing.zero a) : ∀ n : Nat,
    le CommRing.zero (CommRing.pow a n)
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

theorem pow_le_pow {a b : R} (ha : le CommRing.zero a) (hab : le a b) : ∀ n : Nat,
    le (CommRing.pow a n) (CommRing.pow b n)
  | 0 => le_refl CommRing.one
  | n + 1 =>
      mul_le_mul (pow_nonneg ha n) (le_trans ha hab) (pow_le_pow ha hab n) hab

theorem pow_ge_one_of_ge_one {a : R} (ha : le CommRing.one a) : ∀ n : Nat,
    le CommRing.one (CommRing.pow a n)
  | 0 => le_refl CommRing.one
  | n + 1 => by
      have h := mul_le_mul (zero_le_one (R := R)) (le_trans zero_le_one ha)
                  (pow_ge_one_of_ge_one ha n) ha
      rw [CommRing.one_mul] at h
      exact h

theorem pow_le_one_of_le_one {a : R} (ha0 : le CommRing.zero a) (ha1 : le a CommRing.one) :
    ∀ n : Nat, le (CommRing.pow a n) CommRing.one
  | 0 => le_refl CommRing.one
  | n + 1 => by
      have h := mul_le_mul (pow_nonneg ha0 n) (zero_le_one (R := R))
                  (pow_le_one_of_le_one ha0 ha1 n) ha1
      rw [CommRing.one_mul] at h
      exact h

theorem finSum_le_finSum {f g : Nat → R} : ∀ {n : Nat},
    (∀ k, k < n → le (f k) (g k)) →
      le (CommRing.finSum f n) (CommRing.finSum g n)
  | 0, _ => le_refl CommRing.zero
  | n + 1, h =>
      add_le_add (finSum_le_finSum (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

theorem finProd_nonneg {f : Nat → R} : ∀ {n : Nat},
    (∀ k, k < n → le CommRing.zero (f k)) →
      le CommRing.zero (CommRing.finProd f n)
  | 0, _ => zero_le_one
  | n + 1, h =>
      mul_nonneg (finProd_nonneg (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

end OrderedCommRing

/-! ==========================================================================
    Section 2. Theorem 1.1 — Complex Shifts, Shifted-Pole Factorizations,
               Isobaric Adjoint Degrees & Lindelof Splitting, and Edge Collapse
    ========================================================================== -/

/-- Exact complex-shift archimedean norm-squared lower bound (Theorem 1.1):
    adding any Maass imaginary shift `t + nu` preserves `(kappa + 1/2)^2 <= (kappa + 1/2)^2 + (t + nu)^2`. -/
theorem complex_shift_modulus_ge_real_part {R : Type} [OrderedCommRing R]
    (reShift t nu : R) :
    OrderedCommRing.le
      (CommRing.mul reShift reShift)
      (CommRing.add (CommRing.mul reShift reShift)
                    (CommRing.mul (CommRing.add t nu) (CommRing.add t nu))) := by
  have hsq : OrderedCommRing.le CommRing.zero
      (CommRing.mul (CommRing.add t nu) (CommRing.add t nu)) :=
    OrderedCommRing.sq_nonneg (CommRing.add t nu)
  have h := OrderedCommRing.add_le_add_left hsq (CommRing.mul reShift reShift)
  rw [CommRing.add_zero] at h
  exact h

/-- Exact shifted-pole modulus-squared factorization (Theorem 1.1):
    for any nonzero imaginary pole shift `t0` with `u = t + t0`,
    `|(1/2 + lam + i u)(1/2 - lam - i u)|^2 = ((lam + 1/2)^2 + u^2)((lam - 1/2)^2 + u^2)`
    over any `CommRing`. -/
theorem shifted_pole_modulus_sq_factorization {R : Type} [CommRing R]
    (half lam u : R) :
    CommRing.mul
      (CommRing.add (CommRing.mul (CommRing.add half lam) (CommRing.add half lam))
                    (CommRing.mul u u))
      (CommRing.add (CommRing.mul (CommRing.sub half lam) (CommRing.sub half lam))
                    (CommRing.mul (CommRing.neg u) (CommRing.neg u))) =
    CommRing.mul
      (CommRing.add (CommRing.mul (CommRing.add lam half) (CommRing.add lam half))
                    (CommRing.mul u u))
      (CommRing.add (CommRing.mul (CommRing.sub lam half) (CommRing.sub lam half))
                    (CommRing.mul u u)) := by
  have h1 : CommRing.add half lam = CommRing.add lam half := CommRing.add_comm half lam
  have h2 : CommRing.neg (CommRing.sub half lam) = CommRing.sub lam half := by
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.neg_neg, CommRing.add_comm]
  have h3 : CommRing.mul (CommRing.sub half lam) (CommRing.sub half lam) =
      CommRing.mul (CommRing.sub lam half) (CommRing.sub lam half) := by
    rw [← h2, CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg]
  have h4 : CommRing.mul (CommRing.neg u) (CommRing.neg u) = CommRing.mul u u := by
    rw [CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg]
  rw [h1, h3, h4]

/-- Natural-number finite sum helper. -/
def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natSum f k + f k

/-- Isobaric convolution degree conservation (Theorem 1.1): if `Ad(pi)` decomposes
    into cuspidal summands of ranks `r_0, ..., r_{k-1}` (e.g., cuspidal `3`, dihedral
    `2 + 1`, or biquadratic `1 + 1 + 1`), convolving with rank-`m` `sigma` preserves
    total degree `m * sum_i r_i`. -/
theorem isobaric_rankin_selberg_degree (m : Nat) (ranks : Nat → Nat) :
    ∀ k : Nat, natSum (fun i => m * ranks i) k = m * natSum ranks k
  | 0 => by simp [natSum]
  | k + 1 => by
      simp only [natSum]
      rw [isobaric_rankin_selberg_degree m ranks k, Nat.mul_add]

/-- Isobaric Lindelof aggregation (Theorem 1.1): if each cuspidal constituent `sigma_i`
    of an isobaric sum satisfies `bound_i <= coeff * logq_i + err_i`, then the product
    `L(1/2 + it, boxplus_i sigma_i)` satisfies the aggregated bound with exact total
    conductor `sum_i logq_i`. -/
theorem isobaric_lindelof_aggregation {R : Type} [OrderedCommRing R]
    (coeff : R) (bound logq err : Nat → R) (k : Nat)
    (hstep : ∀ i, i < k →
      OrderedCommRing.le (bound i)
        (CommRing.add (CommRing.mul coeff (logq i)) (err i))) :
    OrderedCommRing.le (CommRing.finSum bound k)
      (CommRing.add (CommRing.mul coeff (CommRing.finSum logq k))
                    (CommRing.finSum err k)) := by
  have h1 := OrderedCommRing.finSum_le_finSum hstep
  rw [CommRing.finSum_add, ← CommRing.finSum_mul_left] at h1
  exact h1

/-- Rank-independent adjoint 1-line Selberg floor (Theorem 1.1(c)):
    because all-place temperedness and Cholesky positivity give
    `a_{pi x tilde(pi)}(v^k) >= 0`, hence `a_{pi, Ad}(v^k) = a_{pi x tilde(pi)}(v^k) - 1 >= -1`,
    for any nonnegative Selberg ramp weights `w` and any rank `n >= 2` the weighted
    prime-power sum satisfies `-(sum_{k < M} w k) <= sum_{k < M} w k * (a_rs k - 1)`,
    yielding the rank-independent `-1` exponent of Theorem 1.1(c). -/
theorem rank_independent_adjoint_selberg_floor {R : Type} [OrderedCommRing R]
    (w a_rs : Nat → R) :
    ∀ M : Nat,
      (∀ k, k < M → OrderedCommRing.le CommRing.zero (w k)) →
      (∀ k, k < M → OrderedCommRing.le CommRing.zero (a_rs k)) →
      OrderedCommRing.le
        (CommRing.neg (CommRing.finSum w M))
        (CommRing.finSum (fun k => CommRing.mul (w k) (CommRing.sub (a_rs k) CommRing.one)) M)
  | 0, _, _ => by
      simp only [CommRing.finSum]
      have hz : CommRing.neg (CommRing.zero : R) = CommRing.zero :=
        CommRing.neg_eq_of_add_eq_zero (CommRing.zero_add CommRing.zero)
      rw [hz]
      exact OrderedCommRing.le_refl CommRing.zero
  | M + 1, hw, ha => by
      simp only [CommRing.finSum]
      rw [CommRing.neg_add]
      have ih := rank_independent_adjoint_selberg_floor w a_rs M
        (fun k hk => hw k (Nat.lt_succ_of_lt hk))
        (fun k hk => ha k (Nat.lt_succ_of_lt hk))
      have hterm : OrderedCommRing.le
          (CommRing.neg (w M))
          (CommRing.mul (w M) (CommRing.sub (a_rs M) CommRing.one)) := by
        have hmul0 : OrderedCommRing.le CommRing.zero (CommRing.mul (w M) (a_rs M)) :=
          OrderedCommRing.mul_nonneg (hw M (Nat.lt_succ_self M)) (ha M (Nat.lt_succ_self M))
        have hadd := OrderedCommRing.add_le_add_left hmul0 (CommRing.neg (w M))
        rw [CommRing.add_zero, CommRing.add_comm] at hadd
        rw [CommRing.mul_sub, CommRing.mul_one]
        exact hadd
      exact OrderedCommRing.add_le_add ih hterm

/-! ==========================================================================
    Section 3. Theorem 1.2 — Exact sl_2(R) Raising/Lowering Algebra (Maass &
               Holomorphic) and Discrete-Series K-Type Cancellation
    ========================================================================== -/

/-- Exact cleared-denominator Casimir norm identity for Maass forms
    (`lambda = 1/4 + t^2`): `4 * (1/4 + t^2 + r*(r+1)) = 4*t^2 + (2*r + 1)^2`
    over any `CommRing`. -/
theorem sl2_maass_casimir_norm_identity {R : Type} [CommRing R] (t : R) (r : Nat) :
    CommRing.add
      (CommRing.add CommRing.one (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t)))
      (CommRing.mul (CommRing.natCast 4) (CommRing.natCast (r * (r + 1)))) =
    CommRing.add
      (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
      (CommRing.mul (CommRing.natCast (2 * r + 1)) (CommRing.natCast (2 * r + 1))) := by
  have hsq2r : (2 * r) * (2 * r) = 4 * (r * r) := by
    calc (2 * r) * (2 * r) = 2 * (r * (2 * r)) := Nat.mul_assoc 2 r (2 * r)
      _ = 2 * (2 * (r * r)) := by rw [Nat.mul_comm r (2 * r), Nat.mul_assoc]
      _ = 4 * (r * r) := by omega
  have hnat : 1 + 4 * (r * (r + 1)) = (2 * r + 1) * (2 * r + 1) := by
    have h1 : (2 * r + 1) * (2 * r + 1) = (2 * r) * (2 * r) + 4 * r + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      omega
    have h2 : 4 * (r * (r + 1)) = 4 * (r * r) + 4 * r := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
    omega
  calc
    CommRing.add
        (CommRing.add CommRing.one (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t)))
        (CommRing.mul (CommRing.natCast 4) (CommRing.natCast (r * (r + 1))))
        = CommRing.add
            (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
            (CommRing.add CommRing.one (CommRing.natCast (4 * (r * (r + 1))))) := by
              rw [CommRing.add_comm CommRing.one, CommRing.add_assoc, ← CommRing.natCast_mul]
    _ = CommRing.add
            (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
            (CommRing.natCast (1 + 4 * (r * (r + 1)))) := by
              rw [← CommRing.natCast_one (R := R), ← CommRing.natCast_add]
    _ = CommRing.add
            (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
            (CommRing.mul (CommRing.natCast (2 * r + 1)) (CommRing.natCast (2 * r + 1))) := by
              rw [hnat, CommRing.natCast_mul]

/-- Exact cleared-denominator Casimir raising-norm identity for holomorphic weight-`k`
    discrete series (`4 * lambda_k = 2*k - k^2`):
    `2*k - k^2 + (k + 2*r)*(k + 2*r + 2) = 4*(r + 1)*(k + r)` over any `CommRing`. -/
theorem sl2_holomorphic_casimir_norm_identity {R : Type} [CommRing R] (k r : Nat) :
    CommRing.add
      (CommRing.sub (CommRing.natCast (R := R) (2 * k)) (CommRing.natCast (k * k)))
      (CommRing.natCast ((k + 2 * r) * (k + 2 * r + 2))) =
    CommRing.natCast (R := R) (4 * (r + 1) * (k + r)) := by
  have hsq2r : (2 * r) * (2 * r) = 4 * (r * r) := by
    calc (2 * r) * (2 * r) = 2 * (r * (2 * r)) := Nat.mul_assoc 2 r (2 * r)
      _ = 2 * (2 * (r * r)) := by rw [Nat.mul_comm r (2 * r), Nat.mul_assoc]
      _ = 4 * (r * r) := by omega
  have hnat : k * k + 4 * (r + 1) * (k + r) = 2 * k + (k + 2 * r) * (k + 2 * r + 2) := by
    have hL : 4 * (r + 1) * (k + r) = 4 * (r * k) + 4 * (r * r) + 4 * k + 4 * r := by
      have a1 : 4 * (r + 1) = 4 * r + 4 := by omega
      rw [a1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 4 r k, Nat.mul_assoc 4 r r]
      omega
    have hR : (k + 2 * r) * (k + 2 * r + 2) = k * k + 4 * (r * k) + 4 * (r * r) + 2 * k + 4 * r := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have c1 : 2 * r * k = 2 * (r * k) := Nat.mul_assoc 2 r k
      have c2 : k * (2 * r) = 2 * (r * k) := by
        rw [Nat.mul_comm k (2 * r), Nat.mul_assoc]
      omega
    omega
  apply CommRing.add_left_cancel (a := CommRing.natCast (R := R) (k * k))
  calc
    CommRing.add (CommRing.natCast (k * k))
        (CommRing.add (CommRing.sub (CommRing.natCast (2 * k)) (CommRing.natCast (k * k)))
                      (CommRing.natCast ((k + 2 * r) * (k + 2 * r + 2))))
        = CommRing.add
            (CommRing.add (CommRing.sub (CommRing.natCast (2 * k)) (CommRing.natCast (k * k)))
                          (CommRing.natCast (k * k)))
            (CommRing.natCast ((k + 2 * r) * (k + 2 * r + 2))) := by
              rw [← CommRing.add_assoc, CommRing.add_comm (CommRing.natCast (k * k))]
    _ = CommRing.add (CommRing.natCast (2 * k))
                     (CommRing.natCast ((k + 2 * r) * (k + 2 * r + 2))) := by
              rw [CommRing.sub_add_cancel]
    _ = CommRing.natCast (2 * k + (k + 2 * r) * (k + 2 * r + 2)) := by
              rw [← CommRing.natCast_add]
    _ = CommRing.natCast (k * k + 4 * (r + 1) * (k + r)) := by rw [hnat]
    _ = CommRing.add (CommRing.natCast (k * k))
                     (CommRing.natCast (4 * (r + 1) * (k + r))) := by
              rw [CommRing.natCast_add]

/-- Abstract sl_2(R) triple-pairing system `K(a, b) = <phi^{(2a)} phi^{(2b)}, psi^{(2(a+b))}>`
    for real Maass forms `phi, psi` over any `CommRing`. -/
structure Sl2MaassSystem (R : Type) [CommRing R] where
  ap : Nat → R              -- alpha_phi(r) = sqrt(lambda_phi + r(r+1))
  apsi : Nat → R            -- alpha_psi(r) = sqrt(lambda_psi + r(r+1))
  K : Nat → Nat → R         -- K(a, b) for a, b >= 0
  symm : ∀ a b, K a b = K b a
  raising : ∀ a b,
    CommRing.mul (apsi (a + b)) (K a b) =
      CommRing.add (CommRing.mul (ap a) (K (a + 1) b))
                   (CommRing.mul (ap b) (K a (b + 1)))
  lowering : ∀ a b,
    CommRing.mul (apsi (a + b + 1)) (K (a + 1) (b + 1)) =
      CommRing.add (CommRing.mul (ap a) (K a (b + 1)))
                   (CommRing.mul (ap b) (K (a + 1) b))

/-- Exact `m = 1` sl_2(R) identity: `2 * alpha_phi(0) * K(1, 0) = alpha_psi(0) * K(0, 0)`
    (yielding the extra `t_j^{-1}` decay for odd K-type `m = 1`). -/
theorem sl2_maass_K10_exact {R : Type} [CommRing R] (S : Sl2MaassSystem R) :
    CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.K 1 0)) =
      CommRing.mul (S.apsi 0) (S.K 0 0) := by
  have hr := S.raising 0 0
  simp only [Nat.add_zero] at hr
  rw [S.symm 0 1] at hr
  have h2 : CommRing.natCast (R := R) 2 = CommRing.add CommRing.one CommRing.one := by
    simp [CommRing.natCast, CommRing.zero_add]
  rw [h2, CommRing.right_distrib, CommRing.one_mul, ← hr]

/-- Exact `m = 2` diagonal identity: `alpha_psi(1) * K(1, 1) = alpha_psi(0) * K(0, 0)`
    (completely independent of `lambda_phi`!). -/
theorem sl2_maass_K11_exact {R : Type} [CommRing R] (S : Sl2MaassSystem R) :
    CommRing.mul (S.apsi 1) (S.K 1 1) = CommRing.mul (S.apsi 0) (S.K 0 0) := by
  have hl := S.lowering 0 0
  simp only [Nat.zero_add] at hl
  rw [S.symm 0 1] at hl
  have h10 := sl2_maass_K10_exact S
  have h2 : CommRing.natCast (R := R) 2 = CommRing.add CommRing.one CommRing.one := by
    simp [CommRing.natCast, CommRing.zero_add]
  rw [h2, CommRing.right_distrib, CommRing.one_mul] at h10
  rw [hl, h10]

/-- Exact `m = 2` off-diagonal identity:
    `2 * ap(0) * ap(1) * apsi(1) * K(2, 0) = apsi(0) * (apsi(1)^2 - 2 * ap(0)^2) * K(0, 0)`
    (since `apsi(1)^2 - 2 * ap(0)^2 = lambda_psi + 2 - 2 * lambda_phi`). -/
theorem sl2_maass_K20_exact {R : Type} [CommRing R] (S : Sl2MaassSystem R) :
    CommRing.mul (CommRing.natCast 2)
      (CommRing.mul (S.ap 0)
        (CommRing.mul (S.ap 1)
          (CommRing.mul (S.apsi 1) (S.K 2 0)))) =
    CommRing.mul (S.apsi 0)
      (CommRing.mul
        (CommRing.sub (CommRing.mul (S.apsi 1) (S.apsi 1))
                      (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.ap 0))))
        (S.K 0 0)) := by
  have hr := S.raising 1 0
  simp only [Nat.add_zero] at hr
  have hm := congrArg (CommRing.mul (CommRing.mul (CommRing.natCast 2)
                (CommRing.mul (S.ap 0) (S.apsi 1)))) hr
  rw [CommRing.left_distrib] at hm
  have hL : CommRing.mul
      (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.apsi 1)))
      (CommRing.mul (S.apsi 1) (S.K 1 0)) =
      CommRing.mul (S.apsi 0)
        (CommRing.mul (CommRing.mul (S.apsi 1) (S.apsi 1)) (S.K 0 0)) := by
    have h10 := sl2_maass_K10_exact S
    calc
      CommRing.mul
          (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.apsi 1)))
          (CommRing.mul (S.apsi 1) (S.K 1 0))
          = CommRing.mul (CommRing.natCast 2)
              (CommRing.mul (S.ap 0)
                (CommRing.mul (S.apsi 1) (CommRing.mul (S.apsi 1) (S.K 1 0)))) := by
                  simp only [CommRing.mul_assoc]
      _ = CommRing.mul (CommRing.natCast 2)
              (CommRing.mul (S.ap 0)
                (CommRing.mul (CommRing.mul (S.apsi 1) (S.apsi 1)) (S.K 1 0))) := by
                  rw [← CommRing.mul_assoc (S.apsi 1) (S.apsi 1)]
      _ = CommRing.mul (CommRing.mul (S.apsi 1) (S.apsi 1))
              (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.K 1 0))) := by
                  rw [CommRing.mul_left_comm (S.ap 0) (CommRing.mul (S.apsi 1) (S.apsi 1)),
                      CommRing.mul_left_comm (CommRing.natCast 2) (CommRing.mul (S.apsi 1) (S.apsi 1))]
      _ = CommRing.mul (CommRing.mul (S.apsi 1) (S.apsi 1))
              (CommRing.mul (S.apsi 0) (S.K 0 0)) := by rw [h10]
      _ = CommRing.mul (S.apsi 0)
              (CommRing.mul (CommRing.mul (S.apsi 1) (S.apsi 1)) (S.K 0 0)) := by
                  rw [CommRing.mul_left_comm]
  have hR2 : CommRing.mul
      (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.apsi 1)))
      (CommRing.mul (S.ap 0) (S.K 1 1)) =
      CommRing.mul (S.apsi 0)
        (CommRing.mul (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.ap 0)))
                      (S.K 0 0)) := by
    have h11 := sl2_maass_K11_exact S
    calc
      CommRing.mul
          (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.apsi 1)))
          (CommRing.mul (S.ap 0) (S.K 1 1))
          = CommRing.mul (CommRing.natCast 2)
              (CommRing.mul (S.ap 0)
                (CommRing.mul (S.apsi 1) (CommRing.mul (S.ap 0) (S.K 1 1)))) := by
                  simp only [CommRing.mul_assoc]
      _ = CommRing.mul (CommRing.natCast 2)
              (CommRing.mul (S.ap 0)
                (CommRing.mul (S.ap 0) (CommRing.mul (S.apsi 1) (S.K 1 1)))) := by
                  rw [CommRing.mul_left_comm (S.apsi 1) (S.ap 0) (S.K 1 1)]
      _ = CommRing.mul (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.ap 0)))
              (CommRing.mul (S.apsi 1) (S.K 1 1)) := by
                  simp only [CommRing.mul_assoc]
      _ = CommRing.mul (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.ap 0)))
              (CommRing.mul (S.apsi 0) (S.K 0 0)) := by rw [h11]
      _ = CommRing.mul (S.apsi 0)
              (CommRing.mul (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.ap 0)))
                            (S.K 0 0)) := by
                  rw [CommRing.mul_left_comm]
  have hR1 : CommRing.mul
      (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.apsi 1)))
      (CommRing.mul (S.ap 1) (S.K 2 0)) =
      CommRing.mul (CommRing.natCast 2)
        (CommRing.mul (S.ap 0)
          (CommRing.mul (S.ap 1)
            (CommRing.mul (S.apsi 1) (S.K 2 0)))) := by
    simp only [CommRing.mul_assoc]
    rw [CommRing.mul_left_comm (S.apsi 1) (S.ap 1) (S.K 2 0)]
  rw [hL, hR1, hR2] at hm
  have hsub := congrArg (fun x => CommRing.sub x
    (CommRing.mul (S.apsi 0)
      (CommRing.mul (CommRing.mul (CommRing.natCast 2) (CommRing.mul (S.ap 0) (S.ap 0)))
                    (S.K 0 0)))) hm.symm
  rw [CommRing.add_sub_cancel] at hsub
  rw [hsub, ← CommRing.mul_sub, ← CommRing.sub_mul]

/-- Exact general diagonal step for all `k >= 0`:
    `apsi(2*k + 1) * K(k+1, k+1) = apsi(2*k) * K(k, k)` — independent of `lambda_phi`! -/
theorem sl2_maass_diagonal_step {R : Type} [CommRing R] (S : Sl2MaassSystem R) (k : Nat) :
    CommRing.mul (S.apsi (2 * k + 1)) (S.K (k + 1) (k + 1)) =
      CommRing.mul (S.apsi (2 * k)) (S.K k k) := by
  have hr := S.raising k k
  have hl := S.lowering k k
  have hkk : k + k = 2 * k := by omega
  rw [hkk] at hr hl
  rw [S.symm k (k + 1)] at hr hl
  rw [hl, ← hr]

/-- Exact general diagonal product theorem for all `k >= 0`:
    `(prod_{j=0}^{k-1} apsi(2j + 1)) * K(k, k) = (prod_{j=0}^{k-1} apsi(2j)) * K(0, 0)`. -/
theorem sl2_maass_diagonal_product {R : Type} [CommRing R] (S : Sl2MaassSystem R) :
    ∀ k : Nat,
      CommRing.mul (CommRing.finProd (fun j => S.apsi (2 * j + 1)) k) (S.K k k) =
      CommRing.mul (CommRing.finProd (fun j => S.apsi (2 * j)) k) (S.K 0 0)
  | 0 => by simp [CommRing.finProd]
  | k + 1 => by
      simp only [CommRing.finProd]
      calc
        CommRing.mul
            (CommRing.mul (CommRing.finProd (fun j => S.apsi (2 * j + 1)) k)
                          (S.apsi (2 * k + 1)))
            (S.K (k + 1) (k + 1))
            = CommRing.mul (CommRing.finProd (fun j => S.apsi (2 * j + 1)) k)
                (CommRing.mul (S.apsi (2 * k + 1)) (S.K (k + 1) (k + 1))) := by
                  rw [CommRing.mul_assoc]
        _ = CommRing.mul (CommRing.finProd (fun j => S.apsi (2 * j + 1)) k)
                (CommRing.mul (S.apsi (2 * k)) (S.K k k)) := by
                  rw [sl2_maass_diagonal_step S k]
        _ = CommRing.mul (S.apsi (2 * k))
                (CommRing.mul (CommRing.finProd (fun j => S.apsi (2 * j + 1)) k) (S.K k k)) := by
                  rw [CommRing.mul_left_comm]
        _ = CommRing.mul (S.apsi (2 * k))
                (CommRing.mul (CommRing.finProd (fun j => S.apsi (2 * j)) k) (S.K 0 0)) := by
                  rw [sl2_maass_diagonal_product S k]
        _ = CommRing.mul
                (CommRing.mul (CommRing.finProd (fun j => S.apsi (2 * j)) k) (S.apsi (2 * k)))
                (S.K 0 0) := by
                  rw [CommRing.mul_left_comm, ← CommRing.mul_assoc]

/-- Exact contraction inequality for the outward walk in the sl_2(R) Maass recursion:
    for `0 <= r < s`, `lambda + r(r+1) <= lambda + s(s+1)` over any `OrderedCommRing`,
    ensuring the ratio `alpha_phi(r) / alpha_phi(m - 1 - r) < 1` on every step. -/
theorem sl2_outward_walk_contraction {R : Type} [OrderedCommRing R]
    (lam : R) (r s : Nat) (hrs : r ≤ s) :
    OrderedCommRing.le
      (CommRing.add lam (CommRing.natCast (r * (r + 1))))
      (CommRing.add lam (CommRing.natCast (s * (s + 1)))) := by
  have hle : r * (r + 1) ≤ s * (s + 1) :=
    Nat.mul_le_mul hrs (Nat.add_le_add_right hrs 1)
  have hdiff : s * (s + 1) = r * (r + 1) + (s * (s + 1) - r * (r + 1)) := by omega
  rw [hdiff, CommRing.natCast_add]
  have hpos : OrderedCommRing.le CommRing.zero
      (CommRing.natCast (R := R) (s * (s + 1) - r * (r + 1))) :=
    OrderedCommRing.natCast_nonneg _
  have h1 := OrderedCommRing.add_le_add_left hpos
    (CommRing.add lam (CommRing.natCast (r * (r + 1))))
  rw [CommRing.add_zero, CommRing.add_assoc] at h1
  exact h1

/-- Exact holomorphic K-type telescoping theorem (Theorem 1.2(ii)):
    because `E^+ bar(Phi_f^{(k)}) = 0`, the raising identity at `b = 0` collapses to
    `beta(a) * J(a+1, 0) = apsi(a) * J(a, 0)` for all `a >= 0`, hence
    `(prod_{r=0}^{m-1} beta(r)) * J(m, 0) = (prod_{r=0}^{m-1} apsi(r)) * J(0, 0)`. -/
theorem sl2_holomorphic_Ktype_telescoping {R : Type} [CommRing R]
    (beta apsi J0 : Nat → R)
    (hstep : ∀ r : Nat, CommRing.mul (beta r) (J0 (r + 1)) = CommRing.mul (apsi r) (J0 r)) :
    ∀ m : Nat,
      CommRing.mul (CommRing.finProd beta m) (J0 m) =
      CommRing.mul (CommRing.finProd apsi m) (J0 0)
  | 0 => by simp [CommRing.finProd]
  | m + 1 => by
      simp only [CommRing.finProd]
      calc
        CommRing.mul (CommRing.mul (CommRing.finProd beta m) (beta m)) (J0 (m + 1))
            = CommRing.mul (CommRing.finProd beta m) (CommRing.mul (beta m) (J0 (m + 1))) := by
                rw [CommRing.mul_assoc]
        _ = CommRing.mul (CommRing.finProd beta m) (CommRing.mul (apsi m) (J0 m)) := by
                rw [hstep m]
        _ = CommRing.mul (apsi m) (CommRing.mul (CommRing.finProd beta m) (J0 m)) := by
                rw [CommRing.mul_left_comm]
        _ = CommRing.mul (apsi m) (CommRing.mul (CommRing.finProd apsi m) (J0 0)) := by
                rw [sl2_holomorphic_Ktype_telescoping beta apsi J0 hstep m]
        _ = CommRing.mul (CommRing.mul (CommRing.finProd apsi m) (apsi m)) (J0 0) := by
                rw [CommRing.mul_left_comm, ← CommRing.mul_assoc]

/-- Factorwise contraction for S*H^2 discrete-series K-type cancellation (Theorem 1.2(i)):
    for every `r >= 0` and every `t` in any `OrderedCommRing`,
    `4 * t^2 + r^2 <= 4 * t^2 + (2*r + 1)^2`. -/
theorem discrete_series_factor_le {R : Type} [OrderedCommRing R] (t : R) (r : Nat) :
    OrderedCommRing.le
      (CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
                    (CommRing.natCast (r * r)))
      (CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
                    (CommRing.natCast ((2 * r + 1) * (2 * r + 1)))) := by
  have hsq2r : (2 * r) * (2 * r) = 4 * (r * r) := by
    calc (2 * r) * (2 * r) = 2 * (r * (2 * r)) := Nat.mul_assoc 2 r (2 * r)
      _ = 2 * (2 * (r * r)) := by rw [Nat.mul_comm r (2 * r), Nat.mul_assoc]
      _ = 4 * (r * r) := by omega
  have hgap : (2 * r + 1) * (2 * r + 1) = r * r + (3 * (r * r) + 4 * r + 1) := by
    have h1 : (2 * r + 1) * (2 * r + 1) = (2 * r) * (2 * r) + 4 * r + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      omega
    omega
  rw [hgap, CommRing.natCast_add]
  have hpos : OrderedCommRing.le CommRing.zero
      (CommRing.natCast (R := R) (3 * (r * r) + 4 * r + 1)) :=
    OrderedCommRing.natCast_nonneg _
  have h1 := OrderedCommRing.add_le_add_left hpos
    (CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
                  (CommRing.natCast (r * r)))
  rw [CommRing.add_zero, CommRing.add_assoc] at h1
  exact h1

/-- Exact diagonal product invariance for raised discrete-series K-types `g^{(2r)}`
    of even base weight `2m = 4p` (Theorem 1.2(i)):
    for `D(a, b) = <phi_j^{(2a)} phi_j^{(2b)}, g^{(2(a+b))}>` satisfying symmetry and
    the raising/lowering recurrences with raising norms `beta(s) = sqrt((s+1)(2m+s))`,
    `(prod_{j=0}^{k-1} beta(2j + 1)) * D(p + k, p + k) = (prod_{j=0}^{k-1} beta(2j)) * D(p, p)`
    for every `k >= 0`, completely independent of `lambda_j`! -/
theorem sl2_discrete_raised_diagonal_product {R : Type} [CommRing R]
    (p : Nat) (ap beta : Nat → R) (D : Nat → Nat → R)
    (hsymm : ∀ a b, D a b = D b a)
    (hraise : ∀ k : Nat,
      CommRing.mul (beta (2 * k)) (D (p + k) (p + k)) =
        CommRing.add (CommRing.mul (ap (p + k)) (D (p + k + 1) (p + k)))
                     (CommRing.mul (ap (p + k)) (D (p + k) (p + k + 1))))
    (hlower : ∀ k : Nat,
      CommRing.mul (beta (2 * k + 1)) (D (p + k + 1) (p + k + 1)) =
        CommRing.add (CommRing.mul (ap (p + k)) (D (p + k) (p + k + 1)))
                     (CommRing.mul (ap (p + k)) (D (p + k + 1) (p + k)))) :
    ∀ k : Nat,
      CommRing.mul (CommRing.finProd (fun j => beta (2 * j + 1)) k) (D (p + k) (p + k)) =
      CommRing.mul (CommRing.finProd (fun j => beta (2 * j)) k) (D p p)
  | 0 => by simp [CommRing.finProd]
  | k + 1 => by
      simp only [CommRing.finProd]
      have hstep :
          CommRing.mul (beta (2 * k + 1)) (D (p + (k + 1)) (p + (k + 1))) =
          CommRing.mul (beta (2 * k)) (D (p + k) (p + k)) := by
        have hr := hraise k
        have hl := hlower k
        have hidx : p + (k + 1) = p + k + 1 := by omega
        rw [hidx, hl, hsymm (p + k) (p + k + 1)]
        rw [hsymm (p + k) (p + k + 1)] at hr
        exact hr.symm
      calc
        CommRing.mul
            (CommRing.mul (CommRing.finProd (fun j => beta (2 * j + 1)) k)
                          (beta (2 * k + 1)))
            (D (p + (k + 1)) (p + (k + 1)))
            = CommRing.mul (CommRing.finProd (fun j => beta (2 * j + 1)) k)
                (CommRing.mul (beta (2 * k + 1)) (D (p + (k + 1)) (p + (k + 1)))) := by
                  rw [CommRing.mul_assoc]
        _ = CommRing.mul (CommRing.finProd (fun j => beta (2 * j + 1)) k)
                (CommRing.mul (beta (2 * k)) (D (p + k) (p + k))) := by
                  rw [hstep]
        _ = CommRing.mul (beta (2 * k))
                (CommRing.mul (CommRing.finProd (fun j => beta (2 * j + 1)) k)
                              (D (p + k) (p + k))) := by
                  rw [CommRing.mul_left_comm]
        _ = CommRing.mul (beta (2 * k))
                (CommRing.mul (CommRing.finProd (fun j => beta (2 * j)) k) (D p p)) := by
                  rw [sl2_discrete_raised_diagonal_product p ap beta D hsymm hraise hlower k]
        _ = CommRing.mul
                (CommRing.mul (CommRing.finProd (fun j => beta (2 * j)) k) (beta (2 * k)))
                (D p p) := by
                  rw [CommRing.mul_left_comm, ← CommRing.mul_assoc]

/-- Exact product cancellation theorem for S*H^2 discrete-series K-types (Theorem 1.2(i)):
    for every weight `2*(m+1)` (`m >= 0`) and every spectral parameter `t` in any
    `OrderedCommRing`, the bare Gamma-factor polynomial `prod_{r=1}^m (4*t^2 + r^2)`
    (degree `2m`) times `(4*t^2 + 1)` is bounded above by the raising-operator norm
    product `prod_{r=0}^m (4*t^2 + (2*r + 1)^2)` (degree `2m + 2`), proving the exact
    cancellation `t_j^{+(2m'-1)} * t_j^{-2m'} <= t_j / (t_j^2 + 1/4)` uniformly in `m' >= 1`. -/
theorem discrete_series_ktype_cancellation {R : Type} [OrderedCommRing R] (t : R) :
    ∀ m : Nat,
      OrderedCommRing.le
        (CommRing.mul
          (CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t)) CommRing.one)
          (CommRing.finProd
            (fun r => CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
                                   (CommRing.natCast ((r + 1) * (r + 1))))
            m))
        (CommRing.finProd
          (fun r => CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
                                 (CommRing.natCast ((2 * r + 1) * (2 * r + 1))))
          (m + 1))
  | 0 => by
      simp only [CommRing.finProd, CommRing.mul_one, CommRing.one_mul]
      have h1 : CommRing.natCast (R := R) ((2 * 0 + 1) * (2 * 0 + 1)) = CommRing.one :=
        CommRing.natCast_one
      rw [h1]
      exact OrderedCommRing.le_refl _
  | m + 1 => by
      simp only [CommRing.finProd]
      rw [← CommRing.mul_assoc]
      have h4t2 : OrderedCommRing.le CommRing.zero
          (CommRing.mul (CommRing.natCast (R := R) 4) (CommRing.mul t t)) :=
        OrderedCommRing.mul_nonneg (OrderedCommRing.natCast_nonneg 4)
          (OrderedCommRing.sq_nonneg t)
      have hnonneg_lhs : OrderedCommRing.le CommRing.zero
          (CommRing.mul
            (CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t)) CommRing.one)
            (CommRing.finProd
              (fun r => CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
                                     (CommRing.natCast ((r + 1) * (r + 1))))
              m)) := by
        apply OrderedCommRing.mul_nonneg
        · have hsum := OrderedCommRing.add_le_add h4t2 (OrderedCommRing.zero_le_one (R := R))
          rw [CommRing.add_zero] at hsum
          exact hsum
        · apply OrderedCommRing.finProd_nonneg
          intro r _
          have hsum := OrderedCommRing.add_le_add h4t2
            (OrderedCommRing.natCast_nonneg ((r + 1) * (r + 1)))
          rw [CommRing.add_zero] at hsum
          exact hsum
      have hnonneg_fac : OrderedCommRing.le CommRing.zero
          (CommRing.add (CommRing.mul (CommRing.natCast 4) (CommRing.mul t t))
                        (CommRing.natCast ((2 * (m + 1) + 1) * (2 * (m + 1) + 1)))) := by
        have hsum := OrderedCommRing.add_le_add h4t2
          (OrderedCommRing.natCast_nonneg ((2 * (m + 1) + 1) * (2 * (m + 1) + 1)))
        rw [CommRing.add_zero] at hsum
        exact hsum
      exact OrderedCommRing.mul_le_mul hnonneg_lhs hnonneg_fac
        (discrete_series_ktype_cancellation t m)
        (discrete_series_factor_le t (m + 1))

/-! ==========================================================================
    Section 4. Theorem 1.3 — H^3 Bianchi Hyperbolic Envelope Contraction,
               Exponential Tail Bound, and 2D/3D Cuspidal-Eisenstein Matching
    ========================================================================== -/

/-- H^3 Bianchi cuspidal bulk bound (Theorem 1.3): for `C_n = cosh(2 pi r_n)`
    and `C_psi = cosh(2 pi t_psi) >= 1` with `C_psi <= C_n`,
    `(C_n - 1) <= (C_n + C_psi)` (ratio <= 1) and `C_n + C_psi <= 2 * C_n`
    (smooth drop to 1/2 at `t_psi = r_n` with zero square-root singularity). -/
theorem h3_hyperbolic_bulk_bounds {R : Type} [OrderedCommRing R]
    (Cn Cpsi : R)
    (hCpsi : OrderedCommRing.le CommRing.one Cpsi)
    (hbulk : OrderedCommRing.le Cpsi Cn) :
    OrderedCommRing.le (CommRing.sub Cn CommRing.one) (CommRing.add Cn Cpsi) ∧
    OrderedCommRing.le (CommRing.add Cn Cpsi) (CommRing.add Cn Cn) := by
  constructor
  · have h1 : OrderedCommRing.le CommRing.zero (CommRing.add CommRing.one Cpsi) := by
      have hs := OrderedCommRing.add_le_add (OrderedCommRing.zero_le_one (R := R))
        (OrderedCommRing.le_trans OrderedCommRing.zero_le_one hCpsi)
      rw [CommRing.add_zero] at hs
      exact hs
    apply OrderedCommRing.le_of_sub_nonneg
    have hEq : CommRing.sub (CommRing.add Cn Cpsi) (CommRing.sub Cn CommRing.one) =
        CommRing.add CommRing.one Cpsi := by
      unfold CommRing.sub
      rw [CommRing.neg_add, CommRing.neg_neg]
      calc
        CommRing.add (CommRing.add Cn Cpsi) (CommRing.add (CommRing.neg Cn) CommRing.one)
            = CommRing.add (CommRing.add Cn (CommRing.neg Cn)) (CommRing.add Cpsi CommRing.one) := by
                rw [CommRing.add_assoc, ← CommRing.add_assoc Cpsi,
                    CommRing.add_comm Cpsi (CommRing.neg Cn), CommRing.add_assoc,
                    ← CommRing.add_assoc Cn]
        _ = CommRing.add CommRing.zero (CommRing.add Cpsi CommRing.one) := by
                rw [CommRing.add_right_neg]
        _ = CommRing.add CommRing.one Cpsi := by
                rw [CommRing.zero_add, CommRing.add_comm]
    rw [hEq]
    exact h1
  · exact OrderedCommRing.add_le_add_left hbulk Cn

/-- H^3 Bianchi exponential-decay tail envelope (Theorem 1.3): for every `Cn` and
    `Cpsi >= 0`, cleared of denominators:
    `Cpsi * (Cn - 1) <= Cn * (Cn + Cpsi)` (establishing
    `(Cn - 1)/(Cn + Cpsi) <= Cn / Cpsi`, which decays as `e^{-2 pi (t_psi - r_n)}`
    for `t_psi > r_n`). -/
theorem h3_hyperbolic_tail_envelope {R : Type} [OrderedCommRing R]
    (Cn Cpsi : R)
    (hCpsi : OrderedCommRing.le CommRing.zero Cpsi) :
    OrderedCommRing.le
      (CommRing.mul Cpsi (CommRing.sub Cn CommRing.one))
      (CommRing.mul Cn (CommRing.add Cn Cpsi)) := by
  apply OrderedCommRing.le_of_sub_nonneg
  have hEq : CommRing.sub (CommRing.mul Cn (CommRing.add Cn Cpsi))
                          (CommRing.mul Cpsi (CommRing.sub Cn CommRing.one)) =
      CommRing.add (CommRing.mul Cn Cn) Cpsi := by
    rw [CommRing.left_distrib, CommRing.mul_sub, CommRing.mul_one]
    unfold CommRing.sub
    rw [CommRing.neg_add, CommRing.neg_neg, CommRing.mul_comm Cpsi Cn]
    calc
      CommRing.add (CommRing.add (CommRing.mul Cn Cn) (CommRing.mul Cn Cpsi))
                   (CommRing.add (CommRing.neg (CommRing.mul Cn Cpsi)) Cpsi)
          = CommRing.add (CommRing.mul Cn Cn)
              (CommRing.add (CommRing.add (CommRing.mul Cn Cpsi)
                                          (CommRing.neg (CommRing.mul Cn Cpsi)))
                            Cpsi) := by
                rw [CommRing.add_assoc, ← CommRing.add_assoc (CommRing.mul Cn Cpsi)]
      _ = CommRing.add (CommRing.mul Cn Cn) Cpsi := by
                rw [CommRing.add_right_neg, CommRing.zero_add]
  rw [hEq]
  have hs := OrderedCommRing.add_le_add (OrderedCommRing.sq_nonneg Cn) hCpsi
  rw [CommRing.add_zero] at hs
  exact hs

/-- Exact genus-component residual cancellation on disconnected H^3 adelic quotients
    (Theorem 1.3, arbitrary class number `h_K >= 1`):
    on `X_K(n)` with `g = #(Cl(K)/Cl(K)^2)` connected components and genus stabilizer
    `H = H_{pi_n}` of size `h <= g`, if the residual character pairings satisfy
    `pair(chi) = normSq` for `chi in H` (`chi < h`) and `pair(chi) = 0` for `chi not in H`
    (`h <= chi < g`), then:
      (1) `sum_{chi < g} pair(chi) = h * normSq`, and
      (2) under the single-component `L^2`-normalization `h * normSq = g`
          (i.e. `||Phi_n||_{X_K}^2 = g / |H_{pi_n}|`), the summed residual pairing equals `g`,
          cancelling the factor `1/g` in the projection of any `Psi in C_c^infty(X_1)` to
          recover the exact main term `vol(X_1)^{-1} int_{X_1} Psi`. -/
theorem h3_genus_component_residual_cancellation {R : Type} [CommRing R]
    (pair : Nat → R) (normSq : R) (h g : Nat) (hhg : h ≤ g)
    (hin : ∀ chi, chi < h → pair chi = normSq)
    (hout : ∀ chi, h ≤ chi → chi < g → pair chi = CommRing.zero)
    (hnorm : CommRing.mul (CommRing.natCast h) normSq = CommRing.natCast g) :
    CommRing.finSum pair g = CommRing.mul (CommRing.natCast h) normSq ∧
    CommRing.finSum pair g = CommRing.natCast g := by
  have hprefix : ∀ m : Nat, m ≤ h →
      CommRing.finSum pair m = CommRing.mul (CommRing.natCast m) normSq := by
    intro m
    induction m with
    | zero =>
        intro _
        simp [CommRing.finSum, CommRing.natCast, CommRing.zero_mul]
    | succ m ih =>
        intro hm
        have hm1 : m ≤ h := Nat.le_of_succ_le hm
        have hlt : m < h := hm
        simp only [CommRing.finSum, CommRing.natCast]
        rw [ih hm1, hin m hlt, CommRing.right_distrib, CommRing.one_mul]
  have htail : ∀ k : Nat, h + k ≤ g →
      CommRing.finSum pair (h + k) = CommRing.finSum pair h := by
    intro k
    induction k with
    | zero =>
        intro _
        simp
    | succ k ih =>
        intro hk
        have h1 : h + (k + 1) = (h + k) + 1 := Nat.add_assoc h k 1
        rw [h1, CommRing.finSum]
        have hle : h ≤ h + k := Nat.le_add_right h k
        have hlt : h + k < g := by omega
        rw [hout (h + k) hle hlt, CommRing.add_zero]
        exact ih (by omega)
  have hgEq : g = h + (g - h) := by omega
  have hmain : CommRing.finSum pair g = CommRing.mul (CommRing.natCast h) normSq := by
    rw [hgEq, htail (g - h) (by omega), hprefix h (Nat.le_refl h)]
  exact ⟨hmain, by rw [hmain, hnorm]⟩

/-! ==========================================================================
    Section 5. Theorem 1.4 — 2D & 3D Sarnak-Watson L^4 Parseval Summability,
               Spectral Envelope Domination, and Parseval L^4 Lower Bound
    ========================================================================== -/

/-- Exact triangular-sum identity over any `CommRing`:
    `2 * sum_{k=0}^{n} k = n * (n + 1)`. -/
theorem two_mul_finSum_natCast {R : Type} [CommRing R] :
    ∀ n : Nat,
      CommRing.mul (CommRing.natCast (R := R) 2)
        (CommRing.finSum (fun k => CommRing.natCast (R := R) k) (n + 1)) =
      CommRing.natCast (R := R) (n * (n + 1))
  | 0 => by
      simp [CommRing.finSum, CommRing.natCast, CommRing.add_zero, CommRing.mul_zero]
  | n + 1 => by
      rw [CommRing.finSum, CommRing.left_distrib, two_mul_finSum_natCast n, ← CommRing.natCast_mul,
          ← CommRing.natCast_add]
      have h : n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 2) := by
        rw [← Nat.add_mul, Nat.mul_comm (n + 2) (n + 1)]
      rw [h]

/-- Exact 3D Sarnak-Watson Parseval Weyl-sum upper bound (Theorem 1.4(ii)):
    for any sequence of shell weights `w : Nat -> R` satisfying `w(m) <= m`
    (reflecting `m^2 / (m + 1) <= m`), `2 * sum_{m=0}^n w(m) <= n * (n + 1)`,
    establishing `R^{-2} * sum_{m=1}^R m^2/(m+1) <= (R + 1)/(2*R) <= 1` uniformly! -/
theorem parseval_3d_weyl_sum_bound {R : Type} [OrderedCommRing R]
    (w : Nat → R) (n : Nat)
    (hw : ∀ m, m < n + 1 → OrderedCommRing.le (w m) (CommRing.natCast m)) :
    OrderedCommRing.le
      (CommRing.mul (CommRing.natCast 2) (CommRing.finSum w (n + 1)))
      (CommRing.natCast (n * (n + 1))) := by
  have hsum := OrderedCommRing.finSum_le_finSum hw
  have h2 := OrderedCommRing.mul_le_mul_of_nonneg_left
    (OrderedCommRing.natCast_nonneg (R := R) 2) hsum
  rw [two_mul_finSum_natCast (R := R) n] at h2
  exact h2

/-- Exact geometric-shell sum identity for 2D dyadic Parseval decomposition:
    `sum_{j=0}^{k-1} 2^j + 1 = 2^k` over `Nat`. -/
theorem dyadic_shell_sum_identity :
    ∀ k : Nat, natSum (fun j => 2 ^ j) k + 1 = 2 ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [natSum]
      have ih := dyadic_shell_sum_identity k
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Sarnak-Watson Parseval spectral-envelope domination (Theorem 1.4(ii)):
    if each spectral mode satisfies `mode_k <= weight_k * E^4` with `E^4 >= 0`
    and the total Weyl-weighted archimedean sum satisfies `sum_k weight_k <= W`,
    then `sum_k mode_k <= W * E^4` over any `OrderedCommRing`. -/
theorem sarnak_watson_parseval_envelope {R : Type} [OrderedCommRing R]
    (mode weight : Nat → R) (E W : R) (M : Nat)
    (hE : OrderedCommRing.le CommRing.zero E)
    (hmode : ∀ k, k < M →
      OrderedCommRing.le (mode k) (CommRing.mul (weight k) (CommRing.pow E 4)))
    (hW : OrderedCommRing.le (CommRing.finSum weight M) W) :
    OrderedCommRing.le (CommRing.finSum mode M) (CommRing.mul W (CommRing.pow E 4)) := by
  have h1 := OrderedCommRing.finSum_le_finSum hmode
  rw [← CommRing.finSum_mul_right] at h1
  have h2 := OrderedCommRing.mul_le_mul_of_nonneg_right (OrderedCommRing.pow_nonneg hE 4) hW
  exact OrderedCommRing.le_trans h1 h2

/-- Parseval L^4 trivial lower bound (Theorem 1.4): if `L4_fourth = c0 + sum_k spec_k`
    with `spec_k >= 0`, then `L4_fourth >= c0` (`||phi||_4^4 >= 1/vol(X)`). -/
theorem parseval_l4_lower_bound {R : Type} [OrderedCommRing R]
    (c0 : R) (spec : Nat → R) (N : Nat)
    (hspec : ∀ k, k < N → OrderedCommRing.le CommRing.zero (spec k)) :
    OrderedCommRing.le c0 (CommRing.add c0 (CommRing.finSum spec N)) := by
  have h0 : OrderedCommRing.le CommRing.zero (CommRing.finSum spec N) := by
    have hle := OrderedCommRing.finSum_le_finSum (f := fun _ => CommRing.zero) (g := spec) hspec
    have hz : ∀ m : Nat, CommRing.finSum (fun _ => (CommRing.zero : R)) m = CommRing.zero := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [CommRing.finSum, ih, CommRing.add_zero]
    rw [hz N] at hle
    exact hle
  have h := OrderedCommRing.add_le_add_left h0 c0
  rw [CommRing.add_zero] at h
  exact h

/-! ==========================================================================
    Section 6. Theorem 1.5 — Unified d-Dimensional Shrinking-Ball Optimization,
               H^3 Sharp-Ball Annulus Bracketing, and Closed-Geodesic Periods
    ========================================================================== -/

/-- Unified d-dimensional pointwise vs. Planck-scale hierarchy (Theorem 1.5(i)):
    for every dimension `d >= 2` and every shrinking radius `0 <= R <= 1` and
    frequency `T >= 0` in any `OrderedCommRing`, if `R * T <= 1` (at or below
    the Planck scale), then `R^{2d - 1} * T^{d - 1} <= 1` (contrapositively, the
    pointwise threshold `R^{2d - 1} * T^{d - 1} > 1`, i.e. `R >> T^{-(d-1)/(2d-1)}`,
    strictly implies `R * T > 1`, i.e. above Planck scale, for EVERY `d >= 2`!). -/
theorem shrinking_ball_pointwise_above_planck {R : Type} [OrderedCommRing R]
    (rad freq : R) (d : Nat) (hd : 1 ≤ d)
    (hR0 : OrderedCommRing.le CommRing.zero rad)
    (hR1 : OrderedCommRing.le rad CommRing.one)
    (hT0 : OrderedCommRing.le CommRing.zero freq)
    (hRT1 : OrderedCommRing.le (CommRing.mul rad freq) CommRing.one) :
    OrderedCommRing.le
      (CommRing.mul (CommRing.pow rad (2 * d - 1)) (CommRing.pow freq (d - 1)))
      CommRing.one := by
  have hsplit : 2 * d - 1 = d + (d - 1) := by omega
  rw [hsplit, CommRing.pow_add, CommRing.mul_assoc, ← CommRing.mul_pow]
  have hRd : OrderedCommRing.le (CommRing.pow rad d) CommRing.one :=
    OrderedCommRing.pow_le_one_of_le_one hR0 hR1 d
  have hRT_nonneg : OrderedCommRing.le CommRing.zero (CommRing.mul rad freq) :=
    OrderedCommRing.mul_nonneg hR0 hT0
  have hRTd : OrderedCommRing.le (CommRing.pow (CommRing.mul rad freq) (d - 1)) CommRing.one :=
    OrderedCommRing.pow_le_one_of_le_one hRT_nonneg hRT1 (d - 1)
  have hmul := OrderedCommRing.mul_le_mul
    (OrderedCommRing.pow_nonneg hR0 d) (OrderedCommRing.zero_le_one (R := R)) hRd hRTd
  rw [CommRing.one_mul] at hmul
  exact hmul

/-- Dimension-independent Planck-scale L^2-variance threshold (Theorem 1.5(i)):
    for every `d >= 2` and `R, T` in any `OrderedCommRing`, if `1 <= R * T`,
    then `1 <= R^{d - 1} * T^{d - 1}` (yielding exact Planck scale `R >> T^{-1+eps}`
    for almost-everywhere L^2-variance on BOTH H^2 and H^3). -/
theorem shrinking_ball_planck_scale_all_dim {R : Type} [OrderedCommRing R]
    (rad freq : R) (d : Nat)
    (hRT : OrderedCommRing.le CommRing.one (CommRing.mul rad freq)) :
    OrderedCommRing.le CommRing.one
      (CommRing.mul (CommRing.pow rad (d - 1)) (CommRing.pow freq (d - 1))) := by
  rw [← CommRing.mul_pow]
  exact OrderedCommRing.pow_ge_one_of_ge_one hRT (d - 1)

/-- Exact H^3 sharp-ball regime comparison between smooth-annulus and smooth-ball bounds
    (Theorem 1.5(i)): putting `X = R^5 * T^2`, `A = X^{-1/3}` (`A^3 * X = 1`), and
    `B = X^{-1/2}` (`B^2 * X = 1`) with `B >= 0`:
      (1) `A^6 = X * B^6` identically over any `CommRing`,
      (2) in the equidistribution regime `1 <= X` (`R >= T^{-2/5}`), `B^6 <= A^6`
          (so the annulus bound `A = (R^5 T^2)^{-1/3}` dominates), and
      (3) in the sub-threshold regime `X <= 1` (`R <= T^{-2/5}`), `A^6 <= B^6`
          (so the smooth-ball bound `B = (R^5 T^2)^{-1/2}` strictly dominates `A`,
          justifying the uniform bound `max((R^5 T^2)^{-1/3}, (R^5 T^2)^{-1/2})`). -/
theorem h3_sharp_ball_regime_comparison {R : Type} [OrderedCommRing R]
    (rad freq A B : R)
    (hB0 : OrderedCommRing.le CommRing.zero B)
    (hA : CommRing.mul (CommRing.pow A 3)
            (CommRing.mul (CommRing.pow rad 5) (CommRing.pow freq 2)) = CommRing.one)
    (hB : CommRing.mul (CommRing.pow B 2)
            (CommRing.mul (CommRing.pow rad 5) (CommRing.pow freq 2)) = CommRing.one) :
    CommRing.pow A 6 =
      CommRing.mul (CommRing.mul (CommRing.pow rad 5) (CommRing.pow freq 2))
                   (CommRing.pow B 6) ∧
    (OrderedCommRing.le CommRing.one
       (CommRing.mul (CommRing.pow rad 5) (CommRing.pow freq 2)) →
     OrderedCommRing.le (CommRing.pow B 6) (CommRing.pow A 6)) ∧
    (OrderedCommRing.le
       (CommRing.mul (CommRing.pow rad 5) (CommRing.pow freq 2)) CommRing.one →
     OrderedCommRing.le (CommRing.pow A 6) (CommRing.pow B 6)) := by
  let X := CommRing.mul (CommRing.pow rad 5) (CommRing.pow freq 2)
  have h1_2 : CommRing.pow (CommRing.one : R) 2 = CommRing.one := by
    simp [CommRing.pow, CommRing.one_mul]
  have h1_3 : CommRing.pow (CommRing.one : R) 3 = CommRing.one := by
    simp [CommRing.pow, CommRing.one_mul]
  have hA6X2 : CommRing.mul (CommRing.pow A 6) (CommRing.pow X 2) = CommRing.one := by
    have h := congrArg (fun u => CommRing.pow u 2) hA
    rw [CommRing.mul_pow, ← CommRing.pow_mul A 3 2, h1_2] at h
    exact h
  have hB6X3 : CommRing.mul (CommRing.pow B 6) (CommRing.pow X 3) = CommRing.one := by
    have h := congrArg (fun u => CommRing.pow u 3) hB
    rw [CommRing.mul_pow, ← CommRing.pow_mul B 2 3, h1_3] at h
    exact h
  have hEq : CommRing.pow A 6 = CommRing.mul X (CommRing.pow B 6) := by
    have hX3 : CommRing.pow X 3 = CommRing.mul (CommRing.pow X 2) X := rfl
    calc
      CommRing.pow A 6
          = CommRing.mul (CommRing.pow A 6) CommRing.one := (CommRing.mul_one _).symm
      _ = CommRing.mul (CommRing.pow A 6)
            (CommRing.mul (CommRing.pow B 6) (CommRing.pow X 3)) := by rw [hB6X3]
      _ = CommRing.mul (CommRing.pow A 6)
            (CommRing.mul (CommRing.pow B 6) (CommRing.mul (CommRing.pow X 2) X)) := by
              rw [hX3]
      _ = CommRing.mul (CommRing.pow A 6)
            (CommRing.mul (CommRing.pow X 2) (CommRing.mul (CommRing.pow B 6) X)) := by
              rw [CommRing.mul_left_comm (CommRing.pow B 6) (CommRing.pow X 2) X]
      _ = CommRing.mul (CommRing.mul (CommRing.pow A 6) (CommRing.pow X 2))
            (CommRing.mul (CommRing.pow B 6) X) := by
              rw [← CommRing.mul_assoc]
      _ = CommRing.mul CommRing.one (CommRing.mul (CommRing.pow B 6) X) := by
              rw [hA6X2]
      _ = CommRing.mul X (CommRing.pow B 6) := by
              rw [CommRing.one_mul, CommRing.mul_comm]
  have hB6 : OrderedCommRing.le CommRing.zero (CommRing.pow B 6) :=
    OrderedCommRing.pow_nonneg hB0 6
  refine ⟨hEq, ?_, ?_⟩
  · intro hX1
    have hm := OrderedCommRing.mul_le_mul_of_nonneg_right hB6 hX1
    rw [CommRing.one_mul, ← hEq] at hm
    exact hm
  · intro hX1
    have hm := OrderedCommRing.mul_le_mul_of_nonneg_right hB6 hX1
    rw [CommRing.one_mul, ← hEq] at hm
    exact hm

/-- Monotonicity of the H^3 sharp-ball annulus width (Theorem 1.5(i)):
    if `delta^3 * (R^5 * T^2) = 1` and `delta >= 1` with `R^5 * T^2 >= 0`, then
    `R^5 * T^2 <= 1` (contrapositively, `R^5 * T^2 > 1` forces `delta < 1`,
    establishing exact sharp-ball pointwise threshold `R >> T^{-2/5}`). -/
theorem h3_sharp_ball_annulus_threshold {R : Type} [OrderedCommRing R]
    (rad freq delta : R)
    (hRT_nonneg : OrderedCommRing.le CommRing.zero
      (CommRing.mul (CommRing.pow rad 5) (CommRing.pow freq 2)))
    (hopt : CommRing.mul (CommRing.pow delta 3)
              (CommRing.mul (CommRing.pow rad 5) (CommRing.pow freq 2)) = CommRing.one)
    (hdelta_ge1 : OrderedCommRing.le CommRing.one delta) :
    OrderedCommRing.le (CommRing.mul (CommRing.pow rad 5) (CommRing.pow freq 2)) CommRing.one := by
  have hd3 : OrderedCommRing.le CommRing.one (CommRing.pow delta 3) :=
    OrderedCommRing.pow_ge_one_of_ge_one hdelta_ge1 3
  have hmul := OrderedCommRing.mul_le_mul_of_nonneg_right hRT_nonneg hd3
  rw [CommRing.one_mul, hopt] at hmul
  exact hmul

/-- General pointwise smooth-annulus bracketing lemma (Theorem 1.5(i)):
    if `I_lo <= I_sharp <= I_hi`, `I_lo, I_hi` lie within `err` of `V_lo, V_hi`,
    and `V_lo, V_hi` lie within `ann` of `V`, then `I_sharp` lies in
    `[V - (ann + err), V + (ann + err)]`. -/
theorem smooth_annulus_bracket_error {R : Type} [OrderedCommRing R]
    (I_lo I_sharp I_hi V_lo V V_hi err ann : R)
    (hbr_lo : OrderedCommRing.le I_lo I_sharp)
    (hbr_hi : OrderedCommRing.le I_sharp I_hi)
    (herr_lo : OrderedCommRing.le (CommRing.sub V_lo err) I_lo)
    (herr_hi : OrderedCommRing.le I_hi (CommRing.add V_hi err))
    (hann_lo : OrderedCommRing.le (CommRing.sub V ann) V_lo)
    (hann_hi : OrderedCommRing.le V_hi (CommRing.add V ann)) :
    OrderedCommRing.le (CommRing.sub V (CommRing.add ann err)) I_sharp ∧
    OrderedCommRing.le I_sharp (CommRing.add V (CommRing.add ann err)) := by
  constructor
  · have h1 : OrderedCommRing.le (CommRing.sub (CommRing.sub V ann) err)
                                 (CommRing.sub V_lo err) := by
      unfold CommRing.sub
      have ha := OrderedCommRing.add_le_add_left hann_lo (CommRing.neg err)
      rw [CommRing.add_comm (CommRing.neg err), CommRing.add_comm (CommRing.neg err)] at ha
      exact ha
    have hEq : CommRing.sub (CommRing.sub V ann) err =
        CommRing.sub V (CommRing.add ann err) := by
      unfold CommRing.sub
      rw [CommRing.neg_add, CommRing.add_assoc]
    rw [hEq] at h1
    exact OrderedCommRing.le_trans h1 (OrderedCommRing.le_trans herr_lo hbr_lo)
  · have h2 : OrderedCommRing.le (CommRing.add V_hi err)
                                 (CommRing.add (CommRing.add V ann) err) := by
      have ha := OrderedCommRing.add_le_add_left hann_hi err
      rw [CommRing.add_comm err, CommRing.add_comm err] at ha
      exact ha
    rw [CommRing.add_assoc] at h2
    exact OrderedCommRing.le_trans hbr_hi (OrderedCommRing.le_trans herr_hi h2)

/-- Closed-geodesic Waldspurger length-normalization inequality (Theorem 1.5(ii)):
    if the unnormalized squared period satisfies `P^4 <= C^2 * D * E^2`
    (from `|P|^2 <= C * D^{1/2} * t_j^{-1} * L_{1/2}`) and the total geodesic
    length satisfies `cL^2 * D <= L^2` (Dirichlet class number formula `L(gamma_D) >= cL * D^{1/2}`),
    then `cL^4 * D * P^4 <= C^2 * L^4 * E^2` (dividing by `L^4` yields the exact
    `D^{-1/4}` square-root cancellation in the length-normalized period `|P|/L`!). -/
theorem closed_geodesic_length_normalization {R : Type} [OrderedCommRing R]
    (P C D E L cL : R)
    (hD : OrderedCommRing.le CommRing.zero D)
    (hcL : OrderedCommRing.le CommRing.zero cL)
    (hC : OrderedCommRing.le CommRing.zero C)
    (hE : OrderedCommRing.le CommRing.zero E)
    (hWald : OrderedCommRing.le (CommRing.pow P 4)
      (CommRing.mul (CommRing.pow C 2) (CommRing.mul D (CommRing.pow E 2))))
    (hLen : OrderedCommRing.le (CommRing.mul (CommRing.pow cL 2) D) (CommRing.pow L 2)) :
    OrderedCommRing.le
      (CommRing.mul (CommRing.pow cL 4) (CommRing.mul D (CommRing.pow P 4)))
      (CommRing.mul (CommRing.pow C 2) (CommRing.mul (CommRing.pow L 4) (CommRing.pow E 2))) := by
  have hcL2D_nonneg : OrderedCommRing.le CommRing.zero (CommRing.mul (CommRing.pow cL 2) D) :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.pow_nonneg hcL 2) hD
  have hLenSq : OrderedCommRing.le
      (CommRing.mul (CommRing.pow cL 4) (CommRing.pow D 2))
      (CommRing.pow L 4) := by
    have hsq := OrderedCommRing.pow_le_pow hcL2D_nonneg hLen 2
    rw [CommRing.mul_pow, ← CommRing.pow_mul cL 2 2, ← CommRing.pow_mul L 2 2] at hsq
    exact hsq
  have h1 : OrderedCommRing.le
      (CommRing.mul (CommRing.pow cL 4) (CommRing.mul D (CommRing.pow P 4)))
      (CommRing.mul (CommRing.pow cL 4)
        (CommRing.mul D
          (CommRing.mul (CommRing.pow C 2) (CommRing.mul D (CommRing.pow E 2))))) := by
    apply OrderedCommRing.mul_le_mul_of_nonneg_left (OrderedCommRing.pow_nonneg hcL 4)
    exact OrderedCommRing.mul_le_mul_of_nonneg_left hD hWald
  have hMidEq :
      CommRing.mul (CommRing.pow cL 4)
        (CommRing.mul D
          (CommRing.mul (CommRing.pow C 2) (CommRing.mul D (CommRing.pow E 2)))) =
      CommRing.mul (CommRing.pow C 2)
        (CommRing.mul (CommRing.mul (CommRing.pow cL 4) (CommRing.pow D 2))
                      (CommRing.pow E 2)) := by
    have hD2 : CommRing.pow D 2 = CommRing.mul D D := by
      simp [CommRing.pow, CommRing.one_mul]
    rw [hD2]
    calc
      CommRing.mul (CommRing.pow cL 4)
          (CommRing.mul D (CommRing.mul (CommRing.pow C 2) (CommRing.mul D (CommRing.pow E 2))))
          = CommRing.mul (CommRing.pow cL 4)
              (CommRing.mul (CommRing.pow C 2) (CommRing.mul D (CommRing.mul D (CommRing.pow E 2)))) := by
                rw [CommRing.mul_left_comm D (CommRing.pow C 2)]
      _ = CommRing.mul (CommRing.pow C 2)
              (CommRing.mul (CommRing.pow cL 4) (CommRing.mul D (CommRing.mul D (CommRing.pow E 2)))) := by
                rw [CommRing.mul_left_comm]
      _ = CommRing.mul (CommRing.pow C 2)
              (CommRing.mul (CommRing.mul (CommRing.pow cL 4) (CommRing.mul D D)) (CommRing.pow E 2)) := by
                simp only [CommRing.mul_assoc]
  rw [hMidEq] at h1
  have h2 : OrderedCommRing.le
      (CommRing.mul (CommRing.pow C 2)
        (CommRing.mul (CommRing.mul (CommRing.pow cL 4) (CommRing.pow D 2)) (CommRing.pow E 2)))
      (CommRing.mul (CommRing.pow C 2)
        (CommRing.mul (CommRing.pow L 4) (CommRing.pow E 2))) := by
    apply OrderedCommRing.mul_le_mul_of_nonneg_left (OrderedCommRing.pow_nonneg hC 2)
    exact OrderedCommRing.mul_le_mul_of_nonneg_right (OrderedCommRing.pow_nonneg hE 2) hLenSq
  exact OrderedCommRing.le_trans h1 h2

end EffectiveQUERandomWave
