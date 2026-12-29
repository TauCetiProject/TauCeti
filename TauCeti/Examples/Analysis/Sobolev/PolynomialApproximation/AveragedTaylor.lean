/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.IntervalDomain
public import TauCeti.Analysis.Sobolev.PolynomialApproximation.AveragedTaylor
import TauCeti.Analysis.Calculus.Taylor.Monomial
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Averaged Taylor polynomials of `1`, `x`, `x²` on `(-1, 1)`

On the interval `(-1, 1)` in `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, realized as
`TauCeti.PDE.intervalDomain (-1) 1`, take a cutoff `φ` that is `C^m`, compactly supported in
`(-1, 1)` and of integral one, and write `μ_r = ∫ y ^ r φ(y) dy` for its moments. This file
computes the averaged Taylor polynomials `Q^m = TauCeti.averagedTaylorPolynomial` of the
monomials `x ↦ x ^ r`, as elements of `L¹(-1, 1)`, by hand.

* **The general formula.** `Q^m (x ^ r)` is the polynomial
  `x ↦ ∑_{k ≤ m} (r choose k) ∫ y ^ (r - k) (x - y) ^ k φ(y) dy`, obtained by averaging the Taylor
  polynomials of `x ^ r` against `φ`.
* **Reproduction.** If `r ≤ m`, then `Q^m (x ^ r) = x ^ r`: this covers `Q⁰ 1`, `Q¹ 1`, `Q¹ x`,
  `Q² 1`, `Q² x` and `Q² x²`.
* **Truncation.** `Q⁰ (x ^ r)` is the constant `μ_r`, and `Q¹ (x ^ (r + 1))` is
  `x ↦ (r + 1) μ_r x - r μ_{r+1}`; in particular `Q⁰ x = μ₁`, `Q⁰ x² = μ₂` and
  `Q¹ x² = 2 μ₁ x - μ₂`.
* **Even cutoffs.** If `φ` is even, every odd moment vanishes, so `Q⁰ x = 0` and `Q¹ x² = -μ₂`
  (the latter is `TauCeti.averagedTaylorPolynomial_sq_one_of_even`).
* **Nonnegative cutoffs.** If `φ ≥ 0`, then `0 < μ₂ < 1`, so `Q⁰ x²` is a constant in `(0, 1)`
  and, for even `φ`, `Q¹ x²` is a constant in `(-1, 0)`: neither reproduces `x²`, so the degree
  of the averaged Taylor polynomial is truly truncated. The normalized bump
  `(TauCeti.ballBump 0 _).normed volume` of radius one satisfies all these hypotheses.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Definitions 4.1.1 and 4.1.3 and Proposition 4.1.9.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Pointwise

namespace TauCeti.Examples.AveragedTaylorInterval

open PDE (intervalDomain isBounded_intervalDomain coe_intervalDomain_sub_add_eq_ball)

/-! ### The interval and the monomials -/

/-- The interval `(-1, 1)` in `ℝ¹`. -/
abbrev interval : Set (EuclideanSpace ℝ (Fin 1)) :=
  intervalDomain (-1) 1

/-- The interval `(-1, 1)` is the unit ball of `ℝ¹`. -/
theorem interval_eq_ball : interval = ball 0 1 := by
  simpa using coe_intervalDomain_sub_add_eq_ball (0 : EuclideanSpace ℝ (Fin 1)) 1

/-- The monomial `x ↦ x ^ r` on `ℝ¹` is smooth. -/
theorem contDiff_monomial (r : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ r :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow r

/-- The monomial `x ↦ x ^ r` on `ℝ¹` is a polynomial function of degree at most `r`. -/
theorem monomial_mem_polynomialsDegLE (r : ℕ) :
    (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ r) ∈ polynomialsDegLE (Fin 1) r := by
  simpa [Pi.pow_def] using pow_mem_polynomialsDegLE
    ((coordinate_mem_polynomialsDegLE_iff (ι := Fin 1) (m := 1) (i := 0)).2 le_rfl) r

/-- The monomial `x ↦ x ^ r` is integrable on `(-1, 1)`. -/
theorem memLp_monomial (r : ℕ) :
    MemLp (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ r) 1 (volume.restrict interval) :=
  (contDiff_monomial r (n := 0)).continuous.memLp_restrict_of_isBounded
    isBounded_intervalDomain 1

/-- The monomial `x ↦ x ^ r` as an element of `L¹(-1, 1)`. -/
def monomial (r : ℕ) : Lp ℝ 1 (volume.restrict interval) :=
  (memLp_monomial r).toLp fun z ↦ z 0 ^ r

/-- The class `TauCeti.Examples.AveragedTaylorInterval.monomial r` is represented by `x ↦ x ^ r`. -/
theorem coeFn_monomial (r : ℕ) :
    (monomial r : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict interval]
      fun z ↦ z 0 ^ r :=
  (memLp_monomial r).coeFn_toLp

/-! ### The averaged Taylor polynomials of the monomials -/

variable {φ : EuclideanSpace ℝ (Fin 1) → ℝ}

/-- **The averaged Taylor polynomial of a monomial.** For a `C^m` cutoff `φ` compactly supported
in `(-1, 1)`, `Q^m (x ^ r) (x) = ∑_{k ≤ m} (r choose k) ∫ y ^ (r - k) (x - y) ^ k φ(y) dy`. -/
theorem averagedTaylorPolynomial_monomial_apply {m : ℕ} (hφ : ContDiff ℝ m φ)
    (hsupp : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ interval) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (averagedTaylorPolynomial (volume.restrict interval) m φ hφ hsupp (monomial r) :
        EuclideanSpace ℝ (Fin 1) → ℝ) x =
      ∑ k ∈ Finset.range (m + 1),
        (r.choose k : ℝ) * ∫ y, y 0 ^ (r - k) * (x 0 - y 0) ^ k * φ y := by
  rw [averagedTaylorPolynomial_restrict_eq_integral_taylorPolynomial hφ hsupp hφΩ
    (fun _ _ ↦ (contDiff_monomial r).contDiffAt) (coeFn_monomial r)]
  have htaylor (y : EuclideanSpace ℝ (Fin 1)) :
      taylorPolynomial m (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ r) y x =
        ∑ k ∈ Finset.range (m + 1), (r.choose k : ℝ) * y 0 ^ (r - k) * (x 0 - y 0) ^ k :=
    taylorPolynomial_clm_pow m r (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y x
  have hint (k : ℕ) : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (r.choose k : ℝ) * y 0 ^ (r - k) * (x 0 - y 0) ^ k * φ y) := by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hsupp.mul_left
  simp_rw [htaylor, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_const_mul]
  simp_rw [mul_assoc]

/-- **Reproduction.** For a `C^m` cutoff of integral one compactly supported in `(-1, 1)`, the
averaged Taylor polynomial of degree `m` fixes `x ↦ x ^ r` whenever `r ≤ m`. -/
theorem averagedTaylorPolynomial_monomial_of_le {m r : ℕ} (hφ : ContDiff ℝ m φ)
    (hsupp : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ interval) (hφ1 : ∫ y, φ y = 1)
    (hrm : r ≤ m) :
    (averagedTaylorPolynomial (volume.restrict interval) m φ hφ hsupp (monomial r) :
        EuclideanSpace ℝ (Fin 1) → ℝ) = fun z ↦ z 0 ^ r :=
  congrArg Subtype.val (averagedTaylorPolynomial_toLp_eq_self hφ hsupp hφΩ hφ1
    (polynomialsDegLE_mono (Fin 1) hrm (monomial_mem_polynomialsDegLE r)) (memLp_monomial r))

/-- **Degree zero.** `Q⁰ (x ^ r)` is the constant `μ_r = ∫ y ^ r φ(y) dy`. -/
theorem averagedTaylorPolynomial_zero_monomial (hφ : ContDiff ℝ (0 : ℕ) φ)
    (hsupp : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ interval) (r : ℕ) :
    (averagedTaylorPolynomial (volume.restrict interval) 0 φ hφ hsupp (monomial r) :
        EuclideanSpace ℝ (Fin 1) → ℝ) = fun _ ↦ ∫ y, y 0 ^ r * φ y := by
  ext x
  simp [averagedTaylorPolynomial_monomial_apply hφ hsupp hφΩ r x]

/-- **Degree one.** `Q¹ (x ^ (r + 1))` is the affine function `x ↦ (r + 1) μ_r x - r μ_{r+1}`. In
particular `Q¹ x² = 2 μ₁ x - μ₂`. -/
theorem averagedTaylorPolynomial_one_monomial_succ (hφ : ContDiff ℝ (1 : ℕ) φ)
    (hsupp : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ interval) (r : ℕ) :
    (averagedTaylorPolynomial (volume.restrict interval) 1 φ hφ hsupp (monomial (r + 1)) :
        EuclideanSpace ℝ (Fin 1) → ℝ) = fun x ↦
      (r + 1) * (∫ y, y 0 ^ r * φ y) * x 0 - r * ∫ y, y 0 ^ (r + 1) * φ y := by
  ext x
  have hc := hφ.continuous
  have hsplit : ∫ y, y 0 ^ r * (x 0 - y 0) * φ y =
      x 0 * (∫ y, y 0 ^ r * φ y) - ∫ y, y 0 ^ (r + 1) * φ y := by
    rw [← integral_const_mul, ← integral_sub]
    · exact integral_congr_ae (.of_forall fun y ↦ by simp only; ring)
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
        hsupp.mul_left.mul_left
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hsupp.mul_left
  rw [averagedTaylorPolynomial_monomial_apply hφ hsupp hφΩ (r + 1) x, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, mul_one,
    Nat.sub_zero, Nat.add_sub_cancel, hsplit]
  push_cast
  ring

/-! ### Even and nonnegative cutoffs -/

/-- For an even cutoff, every odd moment vanishes, so `Q⁰ (x ^ r) = 0` for odd `r`; in particular
`Q⁰ x = 0`. -/
theorem averagedTaylorPolynomial_zero_monomial_of_odd (hφ : ContDiff ℝ (0 : ℕ) φ)
    (hsupp : HasCompactSupport φ) (heven : ∀ y, φ (-y) = φ y) {r : ℕ} (hr : Odd r) :
    (averagedTaylorPolynomial (volume.restrict interval) 0 φ hφ hsupp (monomial r) :
        EuclideanSpace ℝ (Fin 1) → ℝ) = 0 := by
  ext x
  have hsymm : -interval = interval := by
    ext y
    simp only [Set.mem_neg, SetLike.mem_coe, PDE.mem_intervalDomain, PiLp.neg_apply, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [averagedTaylorPolynomial_apply, Pi.zero_apply,
    integral_congr_ae ((coeFn_monomial r).mono fun y hy ↦ by rw [hy])]
  exact setIntegral_eq_zero_of_odd hsymm
    (.of_forall fun y ↦ by simp [heven y, hr.neg_pow])

/-- A function vanishing outside the compact set `tsupport φ`, for an integrable `φ`, times a
continuous function is integrable. -/
private theorem integrable_mul_of_hasCompactSupport {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : Continuous g) (hsupp : HasCompactSupport φ) (hφi : Integrable φ) :
    Integrable fun y ↦ g y * φ y :=
  (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right _ _).trans (subset_tsupport φ))).1
    (hφi.integrableOn.continuousOn_mul hg.continuousOn hsupp)

/-- Against a nonnegative compactly supported weight `φ` of integral one, a continuous function
that is positive almost everywhere on the support of `φ` has positive integral. -/
private theorem integral_mul_pos {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg : Continuous g)
    (hsupp : HasCompactSupport φ) (hφ0 : 0 ≤ φ) (hφ1 : ∫ y, φ y = 1)
    (hgφ : ∀ᵐ y, φ y ≠ 0 → 0 < g y) : 0 < ∫ y, g y * φ y := by
  have hφi : Integrable φ := .of_integral_ne_zero (by rw [hφ1]; exact one_ne_zero)
  have hnn : 0 ≤ᵐ[volume] fun y ↦ g y * φ y := hgφ.mono fun y hy ↦ by
    by_cases h : φ y = 0
    · simp [h]
    · exact mul_nonneg (hy h).le (hφ0 y)
  refine (integral_nonneg_of_ae hnn).lt_of_ne fun h ↦ ?_
  -- If the integral vanishes, then `g φ = 0` almost everywhere, hence `φ = 0` almost everywhere.
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
    (integrable_mul_of_hasCompactSupport hg hsupp hφi)).1 h.symm
  have hφae : φ =ᵐ[volume] 0 := by
    filter_upwards [hae, hgφ] with y hy hgy
    by_contra h
    exact mul_ne_zero (hgy h).ne' h hy
  rw [integral_congr_ae hφae] at hφ1
  simp at hφ1

/-- For a nonnegative compactly supported cutoff of integral one, the second moment `μ₂` is
positive. -/
theorem integral_sq_mul_pos (hsupp : HasCompactSupport φ) (hφ0 : 0 ≤ φ) (hφ1 : ∫ y, φ y = 1) :
    0 < ∫ y, y 0 ^ 2 * φ y :=
  integral_mul_pos (by fun_prop) hsupp hφ0 hφ1 <| by
    filter_upwards [Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin 1))] with y hy _
    have hy0 : y 0 ≠ 0 := fun h ↦ hy (by ext i; fin_cases i; simpa using h)
    positivity

/-- For a nonnegative compactly supported cutoff of integral one supported in `(-1, 1)`, the
second moment `μ₂` is less than one. -/
theorem integral_sq_mul_lt_one (hsupp : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ interval)
    (hφ0 : 0 ≤ φ) (hφ1 : ∫ y, φ y = 1) : ∫ y, y 0 ^ 2 * φ y < 1 := by
  have hpos : 0 < ∫ y, (1 - y 0 ^ 2) * φ y :=
    integral_mul_pos (by fun_prop) hsupp hφ0 hφ1 <| .of_forall fun y hy ↦ by
      have hy : y 0 ∈ Ioo (-1 : ℝ) 1 := by simpa using hφΩ (subset_tsupport φ hy)
      nlinarith [hy.1, hy.2]
  have hφi : Integrable φ := .of_integral_ne_zero (by rw [hφ1]; exact one_ne_zero)
  simp_rw [sub_mul, one_mul] at hpos
  rw [integral_sub hφi (integrable_mul_of_hasCompactSupport (g := fun y ↦ y 0 ^ 2)
    (by fun_prop) hsupp hφi), hφ1] at hpos
  linarith

/-- For a nonnegative `C⁰` cutoff of integral one supported in `(-1, 1)`, every value of `Q⁰ x²`
lies in `(0, 1)`. Since `x²` vanishes at `0`, `Q⁰ x²` is not `x²`. -/
theorem averagedTaylorPolynomial_zero_monomial_two_apply_mem_Ioo (hφ : ContDiff ℝ (0 : ℕ) φ)
    (hsupp : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ interval) (hφ0 : 0 ≤ φ)
    (hφ1 : ∫ y, φ y = 1) (x : EuclideanSpace ℝ (Fin 1)) :
    (averagedTaylorPolynomial (volume.restrict interval) 0 φ hφ hsupp (monomial 2) :
        EuclideanSpace ℝ (Fin 1) → ℝ) x ∈ Ioo 0 1 := by
  rw [averagedTaylorPolynomial_zero_monomial hφ hsupp hφΩ]
  exact ⟨integral_sq_mul_pos hsupp hφ0 hφ1, integral_sq_mul_lt_one hsupp hφΩ hφ0 hφ1⟩

/-- For a nonnegative even `C¹` cutoff of integral one supported in `(-1, 1)`, every value of
`Q¹ x²` lies in `(-1, 0)`, since `Q¹ x²` is the constant `-μ₂`. As `x²` is nonnegative, `Q¹ x²` is
not `x²`. -/
theorem averagedTaylorPolynomial_one_monomial_two_apply_mem_Ioo (hφ : ContDiff ℝ (1 : ℕ) φ)
    (hsupp : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ interval) (heven : ∀ y, φ (-y) = φ y)
    (hφ0 : 0 ≤ φ) (hφ1 : ∫ y, φ y = 1) (x : EuclideanSpace ℝ (Fin 1)) :
    (averagedTaylorPolynomial (volume.restrict interval) 1 φ hφ hsupp (monomial 2) :
        EuclideanSpace ℝ (Fin 1) → ℝ) x ∈ Ioo (-1) 0 := by
  rw [monomial, averagedTaylorPolynomial_sq_one_of_even hφ hsupp hφΩ heven 0]
  exact ⟨neg_lt_neg (integral_sq_mul_lt_one hsupp hφΩ hφ0 hφ1),
    neg_neg_of_pos (integral_sq_mul_pos hsupp hφ0 hφ1)⟩

/-! ### The normalized bump of radius one -/

/-- The normalized bump `(ballBump 0 _).normed volume` of radius one is supported in `(-1, 1)`. -/
theorem tsupport_normed_ballBump_subset_interval :
    tsupport ((ballBump (0 : EuclideanSpace ℝ (Fin 1)) one_pos).normed volume) ⊆ interval :=
  interval_eq_ball ▸ tsupport_normed_ballBump_subset_ball volume 0 one_pos

/-- With the normalized bump of radius one as cutoff, every value of `Q¹ x²` on `(-1, 1)` lies in
`(-1, 0)`. -/
theorem averagedTaylorPolynomial_normed_ballBump_one_monomial_two_apply_mem_Ioo
    (x : EuclideanSpace ℝ (Fin 1)) :
    (averagedTaylorPolynomial (volume.restrict interval) 1
        ((ballBump (0 : EuclideanSpace ℝ (Fin 1)) one_pos).normed volume)
        ((ballBump 0 one_pos).contDiff_normed (n := (1 : ℕ)))
        (ballBump 0 one_pos).hasCompactSupport_normed (monomial 2) :
        EuclideanSpace ℝ (Fin 1) → ℝ) x ∈ Ioo (-1) 0 :=
  averagedTaylorPolynomial_one_monomial_two_apply_mem_Ioo _ _
    tsupport_normed_ballBump_subset_interval (ballBump 0 one_pos).normed_neg
    (ballBump 0 one_pos).nonneg_normed (ballBump 0 one_pos).integral_normed x

end TauCeti.Examples.AveragedTaylorInterval
