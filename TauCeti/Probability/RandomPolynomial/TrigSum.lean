/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Probability.RandomPolynomial.ZeroGram
public import TauCeti.Probability.RandomPolynomial.Nonvanishing
import TauCeti.Probability.RandomPolynomial.EdelmanKostlan

/-!
# Random trigonometric sums

For amplitudes `σ k` and frequencies `ν k`, a random trigonometric sum is
`∑ k, σ k * (c (inl k) * cos (ν k * t) + c (inr k) * sin (ν k * t))` with independent standard
normal coefficients `c`. It is the random linear combination of the functions
`TauCeti.trigFamily σ ν`, namely `σ k * cos (ν k * t)` and `σ k * sin (ν k * t)`.

For the identity covariance, the value vector `v` and derivative vector `w` of this family satisfy
`v ⬝ᵥ v = ∑ k, σ k ^ 2`, `v ⬝ᵥ w = 0` and `w ⬝ᵥ w = ∑ k, ν k ^ 2 * σ k ^ 2` at every `t`. So the
Gram expression `Matrix.zeroGram` of the family is the constant
`(∑ k, σ k ^ 2) * ∑ k, ν k ^ 2 * σ k ^ 2`, positive exactly when some `ν k * σ k` is nonzero.
The Edelman–Kostlan zero intensity `Matrix.zeroIntensity`, which is
`√(v ⬝ᵥ v * w ⬝ᵥ w - (v ⬝ᵥ w) ^ 2) / (π * v ⬝ᵥ v)`, is therefore the constant
`π⁻¹ (∑ k, ν k ^ 2 * σ k ^ 2 / ∑ k, σ k ^ 2) ^ (1/2)`, and if `∑ k, σ k ^ 2 > 0` the mean number of
zeros in a Borel set is this constant times the Lebesgue measure of the set.

When every `ν k * σ k` vanishes the sum is the constant `∑ k, σ k * c (inl k)` in `t`, and if
`∑ k, σ k ^ 2 > 0` it almost surely has no zero at all.

## Main results

* `TauCeti.sum_mul_trigFamily`: the random combination of `TauCeti.trigFamily σ ν` is the
  trigonometric sum.
* `TauCeti.zeroGram_one_trigFamily`: the Gram expression of the family is
  `(∑ k, σ k ^ 2) * ∑ k, ν k ^ 2 * σ k ^ 2`.
* `TauCeti.zeroGram_one_trigFamily_pos_iff`: it is positive if and only if some `ν k * σ k ≠ 0`.
* `TauCeti.zeroIntensity_one_trigFamily`: the zero intensity of the family is
  `√(∑ k, ν k ^ 2 * σ k ^ 2 / ∑ k, σ k ^ 2) / π`.
* `ProbabilityTheory.HasLaw.lintegral_encard_trigSum_zeros_eq`: if `∑ k, σ k ^ 2 > 0`, the mean
  number of zeros of the random sum in a Borel set `B` is the Lebesgue measure of `B` times this
  intensity.
* `ProbabilityTheory.HasLaw.lintegral_encard_trigSum_zeros_eq_zero`: if every `ν k * σ k`
  vanishes and `∑ k, σ k ^ 2 > 0`, the mean number of zeros of the random sum in any set is `0`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*,
  Bull. Amer. Math. Soc. (N.S.) 32 (1995), 1–37, §3.2.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix

namespace TauCeti

variable {κ : Type*} (σ ν : κ → ℝ)

/-- The functions `σ k * cos (ν k * t)` (index `inl k`) and `σ k * sin (ν k * t)` (index `inr k`)
whose random linear combinations are the random trigonometric sums. -/
def trigFamily : κ ⊕ κ → ℝ → ℝ :=
  Sum.elim (fun k t ↦ σ k * cos (ν k * t)) (fun k t ↦ σ k * sin (ν k * t))

@[simp]
theorem trigFamily_inl (k : κ) (t : ℝ) : trigFamily σ ν (.inl k) t = σ k * cos (ν k * t) := (rfl)

@[simp]
theorem trigFamily_inr (k : κ) (t : ℝ) : trigFamily σ ν (.inr k) t = σ k * sin (ν k * t) := (rfl)

/-- Every function of the family is smooth. -/
theorem contDiff_trigFamily {n : WithTop ℕ∞} (i : κ ⊕ κ) : ContDiff ℝ n (trigFamily σ ν i) := by
  rcases i with k | k
  · rw [funext (trigFamily_inl σ ν k)]; fun_prop
  · rw [funext (trigFamily_inr σ ν k)]; fun_prop

@[simp]
theorem deriv_trigFamily_inl (k : κ) (t : ℝ) :
    deriv (trigFamily σ ν (.inl k)) t = -(σ k * ν k * sin (ν k * t)) := by
  have := ((hasDerivAt_id' t).const_mul (ν k)).cos.const_mul (σ k)
  rw [funext (trigFamily_inl σ ν k), this.deriv]
  ring

@[simp]
theorem deriv_trigFamily_inr (k : κ) (t : ℝ) :
    deriv (trigFamily σ ν (.inr k)) t = σ k * ν k * cos (ν k * t) := by
  have := ((hasDerivAt_id' t).const_mul (ν k)).sin.const_mul (σ k)
  rw [funext (trigFamily_inr σ ν k), this.deriv]
  ring

/-- When every product `ν k * σ k` vanishes, each function of the family is constant: the cosine
terms equal `σ k` and the sine terms `0`. -/
theorem trigFamily_eq_of_forall_mul_eq_zero {σ ν : κ → ℝ} (hνσ : ∀ k, ν k * σ k = 0)
    (i : κ ⊕ κ) (t : ℝ) :
    trigFamily σ ν i t = Sum.elim σ 0 i := by
  rcases i with k | k <;> rcases mul_eq_zero.1 (hνσ k) with h | h <;> simp [h]

variable [Fintype κ]

/-- The random linear combination of the family is the random trigonometric sum. -/
theorem sum_mul_trigFamily (c : κ ⊕ κ → ℝ) (t : ℝ) :
    ∑ i, c i * trigFamily σ ν i t =
      ∑ k, σ k * (c (.inl k) * cos (ν k * t) + c (.inr k) * sin (ν k * t)) := by
  simp only [Fintype.sum_sum_type, trigFamily_inl, trigFamily_inr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The value vector of the family has squared length `∑ k, σ k ^ 2` at every point. -/
@[simp]
theorem trigFamily_dotProduct_trigFamily (t : ℝ) :
    (trigFamily σ ν · t) ⬝ᵥ (trigFamily σ ν · t) = ∑ k, σ k ^ 2 := by
  simp only [dotProduct, Fintype.sum_sum_type, trigFamily_inl, trigFamily_inr,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination σ k ^ 2 * cos_sq_add_sin_sq (ν k * t)

/-- The value and derivative vectors of the family are orthogonal at every point. -/
@[simp]
theorem trigFamily_dotProduct_deriv_trigFamily (t : ℝ) :
    (trigFamily σ ν · t) ⬝ᵥ (fun i ↦ deriv (trigFamily σ ν i) t) = 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, trigFamily_inl, trigFamily_inr,
    deriv_trigFamily_inl, deriv_trigFamily_inr, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ ↦ by ring

/-- The derivative vector of the family has squared length `∑ k, ν k ^ 2 * σ k ^ 2` at every
point. -/
@[simp]
theorem deriv_trigFamily_dotProduct_deriv_trigFamily (t : ℝ) :
    (fun i ↦ deriv (trigFamily σ ν i) t) ⬝ᵥ (fun i ↦ deriv (trigFamily σ ν i) t) =
      ∑ k, ν k ^ 2 * σ k ^ 2 := by
  simp only [dotProduct, Fintype.sum_sum_type, deriv_trigFamily_inl, deriv_trigFamily_inr,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination (ν k * σ k) ^ 2 * sin_sq_add_cos_sq (ν k * t)

section DecidableEq

variable [DecidableEq κ]

/-- For independent standard normal coefficients, the Gram expression of the family is the
constant `(∑ k, σ k ^ 2) * ∑ k, ν k ^ 2 * σ k ^ 2`. -/
@[simp]
theorem zeroGram_one_trigFamily (t : ℝ) :
    (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ).zeroGram (trigFamily σ ν) t =
      (∑ k, σ k ^ 2) * ∑ k, ν k ^ 2 * σ k ^ 2 := by
  simp [Matrix.zeroGram_def]

/-- The Gram expression of the family is positive exactly when some product `ν k * σ k` of a
frequency and its amplitude is nonzero. -/
theorem zeroGram_one_trigFamily_pos_iff (t : ℝ) :
    0 < (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ).zeroGram (trigFamily σ ν) t ↔ ∃ k, ν k * σ k ≠ 0 := by
  have hσ : (0 < ∑ k, σ k ^ 2) ↔ ∃ k, σ k ≠ 0 := by
    simp [Finset.sum_pos_iff_of_nonneg fun k _ ↦ sq_nonneg (σ k), sq_pos_iff]
  have hνσ : (0 < ∑ k, ν k ^ 2 * σ k ^ 2) ↔ ∃ k, ν k * σ k ≠ 0 := by
    simp [← mul_pow, Finset.sum_pos_iff_of_nonneg fun k _ ↦ sq_nonneg (ν k * σ k), sq_pos_iff]
  rw [zeroGram_one_trigFamily]
  constructor
  · intro h
    exact hνσ.1 (pos_of_mul_pos_right h (Finset.sum_nonneg fun k _ ↦ sq_nonneg (σ k)))
  · rintro ⟨k, hk⟩
    exact mul_pos (hσ.2 ⟨k, right_ne_zero_of_mul hk⟩) (hνσ.2 ⟨k, hk⟩)

/-- For independent standard normal coefficients, the zero intensity of the family is the constant
`√(∑ k, ν k ^ 2 * σ k ^ 2 / ∑ k, σ k ^ 2) / π`: up to the factor `π⁻¹`, the root mean square of the
frequencies `ν k` with weights `σ k ^ 2`. -/
@[simp]
theorem zeroIntensity_one_trigFamily (t : ℝ) :
    (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ).zeroIntensity (trigFamily σ ν) t =
      √((∑ k, ν k ^ 2 * σ k ^ 2) / ∑ k, σ k ^ 2) / π := by
  have hσ : 0 ≤ ∑ k, σ k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (σ k)
  rw [Matrix.zeroIntensity_def, zeroGram_one_trigFamily, Matrix.one_mulVec,
    trigFamily_dotProduct_trigFamily, sqrt_mul hσ, sqrt_div' _ hσ, mul_comm π, ← div_div,
    mul_div_right_comm, sqrt_div_self', one_div_mul_eq_div]

end DecidableEq

variable {σ ν}

/-- **The zeros of a random trigonometric sum.** Let the coefficients `c (inl k)` and `c (inr k)` be
independent standard normal variables, and let `∑ k, σ k ^ 2 > 0`. Then the mean number of zeros of
`∑ k, σ k * (c (inl k) * cos (ν k * t) + c (inr k) * sin (ν k * t))` in a Borel set `B` is the
Lebesgue measure of `B` times `√(∑ k, ν k ^ 2 * σ k ^ 2 / ∑ k, σ k ^ 2) / π`.

If all `σ k` vanish then so does the sum, and every point of `B` is a zero. -/
theorem _root_.ProbabilityTheory.HasLaw.lintegral_encard_trigSum_zeros_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Ω → EuclideanSpace ℝ (κ ⊕ κ)} (hc : HasLaw c (stdGaussian (EuclideanSpace ℝ (κ ⊕ κ))) P)
    (hσ : 0 < ∑ k, σ k ^ 2) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ ω, {t ∈ B | ∑ k, σ k * (c ω (.inl k) * cos (ν k * t) +
        c ω (.inr k) * sin (ν k * t)) = 0}.encard ∂P =
      volume B * ENNReal.ofReal (√((∑ k, ν k ^ 2 * σ k ^ 2) / ∑ k, σ k ^ 2) / π) := by
  classical
  rw [← multivariateGaussian_zero_one] at hc
  simp_rw [← sum_mul_trigFamily]
  rw [lintegral_encard_zeros_eq .one hc isOpen_univ
    (fun i ↦ ((contDiff_trigFamily σ ν (n := 1) i).differentiable one_ne_zero).differentiableOn)
    hB (Set.subset_univ B) fun t _ ↦ by simpa using hσ]
  simp only [zeroIntensity_one_trigFamily, setLIntegral_const, mul_comm]

/-- **Random trigonometric sums with zero frequencies.** If every product `ν k * σ k` of a
frequency and its amplitude vanishes and `∑ k, σ k ^ 2 > 0`, then for independent standard
normal coefficients the mean number of zeros of the random sum
`∑ k, σ k * (c (inl k) * cos (ν k * t) + c (inr k) * sin (ν k * t))` in any set is `0`. The sum
does not depend on `t` there, by `TauCeti.trigFamily_eq_of_forall_mul_eq_zero`. -/
theorem _root_.ProbabilityTheory.HasLaw.lintegral_encard_trigSum_zeros_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Ω → EuclideanSpace ℝ (κ ⊕ κ)} (hc : HasLaw c (stdGaussian (EuclideanSpace ℝ (κ ⊕ κ))) P)
    (hσ : 0 < ∑ k, σ k ^ 2) (hνσ : ∀ k, ν k * σ k = 0) (B : Set ℝ) :
    ∫⁻ ω, {t ∈ B | ∑ k, σ k * (c ω (.inl k) * cos (ν k * t) +
        c ω (.inr k) * sin (ν k * t)) = 0}.encard ∂P = 0 := by
  classical
  rw [← multivariateGaussian_zero_one] at hc
  simp_rw [← sum_mul_trigFamily]
  refine lintegral_encard_zeros_eq_zero_of_eqOn Matrix.PosSemidef.one hc
    (fun i t _ ↦ trigFamily_eq_of_forall_mul_eq_zero hνσ i t) ?_
  simpa [dotProduct, Fintype.sum_sum_type, sq] using hσ

end TauCeti
