/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

/-!
# Examples for the two Paley–Zygmund bounds

For the uniform law on zero and two at half the mean, the ordinary and variance bounds have
right sides one and five eighths. Constant observables show when the variance bound is exact
and why the ordinary bound can fail at a negative fraction of the mean.
-/

public section

open MeasureTheory Measure ProbabilityTheory

namespace TauCeti.Examples

/-- At threshold half the mean of a fair zero-or-two observation, the common left side is
one quarter, the ordinary right side is one, and the variance right side is five eighths. -/
theorem paleyZygmund_two_atom_bounds :
    let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let μ := bernoulliMeasure (2 : ℝ) 0 p
    let m := ∫ x, x ∂μ
    let tail := μ.real (Set.Ioi ((1 / 2 : ℝ) * m))
    (1 - 1 / 2 : ℝ) ^ 2 * m ^ 2 = 1 / 4 ∧
      tail * (∫ x, x ^ 2 ∂μ) = 1 ∧ tail * (variance id μ + (1 - 1 / 2) ^ 2 * m ^ 2) = 5 / 8 := by
  intro p μ m tail
  have hm : m = 1 := by norm_num [m, μ, integral_bernoulliMeasure, p, smul_eq_mul]
  have h₂ : (∫ x, x ^ 2 ∂μ) = 2 := by norm_num [μ, integral_bernoulliMeasure, p, smul_eq_mul]
  have ht : tail = 1 / 2 := by
    dsimp only [tail]
    rw [hm, mul_one]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (s := Set.Ioi (1 / 2 : ℝ))
      measurableSet_Ioi (by norm_num) (by norm_num)
  have hv : variance id μ = 1 := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq]
    have hmean : (∫ x, x ∂μ) = 1 := hm
    rw [hmean]
    norm_num [μ, integral_bernoulliMeasure, p, smul_eq_mul]
  norm_num [hm, h₂, ht, hv]

/-- At every fraction strictly below one, the variance form is exact for every
nonnegative constant. The ordinary form is exact precisely at zero mean or zero fraction. -/
theorem paleyZygmund_constant_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m θ : ℝ} (hm : 0 ≤ m) (hθ₁ : θ < 1) :
    let X := fun _ : Ω ↦ m
    let a := (1 - θ) ^ 2 * (∫ x, X x ∂μ) ^ 2
    let tail := μ.real {x | θ * (∫ z, X z ∂μ) < X x}
    a = tail * (variance X μ + a) ∧ (a = tail * (∫ x, X x ^ 2 ∂μ) ↔ m = 0 ∨ θ = 0) := by
  dsimp only
  by_cases h : m = 0
  · simp [h]
  have hp : 0 < m := lt_of_le_of_ne hm (Ne.symm h)
  have ht : θ * m < m := by nlinarith [mul_lt_mul_of_pos_right hθ₁ hp]
  have he : (1 - θ) ^ 2 * m ^ 2 = m ^ 2 ↔ θ = 0 := by
    constructor
    · intro heq
      have hsq : (1 - θ) ^ 2 = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 h)
        simpa only [one_mul] using heq
      nlinarith [sq_nonneg θ, mul_self_nonneg (1 - θ)]
    · rintro rfl
      simp
  have hv : variance (fun _ : Ω ↦ m) μ = 0 := by simp [variance_eq_integral aemeasurable_const]
  simpa only [integral_const, probReal_univ, one_smul, ht, Set.ofPred_true, hv,
    zero_add, one_mul, h, false_or, true_and] using he

/-- For the constant-one law the ordinary second-moment inequality fails at fraction minus one. -/
theorem paleyZygmund_constant_one_neg_fraction :
    let μ := dirac (1 : ℝ)
    (∫ x, x ^ 2 ∂μ) * μ.real {x | (-1 : ℝ) * (∫ z, z ∂μ) < x} <
      (1 - (-1) : ℝ) ^ 2 * (∫ x, x ∂μ) ^ 2 := by
  dsimp only
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]

end TauCeti.Examples
