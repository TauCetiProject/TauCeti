/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Sampling the identity on the uniform interval by equal-width strata

One independent draw per stratum has variance `1 / (12 n³)` for the mean. Two strata give
`1/96`, compared with `1/24` for two independent draws from the full interval.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Function

namespace TauCeti.Examples

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- For pairwise independent draws from intervals of common positive width, the variance
of their mean depends only on the width and the number of draws. -/
theorem variance_mean_uniform_intervals {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} {w : ℝ} (hw : 0 < w)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (uniformMeasure (a i) (a i + w)) P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    variance (fun ω ↦ (n : ℝ)⁻¹ * (∑ i, X i) ω) P = w ^ 2 / (12 * n) := by
  have hv (i : Fin n) : variance (X i) P = w ^ 2 / 12 := by
    simpa using (hX i).variance_uniformMeasure (le_add_of_nonneg_right hw.le)
  have hm (i : Fin n) : MemLp (X i) 2 P :=
    memLp_two_of_variance_ne_zero (hX i).aemeasurable.aestronglyMeasurable (by rw [hv]; positivity)
  rw [variance_const_mul, IndepFun.variance_sum (fun i _ ↦ hm i) (fun _ _ _ _ hij ↦ hind hij)]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Drawing the identity once on each of the `n` equal-width strata of the unit interval
reduces the sample mean variance to `1 / (12 n³)`. -/
theorem variance_mean_uniform_strata {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (uniformMeasure (i / (n : ℝ)) ((i + 1 : ℝ) / n)) P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    variance (fun ω ↦ (n : ℝ)⁻¹ * (∑ i, X i) ω) P = 1 / (12 * (n : ℝ) ^ 3) := by
  have hw : 0 < (n : ℝ)⁻¹ := by positivity
  rw [variance_mean_uniform_intervals hn hw (a := fun i ↦ i / (n : ℝ)) _ hind]
  · field_simp
  · intro i
    simpa [add_div, one_div] using hX i

/-- Two independent half-interval draws give variance `1/96`, while two independent draws
from the full unit interval give variance `1/24`. -/
theorem variance_mean_uniform_two_strata {X Y : Fin 2 → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (uniformMeasure (i / (2 : ℝ)) ((i + 1 : ℝ) / 2)) P)
    (hY : ∀ i, HasLaw (Y i) (uniformMeasure 0 1) P)
    (hx : Pairwise ((· ⟂ᵢ[P] ·) on X)) (hy : Pairwise ((· ⟂ᵢ[P] ·) on Y)) :
    variance (fun ω ↦ (2 : ℝ)⁻¹ * (∑ i, X i) ω) P = 1 / 96 ∧
      variance (fun ω ↦ (2 : ℝ)⁻¹ * (∑ i, Y i) ω) P = 1 / 24 := by
  constructor
  · convert variance_mean_uniform_strata (n := 2) (by decide) (by simpa using hX) hx using 1
    norm_num
  · have h := variance_mean_uniform_intervals (n := 2) (by decide) (a := fun _ ↦ 0) zero_lt_one
      (by simpa using hY) hy
    norm_num at h ⊢
    exact h

end TauCeti.Examples
