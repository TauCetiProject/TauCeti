/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Variance of the mean of uniform draws

The intervals may have different left endpoints and share the same width.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Function

namespace TauCeti.Probability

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

end TauCeti.Probability
