/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Maps close to the identity

Let `h` be a map on a set `s` that approximates the identity with constant `κ`, that is,
`‖h x - h y - (x - y)‖ ≤ κ ‖x - y‖` for `x, y ∈ s` (`ApproximatesLinearOn h (.id ℝ E) s κ`).
On a finite-dimensional real space with a Haar measure, for every `m > 1` and all small `κ > 0`,
the map `h` changes integrals of nonnegative functions by a factor at most `m`
(`MeasureTheory.eventually_forall_approximatesLinearOn_id_lintegral_le`). No differentiability of
`h` is needed.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Maps close to the identity distort integrals little.** For `m > 1` and all small `κ > 0`, a
map `h` that approximates the identity with constant `κ` on a measurable set `s` changes integrals
of nonnegative functions by a factor at most `m`: the integral of `g ∘ h` over `s` is at most `m`
times that of `g`, and the integral of `g` over `h '' s` is at most `m` times that of `g ∘ h` over
`s`. -/
theorem eventually_forall_approximatesLinearOn_id_lintegral_le (μ : Measure E)
    [μ.IsAddHaarMeasure] {m : ℝ≥0} (hm : 1 < m) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ≥0), ∀ (s : Set E) (h : E → E), MeasurableSet s →
      ApproximatesLinearOn h (ContinuousLinearMap.id ℝ E) s κ → ∀ g : E → ℝ≥0∞, Measurable g →
        ∫⁻ x in s, g (h x) ∂μ ≤ m * ∫⁻ x, g x ∂μ ∧
          ∫⁻ x in h '' s, g x ∂μ ≤ m * ∫⁻ x in s, g (h x) ∂μ := by
  have hm0 : m ≠ 0 := (one_pos.trans hm).ne'
  filter_upwards [addHaar_image_le_mul_of_det_lt μ (ContinuousLinearMap.id ℝ E) (m := m)
    (by simpa [ContinuousLinearMap.det] using hm),
    mul_le_addHaar_image_of_lt_det μ (ContinuousLinearMap.id ℝ E) (m := m⁻¹)
      (by simpa [ContinuousLinearMap.det] using inv_lt_one_of_one_lt₀ hm)]
    with κ h1 h2 s h hs hA g hg
  have hh : AEMeasurable h (μ.restrict s) := hA.continuousOn.aemeasurable hs
  have hT (A : Set E) : h '' (s ∩ h ⁻¹' A) = A ∩ h '' s := by
    rw [image_inter_preimage, inter_comm]
  have hmap {A : Set E} (hAm : MeasurableSet A) : (μ.restrict s).map h A = μ (s ∩ h ⁻¹' A) := by
    rw [Measure.map_apply_of_aemeasurable hh hAm, Measure.restrict_apply₀' hs.nullMeasurableSet,
      inter_comm]
  have key (A : Set E) := And.intro (h1 (s ∩ h ⁻¹' A) h (hA.mono_set inter_subset_left))
    (h2 (s ∩ h ⁻¹' A) h (hA.mono_set inter_subset_left))
  simp only [hT] at key
  rw [← lintegral_map' hg.aemeasurable hh]
  constructor
  · rw [← smul_eq_mul, ← lintegral_smul_measure]
    refine lintegral_mono' (Measure.le_iff.2 fun A hAm ↦ ?_) le_rfl
    rw [hmap hAm, smul_apply, smul_eq_mul]
    have := (key A).2
    rw [ENNReal.coe_inv hm0, ENNReal.inv_mul_le_iff (by simpa using hm0) (by simp)] at this
    exact this.trans (by gcongr; exact inter_subset_left)
  · rw [← smul_eq_mul, ← lintegral_smul_measure]
    refine lintegral_mono' (Measure.le_iff.2 fun A hAm ↦ ?_) le_rfl
    rw [Measure.restrict_apply hAm, smul_apply, hmap hAm]
    exact (key A).1

end MeasureTheory
