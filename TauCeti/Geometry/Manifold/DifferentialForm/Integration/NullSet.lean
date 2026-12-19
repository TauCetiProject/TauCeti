/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm

/-!
# Null sets do not contribute to top-form integrals

The integral `∫_M φ` of a top form (`TauCeti.integralTopForm`) is computed in charts, so a set
whose images in all charts are null (`TauCeti.IsNullSet`) does not contribute to it: a top form
whose nonzero values lie in a null set has integral zero
(`TauCeti.integralTopForm_eq_zero_of_isNullSet`), and two integrable top forms that differ only on a
null set have the same integral (`TauCeti.integralTopForm_congr_of_isNullSet`).

Together with the restriction `φ.indicator s` of a top form to a chart-measurable set
(`TauCeti.IntegrableTopForm.indicator`; for smooth forms on a compact manifold,
`TauCeti.SmoothForm.integrableTopForm_indicator`), these compute an integral over `M` from a
decomposition of `M` into chart-measurable pieces up to a null set, such as the decomposition of a
closed manifold into the unstable manifolds of a gradient-like flow, where the unstable manifolds
of the critical points of nonmaximal index are null.

## Main results

* `TauCeti.integralTopForm_eq_zero_of_isNullSet`: a top form vanishing off a null set has integral
  zero.
* `TauCeti.integralTopForm_congr_of_isNullSet`: integrable top forms agreeing off a null set have
  the same integral.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (integration of top forms) and Chapter 6 (sets of measure zero in manifolds).
-/
public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] {k : ℕ} [MeasurableSpace E] [BorelSpace E]

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- **A top form vanishing off a null set has integral zero.** If the points where a rough top
form `φ` does not vanish form a null set, then `∫_M φ = 0` for every orientation. -/
theorem integralTopForm_eq_zero_of_isNullSet (o : Manifold.Orientation I M (Fin k))
    {φ : RoughForm I M ℝ k} (hs : IsNullSet I {x | φ x ≠ 0}) : integralTopForm o φ = 0 := by
  by_cases hi : IntegrableTopForm φ
  swap
  · exact integralTopForm_eq_zero_of_not_integrable o φ hi
  obtain ⟨l, rfl⟩ := o.exists_lift
  rcases isEmpty_or_nonempty M with hM | ⟨⟨α⟩⟩
  · rw [show φ = 0 from funext fun x ↦ isEmptyElim x, integralTopForm_zero]
  -- The integral is the integral in one chart, whose coefficient vanishes almost everywhere.
  rw [integralTopForm_eq_chartIntegral_of_ae_support l φ hi α (hs.mono sdiff_subset)]
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)
  rw [l.chartIntegral_eq_integral φ b α]
  refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hs.chartwise α b.addHaar)] with y hy
  rw [RoughForm.signedInChartAt_apply]
  split_ifs with ht
  · have hz : φ ((extChartAt I α).symm y) = 0 := by
      by_contra hn
      exact hy ⟨_, ⟨hn, (extChartAt I α).map_target ht⟩, (extChartAt I α).right_inv ht⟩
    rw [RoughForm.inChartAt_apply, hz]
    -- The zero alternating map vanishes on every tuple, and `0 y` is the zero function at `y`.
    exact mul_eq_zero_of_right _ rfl
  · rfl

/-- **Integrable top forms agreeing off a null set have the same integral.** -/
theorem integralTopForm_congr_of_isNullSet (o : Manifold.Orientation I M (Fin k))
    {φ ψ : RoughForm I M ℝ k} (hφ : IntegrableTopForm φ) (hψ : IntegrableTopForm ψ)
    (hs : IsNullSet I {x | φ x ≠ ψ x}) : integralTopForm o φ = integralTopForm o ψ := by
  rw [← sub_eq_zero, ← integralTopForm_sub_of_integrable o hφ hψ]
  exact integralTopForm_eq_zero_of_isNullSet o
    (hs.mono fun x hx h ↦ hx (by simp [h]))

end TauCeti
