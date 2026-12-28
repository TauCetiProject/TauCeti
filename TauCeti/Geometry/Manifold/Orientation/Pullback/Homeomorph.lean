/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Orientability of an atlas pulled back along a homeomorphism

`Homeomorph.pullback_orientable` transports orientability to the atlas obtained by
`Homeomorph.pullbackChartedSpace`. The homeomorphism and its inverse cancel in each extended
chart transition, and the chart signs pull back by composing with the homeomorphism on the
chart sources.
-/

public section

namespace Homeomorph

universe uE uH uM uN

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] {N : Type uN} [TopologicalSpace N]

/-- The atlas pulled back from an orientable atlas along a homeomorphism is orientable. -/
theorem pullback_orientable (e : N ≃ₜ M) (h : TauCeti.Orientable I M) :
    letI := e.pullbackChartedSpace (H := H)
    TauCeti.Orientable I N := by
  let := e.pullbackChartedSpace (H := H)
  obtain ⟨o⟩ := h.nonempty_orientation
  obtain ⟨l, _⟩ := o.exists_lift
  let chartSource (a : N) : (chartAt H a).source ≃ₜ (chartAt H (e a)).source :=
    e.sets (by rw [e.pullbackChartedSpace_chartAt, transOpenPartialHomeomorph_source])
  refine ⟨⟨TauCeti.Manifold.Orientation.mk {
    modelOrientation := l.modelOrientation
    card_eq := l.card_eq
    sign a := l.sign (e a) ∘ chartSource a
    locallyConstant_sign a :=
      (l.locallyConstant_sign (e a)).comp_continuous (chartSource a).continuous
    compatible := ?_ }⟩⟩
  intro a b x ha hb
  have transition : (extChartAt I b : N → E) ∘ (extChartAt I a).symm =
      (extChartAt I (e b) : M → E) ∘ (extChartAt I (e a)).symm := by
    funext z
    simp only [e.pullbackChartedSpace_extChartAt, Equiv.coe_transPartialEquiv,
      Equiv.coe_transPartialEquiv_symm, Function.comp_apply, Equiv.apply_symm_apply]
  rw [transition]
  simpa only [Function.comp_apply, e.pullbackChartedSpace_extChartAt,
    Equiv.coe_transPartialEquiv, coe_toEquiv] using!
    l.compatible (e a) (e b) (e x)
      (chartSource a ⟨x, ha⟩).property (chartSource b ⟨x, hb⟩).property

end Homeomorph
