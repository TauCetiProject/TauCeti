/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Bounding Riemannian integrals by coordinate integrals in a chart

Over a chart neighbourhood whose coordinates stay in a compact subset of the chart target, the
density of the Riemannian volume is bounded. Integrals of nonnegative real functions against the
Riemannian volume are therefore at most a constant multiple of the integrals of their readings in
the chart. This is the form for Bochner integrals of
`TauCeti.exists_setLIntegral_inter_preimage_le_mul_setLIntegral_comp_extChartAt_symm`.

## Main results

* `TauCeti.exists_setIntegral_inter_preimage_le_mul_setIntegral_comp_extChartAt_symm`: the bound,
  in coordinates given by any linear identification of the model space.
-/

public section

open Bundle MeasureTheory Set
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Bochner integrals over a chart neighbourhood in coordinates.** Let `L` identify the model
space with `F`, and let `V` be an open subset of a compact set `K` of `F` that `L⁻¹` maps into the
chart target at `α`. The integral of a function `g ≥ 0` over the corresponding open set of `M` is at
most a constant multiple, independent of `g`, of the integral over `V` of `g` read in the chart, if
this reading is integrable on `V`. -/
theorem exists_setIntegral_inter_preimage_le_mul_setIntegral_comp_extChartAt_symm
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F]
    [(volume : Measure F).IsAddHaarMeasure] (L : E ≃L[ℝ] F) (α : M) {V K : Set F}
    (hV : IsOpen V) (hK : IsCompact K) (hVK : V ⊆ K)
    (hKt : MapsTo L.symm K (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : M → ℝ, 0 ≤ g →
      IntegrableOn (fun y ↦ g ((extChartAt I α).symm (L.symm y))) V →
      ∫ x in (extChartAt I α).source ∩ extChartAt I α ⁻¹' (L.symm '' V), g x
          ∂riemannianVolume I M ≤
        C * ∫ y in V, g ((extChartAt I α).symm (L.symm y)) := by
  obtain ⟨C, hC, hle⟩ :=
    exists_setLIntegral_inter_preimage_le_mul_setLIntegral_comp_extChartAt_symm (I := I) (M := M)
      L α hV hK hVK hKt
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun g hg hgi ↦ ?_⟩
  by_cases hgm : AEStronglyMeasurable g ((riemannianVolume I M).restrict
    ((extChartAt I α).source ∩ extChartAt I α ⁻¹' (L.symm '' V)))
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hg) hgm,
      integral_eq_lintegral_of_nonneg_ae (f := fun y ↦ g ((extChartAt I α).symm (L.symm y)))
        (.of_forall fun _ ↦ hg _) hgi.aestronglyMeasurable,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hgi.lintegral_lt_top.ne)
      (hle fun x ↦ ENNReal.ofReal (g x))
  · rw [integral_non_aestronglyMeasurable hgm]
    exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ hg _)

end TauCeti
