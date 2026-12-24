/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Integrability along a measurable parameter in a compact set

Continuity of the state curve gives a compact image on a closed interval. A continuous function
of the state and a measurable parameter in a compact set is therefore bounded along the pair.
-/

public section

open Function MeasureTheory Set TopologicalSpace

namespace TauCeti

/-- If `G` is continuous on `X × U` with `U` compact, then along a curve `y` continuous on
`[a, b]` and a measurable `α` with values in `U`, the function `s ↦ G (y s) (α s)` is integrable
on `[a, b]`. -/
theorem integrableOn_Icc_apply_apply {E : Type*} [NormedAddCommGroup E]
    {X Y : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {α : ℝ → Y} {y : ℝ → X} {U : Set Y}
    (hU : IsCompact U) {G : X → Y → E}
    (hG : ContinuousOn (uncurry G) (univ ×ˢ U)) (hα : Measurable α) (hαU : ∀ s, α s ∈ U)
    {a b : ℝ} (hy : ContinuousOn y (Icc a b)) :
    IntegrableOn (fun s ↦ G (y s) (α s)) (Icc a b) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have hΦ : Continuous fun p : X × U ↦ G p.1 p.2 :=
    hG.comp_continuous (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      fun p ↦ ⟨mem_univ _, p.2.property⟩
  obtain ⟨C, hC⟩ := ((isCompact_Icc.image_of_continuousOn hy).prod hU).exists_bound_of_continuousOn
    (hG.mono (prod_mono (subset_univ _) subset_rfl))
  refine Integrable.of_bound (hΦ.comp_aestronglyMeasurable
    ((hy.aestronglyMeasurable measurableSet_Icc).prodMk
      (hα.subtype_mk (h := hαU)).aestronglyMeasurable)) C ?_
  exact ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
    hC (y s, α s) ⟨mem_image_of_mem y hs, hαU s⟩

/-- If `G : X → Y → E →L[𝕜] F` is continuous on `X × U` with `U` compact, then along curves `y`
and `w` continuous on `[a, b]` and a measurable `α` with values in `U`, the function
`s ↦ G (y s) (α s) (w s)` is integrable on `[a, b]`. -/
theorem integrableOn_Icc_clm_apply_apply {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {X Y : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {α : ℝ → Y} {y : ℝ → X} {w : ℝ → E}
    {U : Set Y} (hU : IsCompact U) {G : X → Y → E →L[𝕜] F}
    (hG : ContinuousOn (uncurry G) (univ ×ˢ U)) (hα : Measurable α) (hαU : ∀ s, α s ∈ U)
    {a b : ℝ} (hy : ContinuousOn y (Icc a b)) (hw : ContinuousOn w (Icc a b)) :
    IntegrableOn (fun s ↦ G (y s) (α s) (w s)) (Icc a b) := by
  have hG' : ContinuousOn (uncurry fun (p : X × E) (u : Y) ↦ G p.1 u p.2) (univ ×ˢ U) :=
    (hG.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
      fun _ hq ↦ ⟨mem_univ _, (mem_prod.1 hq).2⟩).clm_apply continuous_fst.snd.continuousOn
  exact integrableOn_Icc_apply_apply hU hG' hα hαU (hy.prodMk hw)

end TauCeti
