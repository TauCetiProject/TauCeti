/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Integrability along a measurable parameter in a compact set

Continuity of the state curve gives a compact image on a closed interval. A continuous function
of the state and a measurable parameter in a compact set is therefore bounded along the pair.
-/

public section

open Function MeasureTheory Set TopologicalSpace

namespace TauCeti

/-- If `G` is continuous on `S × U` with `U` compact, then along a curve `y` continuous on `[a, b]`
with values in `S` there and a measurable `α` with values in `U`, the function
`s ↦ G (y s) (α s)` is integrable on `[a, b]`. -/
theorem integrableOn_Icc_apply_apply_of_mapsTo {E : Type*} [NormedAddCommGroup E]
    {X Y : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {α : ℝ → Y} {y : ℝ → X} {S : Set X} {U : Set Y}
    (hU : IsCompact U) {G : X → Y → E}
    (hG : ContinuousOn (uncurry G) (S ×ˢ U)) (hα : Measurable α) (hαU : ∀ s, α s ∈ U)
    {a b : ℝ} (hy : ContinuousOn y (Icc a b)) (hyS : MapsTo y (Icc a b) S) :
    IntegrableOn (fun s ↦ G (y s) (α s)) (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have hΦ : Continuous fun p : S × U ↦ G p.1 p.2 :=
    hG.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)) fun p ↦ ⟨p.1.property, p.2.property⟩
  -- Extend `y` from `[a, b]` to a continuous curve with values in `S`, constant outside `[a, b]`.
  have hy' : Continuous fun s ↦ (⟨y (projIcc a b hab s), hyS (projIcc a b hab s).property⟩ : S) :=
    (hy.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun s ↦ (projIcc a b hab s).property).subtype_mk _
  obtain ⟨C, hC⟩ := ((isCompact_Icc.image_of_continuousOn hy).prod hU).exists_bound_of_continuousOn
    (hG.mono (prod_mono (image_subset_iff.2 hyS) subset_rfl))
  refine Integrable.of_bound ((hΦ.comp_aestronglyMeasurable (hy'.aestronglyMeasurable.prodMk
    (hα.subtype_mk (h := hαU)).aestronglyMeasurable)).congr ?_) C ?_
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
      simp [projIcc_of_mem hab hs]
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
      hC (y s, α s) ⟨mem_image_of_mem y hs, hαU s⟩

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
    IntegrableOn (fun s ↦ G (y s) (α s)) (Icc a b) :=
  integrableOn_Icc_apply_apply_of_mapsTo hU hG hα hαU hy (mapsTo_univ _ _)

end TauCeti
