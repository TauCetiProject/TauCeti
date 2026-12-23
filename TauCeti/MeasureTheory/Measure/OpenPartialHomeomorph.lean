/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Pulling a measure back along an open partial homeomorphism

An open partial homeomorphism `e` from `M` to `X`, for instance a chart, transports a measure `μ` on
`X` to the measure on `M` that is carried by the source of `e` and gives a measurable subset `s` of
the source the mass `μ (e '' s)`. This is how measures on a manifold are prescribed chart by chart.

## Main definitions

* `OpenPartialHomeomorph.comapMeasure`: the measure on `M` obtained from `μ` through `e`.

## Main results

* `OpenPartialHomeomorph.comapMeasure_apply_of_subset`: its values on subsets of the source.
* `OpenPartialHomeomorph.restrict_source_eq_comapMeasure_iff`: a measure on `M` agrees with it on
  the source of `e` exactly when `e` carries the restriction of that measure to the source to the
  restriction of `μ` to the target.
-/

public section

open MeasureTheory Set Topology

namespace OpenPartialHomeomorph

variable {M X : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The measure on `M` obtained from a measure `μ` on `X` through an open partial homeomorphism `e`
from `M` to `X`: the image under `e.symm` of the restriction of `μ` to the target of `e`. -/
noncomputable def comapMeasure (e : OpenPartialHomeomorph M X) (μ : Measure X) : Measure M :=
  (μ.restrict e.target).map e.symm

variable (e : OpenPartialHomeomorph M X) (μ : Measure X)

omit [BorelSpace M] [BorelSpace X] in
theorem comapMeasure_def : e.comapMeasure μ = (μ.restrict e.target).map e.symm := (rfl)

/-- An open partial homeomorphism is almost everywhere measurable on its source. -/
theorem aemeasurable_restrict_source (m : Measure M) : AEMeasurable e (m.restrict e.source) :=
  e.continuousOn.aemeasurable e.open_source.measurableSet

/-- An open partial homeomorphism maps measurable subsets of its source to measurable sets. -/
theorem measurableSet_image_of_subset_source {s : Set M} (hs : MeasurableSet s)
    (hse : s ⊆ e.source) : MeasurableSet (e '' s) := by
  have hmeas : Measurable (e.target.domRestrict e.symm) :=
    (continuousOn_iff_continuous_domRestrict.1 e.symm.continuousOn).measurable
  have himage : e '' s = Subtype.val '' (e.target.domRestrict e.symm ⁻¹' s) := by
    rw [e.image_eq_target_inter_inv_preimage hse, domRestrict_eq, preimage_comp,
      Subtype.image_preimage_coe]
  rw [himage]
  exact e.open_target.measurableSet.subtype_image (hmeas hs)

/-- The inverse of an open partial homeomorphism is almost everywhere measurable on its target. -/
theorem aemeasurable_symm_restrict_target : AEMeasurable e.symm (μ.restrict e.target) :=
  e.symm.aemeasurable_restrict_source μ

/-- The pulled-back measure of a measurable set is the measure of the image of its part in the
source. -/
theorem comapMeasure_apply {s : Set M} (hs : MeasurableSet s) :
    e.comapMeasure μ s = μ (e '' (e.source ∩ s)) := by
  rw [comapMeasure_def, Measure.map_apply_of_aemeasurable
    (e.aemeasurable_symm_restrict_target μ) hs, Measure.restrict_apply'
    e.open_target.measurableSet, e.image_source_inter_eq', inter_comm]

/-- The pulled-back measure of a measurable subset of the source is the measure of its image. -/
theorem comapMeasure_apply_of_subset {s : Set M} (hs : MeasurableSet s) (hse : s ⊆ e.source) :
    e.comapMeasure μ s = μ (e '' s) := by
  rw [e.comapMeasure_apply μ hs, inter_eq_right.2 hse]

/-- The pulled-back measure is carried by the source. -/
@[simp]
theorem comapMeasure_restrict_source :
    (e.comapMeasure μ).restrict e.source = e.comapMeasure μ := by
  ext s hs
  rw [Measure.restrict_apply hs, e.comapMeasure_apply μ (hs.inter e.open_source.measurableSet),
    e.comapMeasure_apply μ hs, inter_comm s, ← inter_assoc, inter_self]

/-- The map `e` carries the pulled-back measure to the restriction of `μ` to the target. -/
@[simp]
theorem map_comapMeasure : (e.comapMeasure μ).map e = μ.restrict e.target := by
  have he : AEMeasurable e (e.comapMeasure μ) :=
    e.comapMeasure_restrict_source μ ▸ e.aemeasurable_restrict_source _
  rw [comapMeasure_def] at he ⊢
  rw [AEMeasurable.map_map_of_aemeasurable he (e.aemeasurable_symm_restrict_target μ)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with x hx using e.right_inv hx

variable {μ} in
/-- A measure `m` on `M` agrees on the source of `e` with the measure pulled back from `μ` exactly
when `e` carries `m`, restricted to the source, to `μ`, restricted to the target. -/
theorem restrict_source_eq_comapMeasure_iff {m : Measure M} :
    m.restrict e.source = e.comapMeasure μ ↔
      (m.restrict e.source).map e = μ.restrict e.target := by
  refine ⟨fun h ↦ h ▸ e.map_comapMeasure μ, fun h ↦ ?_⟩
  have hs : AEMeasurable e.symm ((m.restrict e.source).map e) :=
    h ▸ e.aemeasurable_symm_restrict_target μ
  rw [comapMeasure_def, ← h, AEMeasurable.map_map_of_aemeasurable hs
    (e.aemeasurable_restrict_source m)]
  refine (Measure.map_id.symm.trans (Measure.map_congr ?_))
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx using (e.left_inv hx).symm

/-- The measure pulled back through the extension of a chart `e` of `U` along an open embedding
`f : U → M` is the image under `f` of the measure pulled back through `e`. -/
theorem comapMeasure_liftOpenEmbedding {U : Type*} [TopologicalSpace U] [MeasurableSpace U]
    [BorelSpace U] [Nonempty X] {f : U → M} (hf : IsOpenEmbedding f)
    (e : OpenPartialHomeomorph U X) (μ : Measure X) :
    (e.liftOpenEmbedding hf).comapMeasure μ = (e.comapMeasure μ).map f := by
  rw [comapMeasure_def, comapMeasure_def, liftOpenEmbedding_symm, liftOpenEmbedding_target,
    AEMeasurable.map_map_of_aemeasurable hf.continuous.measurable.aemeasurable
      (e.aemeasurable_symm_restrict_target μ)]

end OpenPartialHomeomorph
