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
`X` to the measure on `M` that is carried by the source of `e` and gives a subset `s` of the source
the mass `μ (e '' s)`. This is how measures on a manifold are prescribed chart by chart.

## Main definitions

* `OpenPartialHomeomorph.comapMeasure`: the measure on `M` obtained from `μ` through `e`.

## Main results

* `OpenPartialHomeomorph.comapMeasure_apply_of_subset`: its values on subsets of the source.
* `OpenPartialHomeomorph.restrict_source_eq_comapMeasure_iff`: a measure on `M` agrees with it on
  the source of `e` exactly when `e` carries the restriction of that measure to the source to the
  restriction of `μ` to the target.
* `PartialHomeomorph.map_symm_map_restrict`: pushing the restriction of a measure to a measurable
  subset of the source, with measurable image, forward along a partial homeomorphism and back along
  its inverse recovers it.
-/

public section

open MeasureTheory Set Topology

section PartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {s : Set X}

/-- The image of `μ` restricted to a measurable subset `s` of the source of a partial homeomorphism
`e`, with measurable image, is concentrated on `e '' s`, where `e.symm` is continuous; so `e.symm`
is almost everywhere measurable for it. -/
theorem PartialHomeomorph.aemeasurable_symm_map_restrict (e : PartialHomeomorph X Y)
    (hs : MeasurableSet s) (hse : s ⊆ e.source) (hes : MeasurableSet (e '' s)) :
    AEMeasurable e.symm ((μ.restrict s).map e) := by
  have he : AEMeasurable e (μ.restrict s) := (e.continuousOn.mono hse).aemeasurable hs
  have hconc : ∀ᵐ y ∂(μ.restrict s).map e, y ∈ e '' s :=
    (ae_map_iff he hes).2 <| ae_restrict_of_forall_mem hs fun x hx ↦ mem_image_of_mem e hx
  have := (e.continuousOn_symm.mono (e.image_source_eq_target ▸ image_mono hse)).aemeasurable
    hes (μ := (μ.restrict s).map e)
  rwa [Measure.restrict_eq_self_of_ae_mem hconc] at this

/-- Pushing `μ` restricted to a measurable subset `s` of the source of a partial homeomorphism `e`,
with measurable image, forward by `e` and back by `e.symm` recovers `μ.restrict s`. -/
theorem PartialHomeomorph.map_symm_map_restrict (e : PartialHomeomorph X Y)
    (hs : MeasurableSet s) (hse : s ⊆ e.source) (hes : MeasurableSet (e '' s)) :
    ((μ.restrict s).map e).map e.symm = μ.restrict s := by
  have hleft : e.symm ∘ e =ᵐ[μ.restrict s] id :=
    ae_restrict_of_forall_mem hs fun x hx ↦ e.left_inv (hse hx)
  rw [AEMeasurable.map_map_of_aemeasurable (e.aemeasurable_symm_map_restrict hs hse hes)
    ((e.continuousOn.mono hse).aemeasurable hs), Measure.map_congr hleft, Measure.map_id]

end PartialHomeomorph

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

/-- The inverse of an open partial homeomorphism is almost everywhere measurable on its target. -/
theorem aemeasurable_symm_restrict_target : AEMeasurable e.symm (μ.restrict e.target) :=
  e.symm.aemeasurable_restrict_source μ

/-- The pulled-back measure of a set is the measure of the image of its part in the source. The set
need not be measurable. -/
theorem comapMeasure_apply (s : Set M) : e.comapMeasure μ s = μ (e '' (e.source ∩ s)) := by
  have ht := e.open_target.measurableSet
  have hemb : MeasurableEmbedding (e.target.domRestrict e.symm) :=
    e.symm_source ▸ e.symm.isOpenEmbedding_restrict.measurableEmbedding
  -- The pulled-back measure is the image under the measurable embedding of `e.target` into `M`.
  have hmap : e.comapMeasure μ = (μ.comap Subtype.val).map (e.target.domRestrict e.symm) := by
    rw [comapMeasure_def, domRestrict_eq, ← AEMeasurable.map_map_of_aemeasurable
      (by simpa only [map_comap_subtypeVal ht] using e.aemeasurable_symm_restrict_target μ)
      measurable_subtypeVal.aemeasurable, map_comap_subtypeVal ht]
  rw [hmap, hemb.map_apply, comap_subtypeVal_apply ht, domRestrict_eq, preimage_comp,
    Subtype.image_preimage_coe, e.image_source_inter_eq']

/-- The pulled-back measure of a subset of the source is the measure of its image. The set need not
be measurable. -/
theorem comapMeasure_apply_of_subset {s : Set M} (hse : s ⊆ e.source) :
    e.comapMeasure μ s = μ (e '' s) := by
  rw [e.comapMeasure_apply, inter_eq_right.2 hse]

/-- The pulled-back measure is carried by the source. -/
@[simp]
theorem comapMeasure_restrict_source :
    (e.comapMeasure μ).restrict e.source = e.comapMeasure μ := by
  ext s hs
  rw [Measure.restrict_apply hs, e.comapMeasure_apply, e.comapMeasure_apply, inter_comm s,
    ← inter_assoc, inter_self]

/-- The map `e` carries the pulled-back measure to the restriction of `μ` to the target. -/
@[simp]
theorem map_comapMeasure : (e.comapMeasure μ).map e = μ.restrict e.target :=
  e.symm.toPartialHomeomorph.map_symm_map_restrict e.open_target.measurableSet subset_rfl
    (e.symm.image_source_eq_target ▸ e.open_source.measurableSet)

variable {μ} in
/-- A measure `m` on `M` agrees on the source of `e` with the measure pulled back from `μ` exactly
when `e` carries `m`, restricted to the source, to `μ`, restricted to the target. -/
theorem restrict_source_eq_comapMeasure_iff {m : Measure M} :
    m.restrict e.source = e.comapMeasure μ ↔
      (m.restrict e.source).map e = μ.restrict e.target := by
  refine ⟨fun h ↦ h ▸ e.map_comapMeasure μ, fun h ↦ ?_⟩
  rw [comapMeasure_def, ← h]
  exact (e.toPartialHomeomorph.map_symm_map_restrict e.open_source.measurableSet subset_rfl
    (e.image_source_eq_target ▸ e.open_target.measurableSet)).symm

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
