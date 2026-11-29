/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Domain membership, evaluation, and topology for extended coordinate changes

This file collects basic membership, evaluation, composition, continuity, image-transport, and
countable-subcover lemmas for extended charts `e.extend I` and extended coordinate changes
`I.extendCoordChange e e'`, without smoothness or measure-theoretic assumptions.

## Main results

* `ModelWithCorners.mem_extendCoordChange_source_iff` and its projections: explicit
  characterization of `(I.extendCoordChange e e').source`.
* `ModelWithCorners.extend_mem_extendCoordChange_source`: membership in
  `(I.extendCoordChange e e').source` from overlap membership in `M`.
* `ModelWithCorners.extendCoordChange_apply`, `ModelWithCorners.extend_symm_extendCoordChange`,
  and `ModelWithCorners.extendCoordChange_comp_apply`: evaluation, cancellation, and
  triple-overlap composition of `I.extendCoordChange`.
* `OpenPartialHomeomorph.continuous_domRestrict_extend`: `e.extend I` restricted to `e.source` is
  continuous.
* `OpenPartialHomeomorph.image_extend_preimage_inter`: transporting a preimage under `e₀.extend I`
  intersected with two chart sources into `e₁` equals the coordinate-change image.
* `ModelWithCorners.exists_countable_subcover_extendCoordChange_source`: extracting a countable
  subcover of a Lindelöf extended-chart target by chart-overlap domains.
-/

public section

open scoped Manifold Topology

section CoordChange

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]

namespace ModelWithCorners

/-- Membership in `(I.extendCoordChange e e').source` expressed in terms of `(e.extend I).target`
and `e'.source`. -/
theorem mem_extendCoordChange_source_iff {e e' : OpenPartialHomeomorph M H} {y : E} :
    y ∈ (I.extendCoordChange e e').source ↔
      y ∈ (e.extend I).target ∧ (e.extend I).symm y ∈ e'.source := by
  rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
    e'.extend_source]
  rfl

/-- A point in `(I.extendCoordChange e e').source` lies in `(e.extend I).target`. -/
theorem mem_extend_target_of_mem_extendCoordChange_source {e e' : OpenPartialHomeomorph M H}
    {y : E} (hy : y ∈ (I.extendCoordChange e e').source) :
    y ∈ (e.extend I).target :=
  (I.mem_extendCoordChange_source_iff.1 hy).1

/-- The source of `I.extendCoordChange e e'` is contained in `(e.extend I).target`. -/
theorem extendCoordChange_source_subset_extend_target (I : ModelWithCorners 𝕜 E H)
    (e e' : OpenPartialHomeomorph M H) :
    (I.extendCoordChange e e').source ⊆ (e.extend I).target := fun _ hy ↦
  I.mem_extend_target_of_mem_extendCoordChange_source hy

/-- A point in `(I.extendCoordChange e e').source` maps under `(e.extend I).symm` into
`e'.source`. -/
theorem extend_symm_mem_of_mem_extendCoordChange_source {e e' : OpenPartialHomeomorph M H}
    {y : E} (hy : y ∈ (I.extendCoordChange e e').source) :
    (e.extend I).symm y ∈ e'.source :=
  (I.mem_extendCoordChange_source_iff.1 hy).2

/-- A point in `(I.extendCoordChange e e').source` maps under `(e.extend I).symm` into
`e.source`. -/
theorem extend_symm_mem_source_of_mem_extendCoordChange_source {e e' : OpenPartialHomeomorph M H}
    {y : E} (hy : y ∈ (I.extendCoordChange e e').source) :
    (e.extend I).symm y ∈ e.source :=
  e.extend_source (I := I) ▸
    (e.extend I).map_target (I.mem_extend_target_of_mem_extendCoordChange_source hy)

/-- An extended coordinate change sends points of its source into `(e'.extend I).target`. -/
theorem extendCoordChange_mem_extend_target {e e' : OpenPartialHomeomorph M H} {y : E}
    (hy : y ∈ (I.extendCoordChange e e').source) :
    I.extendCoordChange e e' y ∈ (e'.extend I).target := by
  have h := (I.extendCoordChange e e').map_source hy
  rw [← I.extendCoordChange_symm, PartialEquiv.symm_target] at h
  exact I.mem_extend_target_of_mem_extendCoordChange_source h

/-- The image in `e.extend I` of a point in the overlap `e.source ∩ e'.source` belongs to the
source of `I.extendCoordChange e e'`. -/
theorem extend_mem_extendCoordChange_source {e e' : OpenPartialHomeomorph M H}
    {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    e.extend I x ∈ (I.extendCoordChange e e').source := by
  rw [← OpenPartialHomeomorph.extend_image_source_inter]
  exact Set.mem_image_of_mem _ ⟨hx, hx'⟩

/-- A change of extended charts sends the coordinate of a point in the first chart to its
coordinate in the second chart. -/
@[simp]
theorem extendCoordChange_apply {e e' : OpenPartialHomeomorph M H}
    {x : M} (hx : x ∈ e.source) :
    I.extendCoordChange e e' (I (e x)) = I (e' x) := by
  simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    Function.comp_apply, I.left_inv, e.left_inv hx]

/-- Applying `(e'.extend I).symm` after `I.extendCoordChange e e'` on its source recovers
`(e.extend I).symm`. -/
theorem extend_symm_extendCoordChange {e e' : OpenPartialHomeomorph M H}
    {y : E} (hy : y ∈ (I.extendCoordChange e e').source) :
    (e'.extend I).symm (I.extendCoordChange e e' y) = (e.extend I).symm y := by
  rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply]
  exact e'.extend_left_inv (I.extend_symm_mem_of_mem_extendCoordChange_source hy)

/-- On the source of `I.extendCoordChange e e'`, composing `I.extendCoordChange e e'` with
`I.extendCoordChange e' e''` agrees with `I.extendCoordChange e e''`. -/
theorem extendCoordChange_comp_apply {e e' e'' : OpenPartialHomeomorph M H} {y : E}
    (hy : y ∈ (I.extendCoordChange e e').source) :
    I.extendCoordChange e' e'' (I.extendCoordChange e e' y) = I.extendCoordChange e e'' y := by
  rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply,
    I.extend_symm_extendCoordChange hy]
  rfl

/-- Extract a countable subcover of a Lindelöf extended-chart target `(e.extend I).target` by
chart-overlap domains. -/
theorem exists_countable_subcover_extendCoordChange_source
    (I : ModelWithCorners 𝕜 E H) (e : OpenPartialHomeomorph M H)
    (hT : IsLindelof (e.extend I).target)
    {ι : Type*} {φ : ι → OpenPartialHomeomorph M H}
    (hcov_e : ∀ y ∈ (e.extend I).target, ∃ i, y ∈ (I.extendCoordChange e (φ i)).source) :
    ∃ t : Set ι, t.Countable ∧
      (e.extend I).target ⊆ ⋃ i ∈ t, (I.extendCoordChange e (φ i)).source := by
  have hopen (i : ι) : IsOpen (I.symm ⁻¹' (e.symm ≫ₕ φ i).source) :=
    (e.symm ≫ₕ φ i).open_source.preimage I.continuous_symm
  obtain ⟨t, ht, htcover⟩ :=
    hT.elim_countable_subcover
      (fun i ↦ I.symm ⁻¹' (e.symm ≫ₕ φ i).source) hopen fun y hy ↦ by
        obtain ⟨i, hyi⟩ := hcov_e y hy
        rw [I.extendCoordChange_source, I.image_eq] at hyi
        exact Set.mem_iUnion.2 ⟨i, hyi.1⟩
  refine ⟨t, ht, fun y hy ↦ ?_⟩
  obtain ⟨i, hit, hyi⟩ := Set.mem_iUnion₂.1 (htcover hy)
  refine Set.mem_iUnion₂.2 ⟨i, hit, ?_⟩
  rw [I.extendCoordChange_source, I.image_eq]
  exact ⟨hyi, e.extend_target_subset_range hy⟩

end ModelWithCorners

namespace OpenPartialHomeomorph

/-- Restricting an extended chart `e.extend I` to `e.source` gives a continuous map. -/
theorem continuous_domRestrict_extend (e : OpenPartialHomeomorph M H)
    (I : ModelWithCorners 𝕜 E H) :
    Continuous (e.source.domRestrict (e.extend I)) := by
  rw [← continuousOn_iff_continuous_domRestrict, ← e.extend_source (I := I)]
  exact e.continuousOn_extend

/-- Transporting the intersection of a preimage under `e₀.extend I` and two chart sources into `e₁`
agrees with the image under `I.extendCoordChange e₀ e₁` restricted to its source. -/
theorem image_extend_preimage_inter (e₀ e₁ : OpenPartialHomeomorph M H)
    (I : ModelWithCorners 𝕜 E H) (A : Set E) :
    e₁.extend I '' ((e₀.extend I ⁻¹' A ∩ e₀.source) ∩ e₁.source) =
      I.extendCoordChange e₀ e₁ '' (A ∩ (I.extendCoordChange e₀ e₁).source) := by
  rw [← e₀.extend_image_source_inter (I := I) e₁, ← Set.image_preimage_inter, Set.image_image,
    Set.inter_assoc]
  exact Set.image_congr fun x hx ↦ (I.extendCoordChange_apply hx.2.1).symm

end OpenPartialHomeomorph

end CoordChange
