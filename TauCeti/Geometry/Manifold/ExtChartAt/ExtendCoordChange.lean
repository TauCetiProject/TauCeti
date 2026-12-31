/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# The domain and regularity of a change of extended charts

Mathlib describes the source of the change of extended charts `I.extendCoordChange φ' φ` as an
image under the model, `I '' (φ'.symm ≫ₕ φ).source` (`ModelWithCorners.extendCoordChange_source`).
This file describes it on the model-vector-space side, as the part of the target of `φ'.extend I`
that the inverse extended chart maps into the source of `φ`
(`ModelWithCorners.extendCoordChange_source_eq_target_inter_preimage`). This is the form in which
the overlap domain of two extended charts appears in coordinate expressions
`f ∘ (φ'.extend I).symm`. This identification needs no smoothness or atlas assumption.

On this domain, the change of extended charts `φ.extend I ∘ (φ'.extend I).symm` maps into the
target of `φ.extend I` (`OpenPartialHomeomorph.mapsTo_extend_comp_extend_symm`). For two charts of
the `C^n` maximal atlas, it is `C^n` there (`ModelWithCorners.contDiffOn_extend_comp_extend_symm`),
and for `n ≠ 0` its derivative is invertible, hence surjective, at interior points
(`ModelWithCorners.isInvertible_fderiv_extend_comp_extend_symm`,
`ModelWithCorners.surjective_fderiv_extend_comp_extend_symm`). These are the hypotheses under
which change-of-variables results transport a class of functions read in the chart `φ` to the
chart `φ'`.

More generally, a map `v` into the part of the source of `φ` over a set `s` becomes, after
`φ.extend I`, a map into the part of the target of `φ.extend I` over `s`
(`OpenPartialHomeomorph.mapsTo_extend_comp`). This is the form in which a map read in the chart
`φ` lands in the domain of a coordinate expression `g ∘ (φ.extend I).symm` of a map `g` defined
on `s`.

Let the subsets `s'` and `s` of the targets of `φ'.extend I` and `φ.extend I` correspond to the same
subset of the manifold. Then `s'` lies in the domain of the change of charts
(`OpenPartialHomeomorph.subset_extend_symm_trans_extend_source`), which is proper from `s'` to `s`
(`OpenPartialHomeomorph.isCompact_inter_preimage_extend_comp_extend_symm`).
-/

public section

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M]

/-- The domain of the change of extended charts from `φ'` to `φ` is the part of the target of
`φ'.extend I` whose preimage lies in the source of `φ`. -/
theorem ModelWithCorners.extendCoordChange_source_eq_target_inter_preimage
    (I : ModelWithCorners 𝕜 E H) (φ' φ : OpenPartialHomeomorph M H) :
    (I.extendCoordChange φ' φ).source =
      (φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source := by
  rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
    φ.extend_source]

/-- The change of extended charts `φ.extend I ∘ (φ'.extend I).symm` maps the part of the target of
`φ'.extend I` that corresponds to the source of `φ` into the target of `φ.extend I`. -/
theorem OpenPartialHomeomorph.mapsTo_extend_comp_extend_symm (I : ModelWithCorners 𝕜 E H)
    (φ' φ : OpenPartialHomeomorph M H) :
    Set.MapsTo (φ.extend I ∘ (φ'.extend I).symm)
      ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source) (φ.extend I).target :=
  fun _ hy ↦ (φ.extend I).map_source (φ.extend_source (I := I) ▸ hy.2)

/-- If `v` maps the points of `W` into `φ.source ∩ s`, then `φ.extend I ∘ v` maps them into the
part of the target of `φ.extend I` over `s`. -/
theorem OpenPartialHomeomorph.mapsTo_extend_comp {I : ModelWithCorners 𝕜 E H} {α : Type*}
    {φ : OpenPartialHomeomorph M H} {s : Set M} {v : α → M} {W : Set α}
    (hmaps : Set.MapsTo v W (φ.source ∩ s)) :
    Set.MapsTo (φ.extend I ∘ v) W ((φ.extend I).target ∩ (φ.extend I).symm ⁻¹' s) :=
  (φ.extend I).image_source_inter_eq' s ▸
    (Set.mapsTo_image _ _).comp (φ.extend_source (I := I) ▸ hmaps)

/-- The change of extended charts `φ.extend I ∘ (φ'.extend I).symm` between two charts of the
`C^n` maximal atlas is `C^n` on the part of the target of `φ'.extend I` that corresponds to the
source of `φ`. -/
theorem ModelWithCorners.contDiffOn_extend_comp_extend_symm [ChartedSpace H M]
    (I : ModelWithCorners 𝕜 E H) {n : WithTop ℕ∞} {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M) :
    ContDiffOn 𝕜 n (φ.extend I ∘ (φ'.extend I).symm)
      ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source) := by
  have := I.contDiffOn_extendCoordChange hφ' hφ
  rwa [I.extendCoordChange_source_eq_target_inter_preimage φ' φ,
    ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans] at this

/-- For two charts of the `C^n` maximal atlas with `n ≠ 0`, the derivative of the change of
extended charts `φ.extend I ∘ (φ'.extend I).symm` is invertible at every interior point of the part
of the target of `φ'.extend I` that corresponds to the source of `φ`. -/
theorem ModelWithCorners.isInvertible_fderiv_extend_comp_extend_symm [ChartedSpace H M]
    (I : ModelWithCorners 𝕜 E H) {n : WithTop ℕ∞} (hn : n ≠ 0) {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    {w : E} (hw : w ∈ interior ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source)) :
    (fderiv 𝕜 (φ.extend I ∘ (φ'.extend I).symm) w).IsInvertible := by
  have hsrc := I.extendCoordChange_source_eq_target_inter_preimage φ' φ
  have h := I.isInvertible_fderivWithin_extendCoordChange hn hφ' hφ (hsrc ▸ interior_subset hw)
  rwa [fderivWithin_of_mem_nhds (hsrc ▸ Filter.mem_of_superset (isOpen_interior.mem_nhds hw)
    interior_subset), ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans] at h

/-- For two charts of the `C^n` maximal atlas with `n ≠ 0`, the derivative of the change of
extended charts `φ.extend I ∘ (φ'.extend I).symm` is surjective at every interior point of the part
of the target of `φ'.extend I` that corresponds to the source of `φ`. -/
theorem ModelWithCorners.surjective_fderiv_extend_comp_extend_symm [ChartedSpace H M]
    (I : ModelWithCorners 𝕜 E H) {n : WithTop ℕ∞} (hn : n ≠ 0) {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    {w : E} (hw : w ∈ interior ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source)) :
    Function.Surjective (fderiv 𝕜 (φ.extend I ∘ (φ'.extend I).symm) w) :=
  (I.isInvertible_fderiv_extend_comp_extend_symm hn hφ' hφ hw).surjective

open Set
open scoped Manifold

namespace OpenPartialHomeomorph

variable {I : ModelWithCorners 𝕜 E H} {φ' φ : OpenPartialHomeomorph M H} {s' s : Set E}

/-- If `s'` and `s` correspond to the same subset of the manifold in the charts `φ'` and `φ`, then
`s'` lies in the domain of the change of extended charts from `φ'` to `φ`. -/
theorem subset_extend_symm_trans_extend_source (hs' : s' ⊆ (φ'.extend I).target)
    (hs : s ⊆ (φ.extend I).target) (h : (φ'.extend I).symm '' s' = (φ.extend I).symm '' s) :
    s' ⊆ ((φ'.extend I).symm ≫ φ.extend I).source := fun z hz ↦ by
  obtain ⟨w, hw, hwz⟩ := h.subset (mem_image_of_mem _ hz)
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  exact ⟨hs' hz, mem_preimage.2 (hwz ▸ (φ.extend I).map_target (hs hw))⟩

/-- The change of extended charts from `φ'` to `φ` is proper between sets corresponding to the same
subset of the manifold. -/
theorem isCompact_inter_preimage_extend_comp_extend_symm (hs' : s' ⊆ (φ'.extend I).target)
    (hs : s ⊆ (φ.extend I).target) (h : (φ'.extend I).symm '' s' = (φ.extend I).symm '' s)
    {K : Set E} (hK : IsCompact K) (hKs : K ⊆ s) :
    IsCompact (s' ∩ (φ.extend I ∘ (φ'.extend I).symm) ⁻¹' K) := by
  let e := (φ.extend I).symm ≫ φ'.extend I
  have hKe : K ⊆ e.source := hKs.trans (subset_extend_symm_trans_extend_source hs hs' h.symm)
  -- It is the image of `K` under the inverse change of charts `e`.
  have heq : s' ∩ (φ.extend I ∘ (φ'.extend I).symm) ⁻¹' K = e '' K := by
    rw [e.image_eq_target_inter_inv_preimage hKe, PartialEquiv.trans_symm_eq_symm_trans_symm,
      PartialEquiv.symm_symm, PartialEquiv.coe_trans]
    refine Subset.antisymm (inter_subset_inter_left _
      (subset_extend_symm_trans_extend_source hs' hs h)) fun z hz ↦ ⟨?_, hz.2⟩
    obtain ⟨hz', hzφ⟩ := PartialEquiv.trans_target .. ▸ hz.1
    obtain ⟨w, hw, hwz⟩ := h.superset (mem_image_of_mem _ (hKs hz.2))
    rw [Function.comp_apply, (φ.extend I).left_inv hzφ] at hwz
    exact (φ'.extend I).symm.injOn (hs' hw) hz' hwz ▸ hw
  rw [heq]
  refine hK.image_of_continuousOn ((φ'.continuousOn_extend.comp_inter
    φ.continuousOn_extend_symm).mono ?_)
  rwa [PartialEquiv.trans_source, PartialEquiv.symm_source] at hKe

end OpenPartialHomeomorph
