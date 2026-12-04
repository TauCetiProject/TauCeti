/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange

/-!
# Chart changes and chart-local properties in the maximal atlas

For two charts `φ'` and `φ` of the `C^n` maximal atlas, the change of extended charts
`φ.extend I ∘ (φ'.extend I).symm` is studied on the part of the target of `φ'.extend I` that
corresponds to the source of `φ`. It is `C^n` there
(`ModelWithCorners.contDiffOn_extend_comp_extend_symm`), maps it into the target of `φ.extend I`
(`OpenPartialHomeomorph.mapsTo_extend_comp_extend_symm`), and for `n ≠ 0` its derivative is
surjective at interior points (`ModelWithCorners.surjective_fderiv_extend_comp_extend_symm`). These
are the hypotheses under which change-of-variables results transport a class of functions read in
the chart `φ` to the chart `φ'`.

A property `Q` of charts that holds on a chart as soon as every point of its source lies in the
source of a chart with `Q` holds on every chart of a family of charts exactly when it holds on the
charts of any subfamily whose sources cover the space
(`TauCeti.forall_mem_iff_of_iUnion_source_eq_univ`). Applied to the maximal atlas and the
preferred charts, this is how a notion defined in the preferred charts is shown to be independent
of the atlas once its chart-change and locality properties are known.
-/

public section

open Set
open scoped ContDiff

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M]

/-- The change of extended charts `φ.extend I ∘ (φ'.extend I).symm` maps the part of the target of
`φ'.extend I` that corresponds to the source of `φ` into the target of `φ.extend I`. -/
theorem OpenPartialHomeomorph.mapsTo_extend_comp_extend_symm (I : ModelWithCorners 𝕜 E H)
    (φ' φ : OpenPartialHomeomorph M H) :
    MapsTo (φ.extend I ∘ (φ'.extend I).symm)
      ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source) (φ.extend I).target :=
  fun _ hy ↦ (φ.extend I).map_source (φ.extend_source (I := I) ▸ hy.2)

namespace TauCeti

/-- **Chart-local properties.** Let `Q` be a property of the charts of a family `A` that holds on a
chart of `A` as soon as every point of its source lies in the source of a chart of `A` with `Q`.
Then `Q` holds on every chart of `A` exactly when it holds on the charts of a subfamily of `A`
whose sources cover the space. -/
theorem forall_mem_iff_of_iUnion_source_eq_univ {A : Set (OpenPartialHomeomorph M H)}
    {Q : OpenPartialHomeomorph M H → Prop}
    (hQ : ∀ e' ∈ A, (∀ x ∈ e'.source, ∃ e ∈ A, x ∈ e.source ∧ Q e) → Q e') {ι : Sort*}
    {e : ι → OpenPartialHomeomorph M H} (he : ∀ i, e i ∈ A) (hcover : ⋃ i, (e i).source = univ) :
    (∀ e' ∈ A, Q e') ↔ ∀ i, Q (e i) := by
  refine ⟨fun h i ↦ h _ (he i), fun h e' he' ↦ hQ e' he' fun x _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
  exact ⟨e i, he i, hi, h i⟩

end TauCeti

variable [ChartedSpace H M]

/-- For two charts of the `C^n` maximal atlas, the change of extended charts
`φ.extend I ∘ (φ'.extend I).symm` is `C^n` on the part of the target of `φ'.extend I` that
corresponds to the source of `φ`. -/
theorem ModelWithCorners.contDiffOn_extend_comp_extend_symm (I : ModelWithCorners 𝕜 E H)
    {n : ℕ∞ω} {φ' φ : OpenPartialHomeomorph M H} (hφ' : φ' ∈ IsManifold.maximalAtlas I n M)
    (hφ : φ ∈ IsManifold.maximalAtlas I n M) :
    ContDiffOn 𝕜 n (φ.extend I ∘ (φ'.extend I).symm)
      ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source) := by
  have h := I.contDiffOn_extendCoordChange hφ' hφ
  rwa [I.extendCoordChange_source_eq_target_inter_preimage, ModelWithCorners.extendCoordChange,
    PartialEquiv.coe_trans] at h

/-- For two charts of the `C^n` maximal atlas with `n ≠ 0`, the derivative of the change of
extended charts `φ.extend I ∘ (φ'.extend I).symm` is surjective at every interior point of the part
of the target of `φ'.extend I` that corresponds to the source of `φ`. -/
theorem ModelWithCorners.surjective_fderiv_extend_comp_extend_symm (I : ModelWithCorners 𝕜 E H)
    {n : ℕ∞ω} (hn : n ≠ 0) {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    {w : E} (hw : w ∈ interior ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source)) :
    Function.Surjective (fderiv 𝕜 (φ.extend I ∘ (φ'.extend I).symm) w) := by
  have hsrc := I.extendCoordChange_source_eq_target_inter_preimage φ' φ
  have h := (I.isInvertible_fderivWithin_extendCoordChange hn hφ' hφ
    (hsrc ▸ interior_subset hw)).surjective
  rwa [fderivWithin_of_mem_nhds (hsrc ▸ Filter.mem_of_superset (isOpen_interior.mem_nhds hw)
    interior_subset), ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans] at h
