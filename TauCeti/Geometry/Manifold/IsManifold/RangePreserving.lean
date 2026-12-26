/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Changing a chart by a homeomorphism that preserves the range of the model

Let `I` be a model with corners on `E`, with model space `H`, and let `e` be a homeomorphism between
open subsets of `E` that preserves `range I`. Then `e` reads as a homeomorphism between open subsets
of `H` (`OpenPartialHomeomorph.IsImage.toModel`). If `e` and its inverse are `C^n` on `range I`,
this homeomorphism lies in the `C^n` groupoid of `I`, so composing a chart `c` of the `C^n` maximal
atlas of a manifold with it gives another such chart, which reads `y` as `e (c y)`
(`OpenPartialHomeomorph.IsImage.exists_mem_maximalAtlas_extend_eq`). No regularity of `e` outside
`range I` is needed. This is how a local normal form at a boundary point or a corner, obtained in
coordinates, gives a chart of the manifold.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace OpenPartialHomeomorph.IsImage

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {e : OpenPartialHomeomorph E E}

/-- A homeomorphism `e` between open subsets of `E` that preserves the range of the model with
corners `I`, read as a homeomorphism between open subsets of the model space `H`. -/
noncomputable def toModel (he : e.IsImage (range I) (range I)) : OpenPartialHomeomorph H H where
  toFun z := I.symm (e (I z))
  invFun z := I.symm (e.symm (I z))
  source := I ⁻¹' e.source
  target := I ⁻¹' e.target
  map_source' z hz := by
    rw [mem_preimage, I.right_inv ((he hz).2 (mem_range_self z))]
    exact e.map_source hz
  map_target' z hz := by
    rw [mem_preimage, I.right_inv ((he.symm hz).2 (mem_range_self z))]
    exact e.map_target hz
  left_inv' z hz := by
    rw [I.right_inv ((he hz).2 (mem_range_self z)), e.left_inv hz, I.left_inv]
  right_inv' z hz := by
    rw [I.right_inv ((he.symm hz).2 (mem_range_self z)), e.right_inv hz, I.left_inv]
  open_source := e.open_source.preimage I.continuous
  open_target := e.open_target.preimage I.continuous
  continuousOn_toFun := I.continuous_symm.comp_continuousOn
    (e.continuousOn.comp I.continuous.continuousOn (mapsTo_preimage _ _))
  continuousOn_invFun := I.continuous_symm.comp_continuousOn
    (e.continuousOn_symm.comp I.continuous.continuousOn (mapsTo_preimage _ _))

variable (he : e.IsImage (range I) (range I))

/-- `he.toModel` is `e` read through the model with corners. -/
@[simp]
theorem toModel_apply (z : H) : he.toModel z = I.symm (e (I z)) := (rfl)

/-- The inverse of `he.toModel` is the inverse of `e` read through the model with corners. -/
@[simp]
theorem toModel_symm_apply (z : H) : he.toModel.symm z = I.symm (e.symm (I z)) := (rfl)

@[simp]
theorem toModel_source : he.toModel.source = I ⁻¹' e.source := (rfl)

@[simp]
theorem toModel_target : he.toModel.target = I ⁻¹' e.target := (rfl)

@[simp]
theorem symm_toModel : he.symm.toModel = he.toModel.symm := (rfl)

/-- On its source, `he.toModel` followed by `I` is `e` after `I`. -/
theorem apply_toModel {z : H} (hz : I z ∈ e.source) : I (he.toModel z) = e (I z) := by
  rw [toModel_apply, I.right_inv ((he hz).2 (mem_range_self z))]

/-- If `e` and its inverse are `C^n` on the range of `I`, then `he.toModel` lies in the `C^n`
groupoid of `I`. -/
theorem toModel_mem_contDiffGroupoid {n : ℕ∞ω} (h : ContDiffOn 𝕜 n e (e.source ∩ range I))
    (h' : ContDiffOn 𝕜 n e.symm (e.target ∩ range I)) : he.toModel ∈ contDiffGroupoid n I := by
  have key {e : OpenPartialHomeomorph E E} (he : e.IsImage (range I) (range I))
      (h : ContDiffOn 𝕜 n e (e.source ∩ range I)) :
      ContDiffOn 𝕜 n (I ∘ he.toModel ∘ I.symm) (I.symm ⁻¹' he.toModel.source ∩ range I) := by
    have hmem : ∀ z ∈ I.symm ⁻¹' he.toModel.source ∩ range I, z ∈ e.source := fun z hz => by
      simpa [I.right_inv hz.2] using hz.1
    refine (h.mono fun z hz => ⟨hmem z hz, hz.2⟩).congr fun z hz => ?_
    rw [comp_apply, comp_apply, he.apply_toModel (by rw [I.right_inv hz.2]; exact hmem z hz),
      I.right_inv hz.2]
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨key he h, he.symm_toModel ▸ key he.symm h'⟩

include he in
/-- **Changing a chart by a range-preserving homeomorphism.** Let `c` be a chart of the `C^n`
maximal atlas and let `e` preserve the range of `I` and be `C^n` with `C^n` inverse on it. Then some
chart of the `C^n` maximal atlas, defined where `c` takes values in the source of `e`, reads `y` as
`e (c y)`. -/
theorem exists_mem_maximalAtlas_extend_eq [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
    [IsManifold I n M] {c : OpenPartialHomeomorph M H} (hc : c ∈ IsManifold.maximalAtlas I n M)
    (h : ContDiffOn 𝕜 n e (e.source ∩ range I)) (h' : ContDiffOn 𝕜 n e.symm (e.target ∩ range I)) :
    ∃ φ ∈ IsManifold.maximalAtlas I n M, φ.source = c.source ∩ c.extend I ⁻¹' e.source ∧
      ∀ y ∈ φ.source, φ.extend I y = e (c.extend I y) := by
  have hψ := he.toModel_mem_contDiffGroupoid h h'
  have hψc : ContMDiffOn I I n he.toModel he.toModel.source :=
    contMDiffOn_of_mem_contDiffGroupoid hψ
  have hψs : ContMDiffOn I I n he.toModel.symm he.toModel.target :=
    contMDiffOn_of_mem_contDiffGroupoid ((contDiffGroupoid n I).symm hψ)
  refine ⟨c ≫ₕ he.toModel, mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, fun y hy => ?_⟩
  · rw [coe_trans, trans_source]
    exact hψc.comp ((contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left)
      inter_subset_right
  · rw [coe_trans_symm, trans_target]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp (hψs.mono inter_subset_left)
      inter_subset_right
  · rw [trans_source, toModel_source, extend_coe, preimage_comp]
  · rw [trans_source, toModel_source] at hy
    rw [extend_coe, extend_coe, coe_trans, comp_apply, comp_apply, comp_apply,
      he.apply_toModel hy.2]

end OpenPartialHomeomorph.IsImage
