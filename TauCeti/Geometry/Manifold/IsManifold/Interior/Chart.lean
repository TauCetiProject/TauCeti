/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# The model with corners over the interior of its range

A model with corners `I : H → E` need not have open range, so it is in general not an open partial
homeomorphism onto a subset of `E`. Restricting `I` to the preimage of the interior of its range
repairs this. Its inverse then converts a `C^n` map from a manifold onto an open subset of `E` lying
in the interior of the range of `I`, with `C^n` inverse, into a chart of the `C^n` maximal atlas. So
coordinates found on an open subset of `E` are charts around interior points of a manifold, even
when the model `I` itself has a boundary.

## Main definitions

* `ModelWithCorners.interiorChart`: the restriction of `I` to the preimage of the interior of its
  range, as an open partial homeomorphism.

## Main results

* `OpenPartialHomeomorph.isOpen_extend_target_of_mem_atlas`: atlas charts of a boundaryless
  C¹ manifold have open extended targets in the model vector space.

* `OpenPartialHomeomorph.trans_interiorChart_symm_mem_maximalAtlas`: an open partial homeomorphism
  from a manifold to `E` that is `C^n` with `C^n` inverse, followed by the inverse of
  `I.interiorChart`, is a chart of the `C^n` maximal atlas.
* `PartialDiffeomorph.trans_trans_interiorChart_symm_mem_maximalAtlas`: a partial diffeomorphism
  from a manifold to `E`, followed by a chart of the maximal atlas of `E` and by the inverse of
  `I.interiorChart`, is a chart of the `C^n` maximal atlas.
* `OpenPartialHomeomorph.trans_interiorChart_trans_trans_interiorChart_symm_mem_maximalAtlas`: a
  chart of the maximal atlas read in `E`, followed by a chart of the maximal atlas of `E` and by the
  inverse of `I.interiorChart`, is a chart of the `C^n` maximal atlas; for a boundaryless model its
  extension along `I` is the extension of the first chart followed by the second
  (`OpenPartialHomeomorph.extend_trans_interiorChart_trans_trans_interiorChart_symm_apply`).
* `OpenPartialHomeomorph.transHomeomorph_toHomeomorph_symm_mem_maximalAtlas`: for a boundaryless
  model, an open partial homeomorphism from a manifold to `E` that is `C^n` with `C^n` inverse,
  read in `H` through `I.toHomeomorph.symm`, is a chart of the `C^n` maximal atlas; extending it
  along `I` recovers the original map
  (`OpenPartialHomeomorph.extend_transHomeomorph_toHomeomorph_symm`).
* `PartialDiffeomorph.exists_maximalAtlas_extend_eq`: for a boundaryless model, every partial
  diffeomorphism from a manifold onto an open subset of `E` is the extension of a chart of the
  maximal atlas.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Chapter 1 (Smooth Manifolds), section Smooth Structures, Proposition 1.17, pp.13–14.

-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Every extended atlas chart of a boundaryless C¹ manifold has open target in its model space. -/
theorem OpenPartialHomeomorph.isOpen_extend_target_of_mem_atlas
    [IsManifold I 1 M] [BoundarylessManifold I M]
    (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M) :
    IsOpen (c.extend I).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hx : (c.extend I).symm y ∈ c.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (c.extend I).map_target hy
  have h := (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas
    (I := I) (n := 1) (by simp) hc hx).mp
    (BoundarylessManifold.isInteriorPoint (I := I))
  rw [(c.extend I).right_inv hy] at h
  exact mem_interior_iff_mem_nhds.mp h

namespace ModelWithCorners

variable (I) in
/-- The restriction of a model with corners `I` to the preimage of the interior of its range, as an
open partial homeomorphism onto that interior. -/
def interiorChart : OpenPartialHomeomorph H E where
  toFun := I
  invFun := I.symm
  source := I ⁻¹' interior (range I)
  target := interior (range I)
  map_source' _ hx := hx
  map_target' _ hy := by
    rwa [mem_preimage, I.right_inv (interior_subset hy)]
  left_inv' x _ := I.left_inv x
  right_inv' _ hy := I.right_inv (interior_subset hy)
  open_source := isOpen_interior.preimage I.continuous
  open_target := isOpen_interior
  continuousOn_toFun := I.continuous.continuousOn
  continuousOn_invFun := I.continuousOn_symm.mono interior_subset

@[simp, mfld_simps]
theorem interiorChart_coe : (I.interiorChart : H → E) = I :=
  (rfl)

@[simp, mfld_simps]
theorem interiorChart_coe_symm : (I.interiorChart.symm : E → H) = I.symm :=
  (rfl)

@[simp, mfld_simps]
theorem interiorChart_source : I.interiorChart.source = I ⁻¹' interior (range I) :=
  (rfl)

@[simp, mfld_simps]
theorem interiorChart_target : I.interiorChart.target = interior (range I) :=
  (rfl)

end ModelWithCorners

/-- An open partial homeomorphism from a `C^n` manifold to the model vector space that is `C^n` with
`C^n` inverse, followed by the inverse of `I.interiorChart`, is a chart of the `C^n` maximal atlas.
No hypothesis on the model `I` is needed. -/
theorem OpenPartialHomeomorph.trans_interiorChart_symm_mem_maximalAtlas {n : ℕ∞ω}
    [IsManifold I n M] {e : OpenPartialHomeomorph M E} (he : ContMDiffOn I 𝓘(𝕜, E) n e e.source)
    (he' : ContMDiffOn 𝓘(𝕜, E) I n e.symm e.target) :
    e.trans I.interiorChart.symm ∈ IsManifold.maximalAtlas I n M := by
  have hsrc {y : M} (hy : y ∈ (e.trans I.interiorChart.symm).source) :
      y ∈ e.source ∧ e y ∈ interior (range I) := by
    simpa [OpenPartialHomeomorph.trans_source] using hy
  have htgt {z : H} (hz : z ∈ (e.trans I.interiorChart.symm).target) : I z ∈ e.target := by
    have hz' : I z ∈ interior (range I) ∧ I z ∈ e.target := by
      simpa [OpenPartialHomeomorph.trans_target] using hz
    exact hz'.2
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · -- As a map, the chart is `I.symm ∘ e`.
    exact I.contMDiffOn_symm.comp (he.mono fun y hy ↦ (hsrc hy).1)
      fun y hy ↦ interior_subset (s := range I) (hsrc hy).2
  · -- As a map, the inverse chart is `e.symm ∘ I`.
    exact he'.comp I.contMDiff.contMDiffOn fun z hz ↦ htgt hz

/-- A partial diffeomorphism from `M` to the model vector space, followed by a chart `σ` of the
maximal atlas of the vector space and read back through the interior chart of the model, is a chart
of the maximal atlas of `M`. -/
theorem PartialDiffeomorph.trans_trans_interiorChart_symm_mem_maximalAtlas {n : ℕ∞ω}
    [IsManifold I n M] (Φ : PartialDiffeomorph I 𝓘(𝕜, E) M E n) {σ : OpenPartialHomeomorph E E}
    (hσ : σ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E) :
    (Φ.toOpenPartialHomeomorph.trans σ).trans I.interiorChart.symm ∈
      IsManifold.maximalAtlas I n M :=
  OpenPartialHomeomorph.trans_interiorChart_symm_mem_maximalAtlas
    ((contMDiffOn_of_mem_maximalAtlas hσ).comp (Φ.contMDiffOn_toFun.mono inter_subset_left)
      fun _ hy ↦ hy.2)
    (Φ.contMDiffOn_invFun.comp ((contMDiffOn_symm_of_mem_maximalAtlas hσ).mono inter_subset_left)
      fun _ hu ↦ hu.2)

/-- A chart of the `C^n` maximal atlas read in `E` through `I.interiorChart`, followed by a chart
`σ` of the maximal atlas of `E` and read back through the inverse of `I.interiorChart`, is a chart
of the `C^n` maximal atlas. -/
theorem OpenPartialHomeomorph.trans_interiorChart_trans_trans_interiorChart_symm_mem_maximalAtlas
    {n : ℕ∞ω} [IsManifold I n M] {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) {σ : OpenPartialHomeomorph E E}
    (hσ : σ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E) :
    ((e.trans I.interiorChart).trans σ).trans I.interiorChart.symm ∈
      IsManifold.maximalAtlas I n M := by
  refine OpenPartialHomeomorph.trans_interiorChart_symm_mem_maximalAtlas ?_ ?_
  · -- As a map, the chart is `σ ∘ I ∘ e`.
    exact (contMDiffOn_of_mem_maximalAtlas hσ).comp (I.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun _ hy ↦ hy.1.1)) fun _ hy ↦ hy.2
  · -- As a map, the inverse chart is `e.symm ∘ I.symm ∘ σ.symm`.
    exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (I.contMDiffOn_symm.comp ((contMDiffOn_symm_of_mem_maximalAtlas hσ).mono fun _ hv ↦ hv.1)
        fun _ hv ↦ interior_subset (s := range I) hv.2.1) fun _ hv ↦ hv.2.2

section Boundaryless

/-! ### Vector-space-valued charts for a boundaryless model

When `I` is boundaryless, `I.toHomeomorph : H ≃ₜ E` identifies the model space with the model
vector space, so a chart with values in `E` can be read in `H` directly. -/

variable [I.Boundaryless]

namespace OpenPartialHomeomorph

omit [ChartedSpace H M] in
/-- Reading a vector-space-valued chart in the model space `H` of a boundaryless model and
extending it back along `I` recovers the chart. -/
theorem extend_transHomeomorph_toHomeomorph_symm (φ : OpenPartialHomeomorph M E) :
    (φ.transHomeomorph I.toHomeomorph.symm).extend I = φ.toPartialEquiv := by
  have hI : ∀ v, I (I.symm v) = v := fun v ↦ I.right_inv (by simp [I.range_eq_univ])
  apply PartialEquiv.ext
  · intro y
    simp [hI]
  · intro v
    simp [hI]
  · simp

omit [ChartedSpace H M] in
/-- For a boundaryless model, extending the chart
`((e.trans I.interiorChart).trans σ).trans I.interiorChart.symm` along `I` gives the extension of
`e` followed by `σ`. -/
theorem extend_trans_interiorChart_trans_trans_interiorChart_symm_apply
    (e : OpenPartialHomeomorph M H) (σ : OpenPartialHomeomorph E E) (y : M) :
    (((e.trans I.interiorChart).trans σ).trans I.interiorChart.symm).extend I y =
      σ (e.extend I y) := by
  simp only [extend_coe, coe_trans, ModelWithCorners.interiorChart_coe,
    ModelWithCorners.interiorChart_coe_symm, Function.comp_apply]
  exact I.right_inv (I.range_eq_univ ▸ mem_univ _)

/-- A vector-space-valued chart of a manifold with boundaryless model, `C^n` with `C^n` inverse,
read in the model space `H`, is a chart of the `C^n` maximal atlas. -/
theorem transHomeomorph_toHomeomorph_symm_mem_maximalAtlas {n : ℕ∞ω} [IsManifold I n M]
    (φ : OpenPartialHomeomorph M E) (hφ : ContMDiffOn I 𝓘(𝕜, E) n φ φ.source)
    (hφi : ContMDiffOn 𝓘(𝕜, E) I n φ.symm φ.target) :
    φ.transHomeomorph I.toHomeomorph.symm ∈ IsManifold.maximalAtlas I n M := by
  have hIsymm : ContMDiff 𝓘(𝕜, E) I n I.symm :=
    contMDiffOn_univ.1 (I.range_eq_univ ▸ I.contMDiffOn_symm)
  apply mem_maximalAtlas_of_contMDiffOn
  · exact hIsymm.comp_contMDiffOn hφ
  · exact hφi.comp I.contMDiff.contMDiffOn fun _ hy ↦ hy

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [J.Boundaryless] [TopologicalSpace N] {f : M → N}

omit [ChartedSpace H M] in
/-- If `f` reads as `D` in vector-space-valued charts `φ` and `ψ`, it reads as `D` in the
corresponding charts with values in the model spaces `H` and `G`. -/
theorem eqOn_extend_transHomeomorph_toHomeomorph_symm {φ : OpenPartialHomeomorph M E}
    {ψ : OpenPartialHomeomorph N F} {D : E → F} (hD : ∀ y ∈ φ.source, ψ (f y) = D (φ y)) :
    EqOn ((ψ.transHomeomorph J.toHomeomorph.symm).extend J ∘ f ∘
      ((φ.transHomeomorph I.toHomeomorph.symm).extend I).symm) D
      ((φ.transHomeomorph I.toHomeomorph.symm).extend I).target := by
  intro v hv
  rw [extend_transHomeomorph_toHomeomorph_symm] at hv
  simp only [Function.comp_apply, extend_transHomeomorph_toHomeomorph_symm, coe_toPartialEquiv,
    coe_toPartialEquiv_symm]
  rw [hD _ (φ.map_target hv), φ.right_inv hv]

end OpenPartialHomeomorph

/-- On a boundaryless model, every partial diffeomorphism `e` from `M` onto an open subset of the
model vector space is the extension of a chart of the maximal atlas, namely of `e` read in the model
space `H` through the inverse of the model. This is a converse of
`OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas`. -/
theorem PartialDiffeomorph.exists_maximalAtlas_extend_eq {n : ℕ∞ω} [IsManifold I n M]
    (e : PartialDiffeomorph I 𝓘(𝕜, E) M E n) :
    ∃ φ ∈ IsManifold.maximalAtlas I n M, φ.extend I = e.toPartialEquiv :=
  ⟨e.toOpenPartialHomeomorph.transHomeomorph I.toHomeomorph.symm,
    e.toOpenPartialHomeomorph.transHomeomorph_toHomeomorph_symm_mem_maximalAtlas e.contMDiffOn
      e.symm.contMDiffOn,
    e.toOpenPartialHomeomorph.extend_transHomeomorph_toHomeomorph_symm⟩

end Boundaryless
