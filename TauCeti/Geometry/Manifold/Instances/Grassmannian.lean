/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.GroupTheory.Perm.Fin
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.Topology.Grassmannian.Graph
public import TauCeti.Topology.Grassmannian.Map

/-!
# Finite Grassmannians as analytic manifolds

Let `𝕜` be a nontrivially normed field. The finite Grassmannian
`TauCeti.finiteGrassmannian 𝕜 r N` of `r`-dimensional subspaces of `𝕜ᴺ`, with its frame-quotient
topology, is a `C^n` manifold over `𝕜` for every `n`, analytic for `n = ω`, modelled on the
`r × (N - r)` arrays of entries; over `ℂ` this is the complex manifold structure of the complex
Grassmannian.

The charts are the graph charts. An ordering `e : Fin (r + q) ≃ Fin N` of the coordinates of `𝕜ᴺ`
singles out the `r` pivot coordinates `e (Fin.castAdd q i)`. A plane `W` lies in the chart of `e`
when its frames have an invertible `r × r` block in the pivot columns, and then its chart
coordinate is the `r × q` matrix `A` such that `W` is spanned by the rows of `(1 | A)`, read in
the ordering `e` (`TauCeti.finiteGrassmannian.orderedGraphChart`). This is the coordinate graph
chart `TauCeti.finiteGrassmannian.graphChart` of the first coordinate plane after reindexing the
coordinates along `e` (`TauCeti.finiteGrassmannian.reindex`).

* **The atlas.** Every plane has a frame with linearly independent rows, so some `r` of its
  columns are linearly independent: every plane lies in the graph chart of some ordering
  (`TauCeti.finiteGrassmannian.exists_mem_orderedGraphChart_source`). The charts of the orderings
  `Fin (r + (N - r)) ≃ Fin N` form the atlas of
  `TauCeti.finiteGrassmannian.instChartedSpace`, modelled on `Fin r → Fin (N - r) → 𝕜`. When
  `N < r` there are no such orderings, and no planes.
* **The transition maps.** Between the charts of two orderings the transition map sends `A` to
  `B(A)⁻¹ C(A)`, where `B(A)` and `C(A)` are the blocks of the frame `(1 | A)` in the pivot and the
  remaining columns of the second ordering
  (`TauCeti.finiteGrassmannian.orderedGraphChart_symm_trans_apply`). Their entries are entries of
  `A` or constants, and the inverse is the adjugate divided by the determinant, so the transition
  maps are `C^n` for every `n`, including the analytic order `ω`
  (`TauCeti.finiteGrassmannian.contDiffOn_orderedGraphChart_symm_trans`). Hence the finite
  Grassmannian is a `C^n` manifold (`TauCeti.finiteGrassmannian.instIsManifold`), and over a
  normed `ℝ`-algebra such as `ℂ` also a real one
  (`TauCeti.finiteGrassmannian.instIsManifoldReal`).
* **Maps into the Grassmannian.** A map given near a point by the spans of `C^n` frames is `C^n`
  there (`TauCeti.finiteGrassmannian.contMDiffAt_of_eventually_eq_frameSpan`): in the chart of an
  ordering whose pivot block is invertible at that point it is `F ↦ B(F)⁻¹ C(F)`.

For `r = 1` these are affine charts of projective space: a line spanned by a vector with a
nonzero pivot coordinate is normalized so that this coordinate is `1`, as for the standard affine
charts of `TauCeti.Geometry.Manifold.Instances.Projectivization`.

## Main declarations

* `TauCeti.finiteGrassmannian.orderedGraphChart`: the graph chart of an ordering of the
  coordinates.
* `TauCeti.finiteGrassmannian.instChartedSpace`: the atlas of graph charts.
* `TauCeti.finiteGrassmannian.instIsManifold`: the finite Grassmannian is a `C^n` manifold for
  every `n`.
* `TauCeti.finiteGrassmannian.contMDiffAt_of_eventually_eq_frameSpan`: maps given by spans of
  `C^n` frames are `C^n`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Chapter 1, §5 (the
  Grassmannian and its affine coordinate charts).
* J. Milnor and J. Stasheff, *Characteristic Classes*, §5 (graph charts of Grassmannians).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti
namespace finiteGrassmannian

section Topological

variable {𝕜 : Type*} [Field 𝕜] {r q N : ℕ}

/-- The blocks of a frame with reindexed coordinates are blocks of the frame in the reindexed
columns. -/
private theorem submatrix_map_funCongrLeft {s M : ℕ} (e : Fin M ≃ Fin N)
    (f : finiteFullRankFrame 𝕜 r N) (g : Fin s → Fin M) :
    Matrix.submatrix (finiteFullRankFrame.map (LinearEquiv.funCongrLeft 𝕜 𝕜 e).toLinearMap
      (LinearEquiv.injective _) f).val id g = Matrix.submatrix f.val id (e ∘ g) := by
  funext i j
  simp only [Matrix.submatrix, Matrix.of_apply, finiteFullRankFrame.coe_map, Function.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, id]

variable [TopologicalSpace 𝕜]

/-- The plane spanned by the rows of `(1 | A)`, read in the ordering `e : Fin (r + q) ≃ Fin N` of
the coordinates of `𝕜ᴺ`: the graph of `A` with its coordinates reindexed along `e.symm`. -/
noncomputable def orderedGraph (e : Fin (r + q) ≃ Fin N) (A : Matrix (Fin r) (Fin q) 𝕜) :
    finiteGrassmannian 𝕜 r N :=
  reindex e.symm (graph A)

/-- The span of a frame is the plane of `A` in the ordering `e` exactly when the block of the
frame in the pivot columns `e (Fin.castAdd q i)` is invertible and normalizing it to the identity
leaves `A` in the remaining columns `e (Fin.natAdd r j)`. -/
theorem frameSpan_eq_orderedGraph_iff (e : Fin (r + q) ≃ Fin N) (f : finiteFullRankFrame 𝕜 r N)
    (A : Matrix (Fin r) (Fin q) 𝕜) :
    frameSpan f = orderedGraph e A ↔
      IsUnit (Matrix.submatrix f.val id (e ∘ Fin.castAdd q)) ∧
        (Matrix.submatrix f.val id (e ∘ Fin.castAdd q))⁻¹ *
          Matrix.submatrix f.val id (e ∘ Fin.natAdd r) = A := by
  rw [orderedGraph, ← reindex_symm, Homeomorph.eq_symm_apply, reindex_frameSpan,
    frameSpan_eq_graph_iff, submatrix_map_funCongrLeft, submatrix_map_funCongrLeft]

/-- The plane of `A` in the ordering `e` is spanned by the frame `(1 | A)` with its coordinates
reindexed along `e.symm`. -/
theorem orderedGraph_eq_frameSpan (e : Fin (r + q) ≃ Fin N) (A : Matrix (Fin r) (Fin q) 𝕜) :
    orderedGraph e A = frameSpan (finiteFullRankFrame.map
      (LinearEquiv.funCongrLeft 𝕜 𝕜 e.symm).toLinearMap (LinearEquiv.injective _)
        (graphFrame A)) := by
  rw [orderedGraph, ← frameSpan_graphFrame, reindex_frameSpan]

variable [IsTopologicalDivisionRing 𝕜] [T1Space 𝕜]

/-- The planes of the matrices in a fixed ordering of the coordinates form an open coordinate
neighbourhood in the finite Grassmannian, and their matrix coordinates give its topology. -/
theorem isOpenEmbedding_orderedGraph (e : Fin (r + q) ≃ Fin N) :
    IsOpenEmbedding (orderedGraph (𝕜 := 𝕜) e) :=
  (reindex e.symm).isOpenEmbedding.comp isOpenEmbedding_graph

/-- The planes of the matrices with given entries in a fixed ordering of the coordinates form an
open coordinate neighbourhood; matrices are their arrays of entries, with the same topology. -/
private theorem isOpenEmbedding_orderedGraph_comp_of (e : Fin (r + q) ≃ Fin N) :
    IsOpenEmbedding (orderedGraph (𝕜 := 𝕜) e ∘ Matrix.of) :=
  isOpenEmbedding_orderedGraph e

/-- The graph chart of an ordering `e : Fin (r + q) ≃ Fin N` of the coordinates of `𝕜ᴺ`: a plane
spanned by the rows of `(1 | A)`, read in the ordering `e`, has as its coordinates the entries of
`A`. It is the coordinate graph chart of the first coordinate plane after reindexing the
coordinates along `e`. -/
noncomputable def orderedGraphChart (e : Fin (r + q) ≃ Fin N) :
    OpenPartialHomeomorph (finiteGrassmannian 𝕜 r N) (Fin r → Fin q → 𝕜) :=
  ((isOpenEmbedding_orderedGraph_comp_of e).toOpenPartialHomeomorph _).symm

@[simp]
theorem orderedGraphChart_source (e : Fin (r + q) ≃ Fin N) :
    (orderedGraphChart (𝕜 := 𝕜) e).source = range (orderedGraph e) := by
  simp [orderedGraphChart, range_comp]

@[simp]
theorem orderedGraphChart_target (e : Fin (r + q) ≃ Fin N) :
    (orderedGraphChart (𝕜 := 𝕜) e).target = univ := by
  simp [orderedGraphChart]

@[simp]
theorem orderedGraphChart_symm_apply (e : Fin (r + q) ≃ Fin N) (A : Fin r → Fin q → 𝕜) :
    (orderedGraphChart e).symm A = orderedGraph e (Matrix.of A) := by
  simp [orderedGraphChart]

@[simp]
theorem orderedGraphChart_orderedGraph (e : Fin (r + q) ≃ Fin N) (A : Matrix (Fin r) (Fin q) 𝕜) :
    orderedGraphChart e (orderedGraph e A) = A.row :=
  (isOpenEmbedding_orderedGraph_comp_of e).toOpenPartialHomeomorph_left_inv (x := A.row)

/-- The span of a frame lies in the graph chart of `e` exactly when the block of the frame in the
pivot columns `e (Fin.castAdd q i)` is invertible. -/
theorem frameSpan_mem_orderedGraphChart_source_iff (e : Fin (r + q) ≃ Fin N)
    (f : finiteFullRankFrame 𝕜 r N) :
    frameSpan f ∈ (orderedGraphChart e).source ↔
      IsUnit (Matrix.submatrix f.val id (e ∘ Fin.castAdd q)) := by
  rw [orderedGraphChart_source]
  exact ⟨fun ⟨A, hA⟩ ↦ ((frameSpan_eq_orderedGraph_iff e f A).1 hA.symm).1,
    fun hf ↦ ⟨_, ((frameSpan_eq_orderedGraph_iff e f _).2 ⟨hf, rfl⟩).symm⟩⟩

/-- In the graph chart of `e`, the span of a frame has as its coordinates the entries of the block
of the frame in the remaining columns `e (Fin.natAdd r j)`, multiplied on the left by the inverse
of its block in the pivot columns. -/
theorem orderedGraphChart_frameSpan (e : Fin (r + q) ≃ Fin N) (f : finiteFullRankFrame 𝕜 r N)
    (hf : IsUnit (Matrix.submatrix f.val id (e ∘ Fin.castAdd q))) :
    orderedGraphChart e (frameSpan f) =
      ((Matrix.submatrix f.val id (e ∘ Fin.castAdd q))⁻¹ *
        Matrix.submatrix f.val id (e ∘ Fin.natAdd r)).row := by
  rw [(frameSpan_eq_orderedGraph_iff e f _).2 ⟨hf, rfl⟩, orderedGraphChart_orderedGraph]

end Topological

section Atlas

variable {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalDivisionRing 𝕜] [T1Space 𝕜]
  {r N : ℕ}

/-- **The graph charts cover the Grassmannian.** Every plane lies in the graph chart of some
ordering `Fin (r + (N - r)) ≃ Fin N` of the coordinates. -/
theorem exists_mem_orderedGraphChart_source (W : finiteGrassmannian 𝕜 r N) :
    ∃ e : Fin (r + (N - r)) ≃ Fin N, W ∈ (orderedGraphChart e).source := by
  obtain ⟨f, rfl⟩ := frameSpan_surjective W
  -- Some `r` columns `g i` of a frame of `W` form an invertible block.
  obtain ⟨g, hg⟩ :=
    (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero (A := f.val)).1 f.property
  obtain ⟨e, he⟩ := Fin.exists_equiv_comp_castAdd_eq g
  refine ⟨e, (frameSpan_mem_orderedGraphChart_source_iff e f).2 ?_⟩
  rw [he]
  exact (Matrix.isUnit_iff_isUnit_det _).2 hg.isUnit

end Atlas

section Transition

variable {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalDivisionRing 𝕜] [T1Space 𝕜]
  {r q N : ℕ}

/-- The transition map from the graph chart of `e` to that of `e'` has as its source the arrays
`A` for which the frame `(1 | A)`, read in the ordering `e`, has an invertible block in the pivot
columns of `e'`. -/
theorem orderedGraphChart_symm_trans_source (e e' : Fin (r + q) ≃ Fin N) :
    ((orderedGraphChart (𝕜 := 𝕜) e).symm.trans (orderedGraphChart e')).source =
      {A | IsUnit (Matrix.submatrix (graphFrame (Matrix.of A)).val id
        (e.symm ∘ e' ∘ Fin.castAdd q))} := by
  ext A
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    orderedGraphChart_target, univ_inter, mem_preimage, orderedGraphChart_symm_apply,
    mem_ofPred_eq]
  rw [orderedGraph_eq_frameSpan, frameSpan_mem_orderedGraphChart_source_iff,
    submatrix_map_funCongrLeft]

/-- The transition map from the graph chart of `e` to that of `e'` sends `A` to the entries of
`B⁻¹ C`, where `B` and `C` are the blocks of the frame `(1 | A)`, read in the ordering `e`, in the
pivot and the remaining columns of `e'`. -/
theorem orderedGraphChart_symm_trans_apply (e e' : Fin (r + q) ≃ Fin N) (A : Fin r → Fin q → 𝕜)
    (hA : IsUnit (Matrix.submatrix (graphFrame (Matrix.of A)).val id
      (e.symm ∘ e' ∘ Fin.castAdd q))) :
    ((orderedGraphChart e).symm.trans (orderedGraphChart e')) A =
      ((Matrix.submatrix (graphFrame (Matrix.of A)).val id (e.symm ∘ e' ∘ Fin.castAdd q))⁻¹ *
        Matrix.submatrix (graphFrame (Matrix.of A)).val id (e.symm ∘ e' ∘ Fin.natAdd r)).row := by
  have hA' : IsUnit (Matrix.submatrix (finiteFullRankFrame.map
      (LinearEquiv.funCongrLeft 𝕜 𝕜 e.symm).toLinearMap (LinearEquiv.injective _)
        (graphFrame (Matrix.of A))).val id (e' ∘ Fin.castAdd q)) := by
    rwa [submatrix_map_funCongrLeft]
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, orderedGraphChart_symm_apply,
    orderedGraph_eq_frameSpan, orderedGraphChart_frameSpan _ _ hA', submatrix_map_funCongrLeft,
    submatrix_map_funCongrLeft]

end Transition

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r q N : ℕ}

/-- Each entry of the frame `(1 | A)` is a constant or an entry of `A`, so it is a `C^n` function
of `A`. -/
theorem contDiff_graphFrame_apply {n : ℕ∞ω} (i : Fin r) (j : Fin (r + q)) :
    ContDiff 𝕜 n fun A : Fin r → Fin q → 𝕜 ↦ (graphFrame (Matrix.of A)).val i j := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · simp only [graphFrame_castAdd]
    exact contDiff_const
  · simp only [graphFrame_natAdd, Matrix.of_apply]
    fun_prop

/-- The transition maps between the graph charts of the finite Grassmannian are `C^n` for every
`n`, including the analytic order `ω`. -/
theorem contDiffOn_orderedGraphChart_symm_trans (e e' : Fin (r + q) ≃ Fin N) (n : ℕ∞ω) :
    ContDiffOn 𝕜 n ((orderedGraphChart e).symm.trans (orderedGraphChart e'))
      ((orderedGraphChart (𝕜 := 𝕜) e).symm.trans (orderedGraphChart e')).source := by
  rw [orderedGraphChart_symm_trans_source]
  set B : (Fin r → Fin q → 𝕜) → Matrix (Fin r) (Fin r) 𝕜 :=
    fun A ↦ Matrix.submatrix (graphFrame (Matrix.of A)).val id (e.symm ∘ e' ∘ Fin.castAdd q)
  set C : (Fin r → Fin q → 𝕜) → Matrix (Fin r) (Fin q) 𝕜 :=
    fun A ↦ Matrix.submatrix (graphFrame (Matrix.of A)).val id (e.symm ∘ e' ∘ Fin.natAdd r)
  have hB : ∀ i k, ContDiffOn 𝕜 n (fun A ↦ B A i k) {A | IsUnit (B A)} := fun i k ↦
    (contDiff_graphFrame_apply i _).contDiffOn
  have hC : ∀ k j, ContDiffOn 𝕜 n (fun A ↦ C A k j) {A | IsUnit (B A)} := fun k j ↦
    (contDiff_graphFrame_apply k _).contDiffOn
  have hinv := ContDiffOn.matrix_inv_apply hB fun A hA ↦
    ((Matrix.isUnit_iff_isUnit_det _).1 hA).ne_zero
  have hBC : ContDiffOn 𝕜 n (fun A ↦ ((B A)⁻¹ * C A).row) {A | IsUnit (B A)} := by
    refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_
    simp only [Matrix.row_apply, Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ ↦ (hinv i k).mul (hC k j)
  exact hBC.congr fun A hA ↦ orderedGraphChart_symm_trans_apply e e' A hA

/-- The atlas of the finite Grassmannian consisting of the graph charts of the orderings
`Fin (r + (N - r)) ≃ Fin N` of the coordinates. -/
noncomputable instance instChartedSpace :
    ChartedSpace (Fin r → Fin (N - r) → 𝕜) (finiteGrassmannian 𝕜 r N) where
  atlas := range orderedGraphChart
  chartAt W := orderedGraphChart (exists_mem_orderedGraphChart_source W).choose
  mem_chart_source W := (exists_mem_orderedGraphChart_source W).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The charts of the atlas of the finite Grassmannian are exactly the graph charts of the
orderings of the coordinates. -/
theorem mem_atlas_iff (c : OpenPartialHomeomorph (finiteGrassmannian 𝕜 r N)
      (Fin r → Fin (N - r) → 𝕜)) :
    c ∈ atlas (Fin r → Fin (N - r) → 𝕜) (finiteGrassmannian 𝕜 r N) ↔
      ∃ e, orderedGraphChart e = c :=
  Iff.rfl

/-- Each graph chart belongs to the atlas of the finite Grassmannian. -/
theorem orderedGraphChart_mem_atlas (e : Fin (r + (N - r)) ≃ Fin N) :
    orderedGraphChart e ∈ atlas (Fin r → Fin (N - r) → 𝕜) (finiteGrassmannian 𝕜 r N) :=
  mem_range_self e

/-- The finite Grassmannian over a nontrivially normed field, with its graph charts, is a `C^n`
manifold for every `n`; for `n = ω` it is an analytic manifold. Over `ℂ` this is the complex
manifold structure of the complex Grassmannian. -/
instance instIsManifold (n : ℕ∞ω) :
    IsManifold 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) n (finiteGrassmannian 𝕜 r N) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
  simpa using contDiffOn_orderedGraphChart_symm_trans e e' n

/-- The finite Grassmannian over a normed `ℝ`-algebra `𝕜`, such as `ℂ`, is, with the same graph
charts, a real `C^n` manifold for every `n`. -/
instance instIsManifoldReal [NormedAlgebra ℝ 𝕜] (n : ℕ∞ω) :
    IsManifold 𝓘(ℝ, Fin r → Fin (N - r) → 𝕜) n (finiteGrassmannian 𝕜 r N) :=
  (instIsManifold n).restrictScalars ℝ

/-- Each graph chart of the finite Grassmannian is a `C^n` map on its domain. -/
theorem contMDiffOn_orderedGraphChart (e : Fin (r + (N - r)) ≃ Fin N) (n : ℕ∞ω) :
    ContMDiffOn 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) n
      (orderedGraphChart e) (orderedGraphChart (𝕜 := 𝕜) e).source :=
  contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (n := n) (orderedGraphChart_mem_atlas e))

/-- The inverse of each graph chart of the finite Grassmannian, `A ↦` the span of the rows of
`(1 | A)` read in the ordering `e`, is a `C^n` map. -/
theorem contMDiff_orderedGraphChart_symm (e : Fin (r + (N - r)) ≃ Fin N) (n : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) n
      (orderedGraphChart (𝕜 := 𝕜) e).symm := by
  rw [← contMDiffOn_univ]
  simpa using contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (n := n) (orderedGraphChart_mem_atlas (𝕜 := 𝕜) e))

/-- **Maps into the Grassmannian given by `C^n` frames are `C^n`.** A map `f` to the finite
Grassmannian which near `x` sends `y` to the span of the rows of a frame `F y` depending `C^n` on
`y` at `x` is `C^n` at `x`; for `n = ω` it is analytic there. In the graph chart of an ordering
whose pivot block of `F x` is invertible it is `y ↦ B(F y)⁻¹ C(F y)`. The rows of `F y` need not be
linearly independent, nor describe `f`, away from `x`. -/
theorem contMDiffAt_of_eventually_eq_frameSpan {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → finiteGrassmannian 𝕜 r N} {F : M → Fin r → Fin N → 𝕜} {x : M}
    {n : ℕ∞ω} (hF : ContMDiffAt I 𝓘(𝕜, Fin r → Fin N → 𝕜) n F x)
    (hf : ∀ᶠ y in 𝓝 x, ∃ hy : LinearIndependent 𝕜 (F y), f y = frameSpan ⟨F y, hy⟩) :
    ContMDiffAt I 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) n f x := by
  obtain ⟨hx, hfx⟩ := hf.self_of_nhds
  obtain ⟨e, he⟩ := exists_mem_orderedGraphChart_source (f x)
  rw [hfx, frameSpan_mem_orderedGraphChart_source_iff] at he
  set B : (Fin r → Fin N → 𝕜) → Matrix (Fin r) (Fin r) 𝕜 :=
    fun G ↦ Matrix.submatrix G id (e ∘ Fin.castAdd (N - r))
  set C : (Fin r → Fin N → 𝕜) → Matrix (Fin r) (Fin (N - r)) 𝕜 :=
    fun G ↦ Matrix.submatrix G id (e ∘ Fin.natAdd r)
  have hdet : (B (F x)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 he).ne_zero
  -- The chart reading `G ↦ B(G)⁻¹ C(G)` is `C^n` near `F x`.
  have hchart : ContDiffAt 𝕜 n (fun G ↦ ((B G)⁻¹ * C G).row) (F x) := by
    have hB : ∀ i k, ContDiffAt 𝕜 n (fun G ↦ B G i k) (F x) := fun i k ↦ by
      simp only [B, Matrix.submatrix, Matrix.of_apply, Function.comp_apply, id]
      fun_prop
    have hC : ∀ k j, ContDiffAt 𝕜 n (fun G ↦ C G k j) (F x) := fun k j ↦ by
      simp only [C, Matrix.submatrix, Matrix.of_apply, Function.comp_apply, id]
      fun_prop
    refine contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦ ?_
    simp only [Matrix.row_apply, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ ↦ (ContDiffAt.matrix_inv_apply hB hdet i k).mul (hC k j)
  have hB' : ∀ᶠ y in 𝓝 x, (B (F y)).det ≠ 0 :=
    (((continuous_id.matrix_submatrix id _).matrix_det.continuousAt).comp
      hF.continuousAt).eventually_ne hdet
  refine ((contMDiff_orderedGraphChart_symm e n).contMDiffAt.comp x
    (hchart.comp_contMDiffAt hF)).congr_of_eventuallyEq ?_
  filter_upwards [hf, hB'] with y ⟨hy, hfy⟩ hyB
  have hu : IsUnit (Matrix.submatrix (⟨F y, hy⟩ : finiteFullRankFrame 𝕜 r N).val id
      (e ∘ Fin.castAdd (N - r))) := (Matrix.isUnit_iff_isUnit_det _).2 hyB.isUnit
  rw [Function.comp_apply, hfy]
  refine ((orderedGraphChart e).left_inv
    ((frameSpan_mem_orderedGraphChart_source_iff e _).2 hu)).symm.trans ?_
  exact congrArg (orderedGraphChart e).symm (orderedGraphChart_frameSpan e _ hu)

end Manifold

end finiteGrassmannian
end TauCeti
