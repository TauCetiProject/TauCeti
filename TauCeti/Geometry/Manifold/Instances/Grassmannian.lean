/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Topology.Grassmannian.Graph

/-!
# Finite Grassmannians as analytic manifolds

Let `𝕜` be a nontrivially normed field. The finite Grassmannian
`TauCeti.finiteGrassmannian 𝕜 r N` of `r`-dimensional subspaces of `𝕜ᴺ`, with its frame-quotient
topology, is a `C^n` manifold over `𝕜` for every `n`, analytic for `n = ω`, modelled on the
`r × (N - r)` arrays of entries; over `ℂ` this is the complex manifold structure of the complex
Grassmannian.

The charts are the graph charts of `TauCeti.Topology.Grassmannian.Graph`. An ordering
`e : Fin (r + q) ≃ Fin N` of the coordinates of `𝕜ᴺ` singles out the `r` pivot coordinates
`e (Fin.castAdd q i)`. A plane `W` lies in the chart of `e` when its frames have an invertible
`r × r` block in the pivot columns, and then its chart coordinate is the `r × q` matrix `A` such
that `W` is spanned by the rows of `(1 | A)`, read in the ordering `e`
(`TauCeti.finiteGrassmannian.orderedGraphChart`). This is the coordinate graph chart
`TauCeti.finiteGrassmannian.graphChart` of the first coordinate plane after reindexing the
coordinates along `e` (`TauCeti.finiteGrassmannian.reindex`). This file shows that these charts
form a `C^n` atlas.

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

* `TauCeti.finiteGrassmannian.contDiffOn_orderedGraphChart_symm_trans`: the transition maps
  between graph charts are `C^n`.
* `TauCeti.finiteGrassmannian.instChartedSpace`: the atlas of graph charts.
* `TauCeti.finiteGrassmannian.instIsManifold`: the finite Grassmannian is a `C^n` manifold for
  every `n`.
* `TauCeti.finiteGrassmannian.contMDiffAt_of_eventually_eq_frameSpan`: maps given by spans of
  `C^n` frames are `C^n`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Chapter 1, §5 (the
  Grassmannian and its affine coordinate charts).
* J. Milnor and J. Stasheff, *Characteristic Classes*, §5 (graph charts of Grassmannians).
* The atlas `range orderedGraphChart` with `chartAt` chosen through
  `exists_mem_orderedGraphChart_source`, the proofs of `instIsManifold` (by
  `isManifold_of_contDiffOn`) and `instIsManifoldReal`, the chart-smoothness lemmas
  `contMDiffOn_orderedGraphChart` and `contMDiff_orderedGraphChart_symm`, and the frame criterion
  `contMDiffAt_of_eventually_eq_frameSpan` are adapted from the corresponding declarations of
  `TauCeti.Geometry.Manifold.Instances.Projectivization` (`Projectivization.instIsManifold`,
  `Projectivization.instIsManifoldReal`, `Projectivization.contMDiffOn_affineChart`,
  `Projectivization.contMDiff_affineChart_symm` and
  `Projectivization.contMDiffAt_of_eventually_eq_mk`).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti
namespace finiteGrassmannian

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
  have hB : ∀ i k, ContDiffOn 𝕜 n (fun A ↦ B A i k) {A | IsUnit (B A)} := fun i k ↦ by
    rw [show (fun A ↦ B A i k) = fun A ↦
        (graphFrame (Matrix.of A)).val i ((e.symm ∘ e' ∘ Fin.castAdd q) k) from
      funext fun A ↦ Matrix.submatrix_apply _ id _ i k]
    exact (contDiff_graphFrame_apply i _).contDiffOn
  have hC : ∀ k j, ContDiffOn 𝕜 n (fun A ↦ C A k j) {A | IsUnit (B A)} := fun k j ↦ by
    rw [show (fun A ↦ C A k j) = fun A ↦
        (graphFrame (Matrix.of A)).val k ((e.symm ∘ e' ∘ Fin.natAdd r) j) from
      funext fun A ↦ Matrix.submatrix_apply _ id _ k j]
    exact (contDiff_graphFrame_apply k _).contDiffOn
  have hBC : ContDiffOn 𝕜 n (fun A ↦ ((B A)⁻¹ * C A).row) {A | IsUnit (B A)} :=
    contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ContDiffOn.matrix_inv_mul_apply hB hC
      (fun A hA ↦ ((Matrix.isUnit_iff_isUnit_det _).1 hA).ne_zero) i j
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
      rw [show (fun G ↦ B G i k) = fun G ↦ G i ((e ∘ Fin.castAdd (N - r)) k) from
        funext fun G ↦ Matrix.submatrix_apply G id _ i k]
      fun_prop
    have hC : ∀ k j, ContDiffAt 𝕜 n (fun G ↦ C G k j) (F x) := fun k j ↦ by
      rw [show (fun G ↦ C G k j) = fun G ↦ G k ((e ∘ Fin.natAdd r) j) from
        funext fun G ↦ Matrix.submatrix_apply G id _ k j]
      fun_prop
    exact contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦
      ContDiffAt.matrix_inv_mul_apply hB hC hdet i j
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
