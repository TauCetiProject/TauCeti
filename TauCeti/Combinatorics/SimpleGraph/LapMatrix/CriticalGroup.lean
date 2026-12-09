/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
public import TauCeti.LinearAlgebra.SumZeroLattice
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.MatrixTree
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# The critical group of a graph

For a finite simple graph `G` on a vertex type `V`, the Laplacian `L` over `ℤ` maps `ℤ^V` into
the lattice `TauCeti.sumZeroLattice V` of integer vectors with coordinate sum `0`. The critical
group `K(G)` is the quotient of this lattice by the image of `L`.

For a vertex `q`, restriction to `V ∖ {q}` is an isomorphism of `sumZeroLattice V` onto
`ℤ^{V ∖ {q}}`, and it carries the image of `L` onto the image of the reduced Laplacian
`L[V ∖ {q}]`, the matrix `L` with the row and the column of `q` deleted. So
`K(G) ≅ ℤ^{V ∖ {q}} / L[V ∖ {q}] ℤ^{V ∖ {q}}`. The cokernel of a square integer matrix has
`|det|` elements, with `Nat.card = 0` for an infinite group, and `det L[V ∖ {q}]` is the number
of spanning trees by the matrix-tree theorem. Thus for a nonempty `V` the order of `K(G)` is the
number of spanning trees of `G`. For a disconnected graph both sides are `0`.

## Main definitions

* `SimpleGraph.criticalGroup`: the critical group `sumZeroLattice V / L ℤ^V`.
* `SimpleGraph.reducedLapMatrix`: the Laplacian with the row and the column of `q` deleted.
* `SimpleGraph.criticalGroupEquivReduced`: the reduced-Laplacian presentation as a linear
  equivalence.

## Main statements

* `SimpleGraph.range_mulVecLin_lapMatrix_le_sumZeroLattice`: the image of `L` lies in
  `sumZeroLattice V`.
* `SimpleGraph.nonempty_criticalGroup_addEquiv_reduced`: `K(G) ≅ ℤ^{V ∖ {q}} / L[V ∖ {q}]`.
* `SimpleGraph.natCard_criticalGroup`: for a nonempty `V`, `Nat.card K(G)` is the number of
  spanning trees.
* `SimpleGraph.IsTree.subsingleton_criticalGroup`: the critical group of a tree is trivial.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001: Theorem 14.13.3 and the count after it, p. 329, for connected graphs.
-/

public section

open Finset Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **critical group** `(ℤ^V ∩ 𝟙^⊥) / L ℤ^V` of `G`: the lattice of integer vectors with
coordinate sum `0`, modulo the image of the Laplacian over `ℤ`. -/
abbrev criticalGroup : Type _ :=
  sumZeroLattice V ⧸
    (LinearMap.range (G.lapMatrix ℤ).mulVecLin).comap (sumZeroLattice V).subtype

/-- The reduced Laplacian at `q`: the Laplacian over `ℤ` with the row and the column of `q`
deleted. -/
def reducedLapMatrix (q : V) : Matrix {x // x ≠ q} {x // x ≠ q} ℤ :=
  (G.lapMatrix ℤ).submatrix Subtype.val Subtype.val

/-- The entries of the reduced Laplacian are entries of the Laplacian. -/
@[simp]
theorem reducedLapMatrix_apply (q : V) (x y : {x // x ≠ q}) :
    G.reducedLapMatrix q x y = G.lapMatrix ℤ x y := by
  rw [reducedLapMatrix, submatrix_apply]

/-- The determinant of the reduced Laplacian is the number of spanning trees
(Kirchhoff's matrix-tree theorem). -/
theorem det_reducedLapMatrix (q : V) : (G.reducedLapMatrix q).det = G.numSpanningTrees := by
  rw [reducedLapMatrix]
  exact G.det_submatrix_lapMatrix_eq_numSpanningTrees ℤ q

/-- The image of the Laplacian over `ℤ` lies in the lattice of vectors with coordinate sum `0`. -/
theorem range_mulVecLin_lapMatrix_le_sumZeroLattice :
    LinearMap.range (G.lapMatrix ℤ).mulVecLin ≤ sumZeroLattice V := by
  rintro _ ⟨v, rfl⟩
  rw [mulVecLin_apply, mem_sumZeroLattice]
  simpa [one_dotProduct] using G.one_dotProduct_mulVec_lapMatrix v

/-- Off `q`, the Laplacian applied to `v` is the reduced Laplacian applied to `v - v q`
restricted to `V ∖ {q}`. -/
theorem reducedLapMatrix_mulVec_sub_apply (q : V) (v : V → ℤ) (x : {x // x ≠ q}) :
    (G.reducedLapMatrix q *ᵥ fun y ↦ v y - v q) x = (G.lapMatrix ℤ *ᵥ v) x := by
  -- the constant vector `v q • 1` lies in the kernel of the Laplacian
  have hv : G.lapMatrix ℤ *ᵥ v = G.lapMatrix ℤ *ᵥ (v - v q • 1) := by
    rw [mulVec_sub, mulVec_smul, lapMatrix_mulVec_one_eq_zero, smul_zero, sub_zero]
  rw [hv]
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ q]
  simp

/-- Restriction to `V ∖ {q}` carries the image of the Laplacian in `sumZeroLattice V` onto the
image of the reduced Laplacian. -/
theorem map_sumZeroLatticeEquiv_comap_range_lapMatrix (q : V) :
    ((LinearMap.range (G.lapMatrix ℤ).mulVecLin).comap (sumZeroLattice V).subtype).map
        (sumZeroLatticeEquiv q : sumZeroLattice V →ₗ[ℤ] {x // x ≠ q} → ℤ) =
      LinearMap.range (G.reducedLapMatrix q).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv⟩ := Submodule.mem_comap.1 hz
    refine ⟨fun y ↦ v y - v q, funext fun x ↦ ?_⟩
    rw [mulVecLin_apply, reducedLapMatrix_mulVec_sub_apply, LinearEquiv.coe_toLinearMap,
      sumZeroLatticeEquiv_apply, ← mulVecLin_apply, hv, Submodule.subtype_apply]
  · rintro _ ⟨u, rfl⟩
    -- extend `u` by `0` at `q`
    let w : V → ℤ := fun y ↦ if h : y = q then 0 else u ⟨y, h⟩
    have hw : G.lapMatrix ℤ *ᵥ w ∈ LinearMap.range (G.lapMatrix ℤ).mulVecLin :=
      ⟨w, mulVecLin_apply _ _⟩
    refine ⟨⟨G.lapMatrix ℤ *ᵥ w, G.range_mulVecLin_lapMatrix_le_sumZeroLattice hw⟩,
      Submodule.mem_comap.2 hw, funext fun x ↦ ?_⟩
    rw [LinearEquiv.coe_toLinearMap, sumZeroLatticeEquiv_apply, mulVecLin_apply,
      Submodule.coe_mk, ← G.reducedLapMatrix_mulVec_sub_apply q w x]
    congr 1
    funext y
    simp [w, y.property]

/-- The **reduced-Laplacian presentation** of the critical group, as a linear equivalence:
`K(G) ≅ ℤ^{V ∖ {q}} / L[V ∖ {q}] ℤ^{V ∖ {q}}`, induced by restriction to `V ∖ {q}`. -/
noncomputable def criticalGroupEquivReduced (q : V) :
    G.criticalGroup ≃ₗ[ℤ]
      (({x // x ≠ q} → ℤ) ⧸ LinearMap.range (G.reducedLapMatrix q).mulVecLin) :=
  Submodule.Quotient.equiv _ _ (sumZeroLatticeEquiv q)
    (G.map_sumZeroLatticeEquiv_comap_range_lapMatrix q)

/-- **The reduced-Laplacian presentation** of the critical group:
`K(G) ≅ ℤ^{V ∖ {q}} / L[V ∖ {q}] ℤ^{V ∖ {q}}` for every vertex `q`. -/
theorem nonempty_criticalGroup_addEquiv_reduced (q : V) :
    Nonempty (G.criticalGroup ≃+
      (({x // x ≠ q} → ℤ) ⧸ LinearMap.range (G.reducedLapMatrix q).mulVecLin)) :=
  ⟨(G.criticalGroupEquivReduced q).toAddEquiv⟩

/-- **The order of the critical group** is the number of spanning trees, with `Nat.card = 0` for
an infinite group; for a disconnected graph both sides are `0`. -/
theorem natCard_criticalGroup [Nonempty V] : Nat.card G.criticalGroup = G.numSpanningTrees := by
  obtain ⟨q⟩ := ‹Nonempty V›
  rw [Nat.card_congr (G.criticalGroupEquivReduced q).toEquiv,
    natCard_quotient_range_mulVecLin_eq_natAbs_det, det_reducedLapMatrix, Int.natAbs_natCast]

variable {G} in
/-- The critical group of a tree is trivial. -/
theorem IsTree.subsingleton_criticalGroup (hG : G.IsTree) : Subsingleton G.criticalGroup := by
  have : Nonempty V := hG.connected.nonempty
  exact (Nat.card_eq_one_iff_unique.1
    (G.natCard_criticalGroup.trans hG.numSpanningTrees_eq_one)).1

end SimpleGraph
