/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
public import TauCeti.InformationTheory.Coding.Elementary.SingleParityCheck
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.MatrixTree
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# The critical group of a graph

For a finite simple graph `G` on a vertex type `V`, the Laplacian `L` over `ℤ` maps `ℤ^V` into
the lattice `TauCeti.singleParityCheckCode ℤ V` of integer vectors with coordinate sum `0`. The
critical group `K(G)` is the quotient of this lattice by the image of `L`.

For a vertex `q`, restriction to `V ∖ {q}` is an isomorphism of `singleParityCheckCode ℤ V` onto
`ℤ^{V ∖ {q}}`, and it carries the image of `L` onto the image of the reduced Laplacian
`L[V ∖ {q}]`, the matrix `L` with the row and the column of `q` deleted. So
`K(G) ≅ ℤ^{V ∖ {q}} / L[V ∖ {q}] ℤ^{V ∖ {q}}`. The cokernel of a square integer matrix has
`|det|` elements, with `Nat.card = 0` for an infinite group, and `det L[V ∖ {q}]` is the number
of spanning trees by the matrix-tree theorem. Thus for a nonempty `V` the order of `K(G)` is the
number of spanning trees of `G`. For a disconnected graph both sides are `0`.

## Main definitions

* `SimpleGraph.criticalGroup`: the critical group `singleParityCheckCode ℤ V / L ℤ^V`.
* `SimpleGraph.reducedLapMatrix`: the Laplacian with the row and the column of `q` deleted.
* `SimpleGraph.criticalGroupEquivReduced`: the reduced-Laplacian presentation as a linear
  equivalence.
* `SimpleGraph.Iso.criticalGroupEquiv`: isomorphic graphs have isomorphic critical groups.

## Main statements

* `SimpleGraph.range_mulVecLin_lapMatrix_le_singleParityCheckCode`: the image of `L` lies in
  `singleParityCheckCode ℤ V`.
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
  singleParityCheckCode ℤ V ⧸
    (LinearMap.range (G.lapMatrix ℤ).mulVecLin).comap (singleParityCheckCode ℤ V).subtype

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
  -- the matrix-tree theorem writes `Subtype.val` in the eta-expanded form `fun x => x.val`
  exact G.det_submatrix_lapMatrix_eq_numSpanningTrees ℤ q

/-- The image of the Laplacian over `ℤ` lies in the lattice of vectors with coordinate sum `0`. -/
theorem range_mulVecLin_lapMatrix_le_singleParityCheckCode :
    LinearMap.range (G.lapMatrix ℤ).mulVecLin ≤ singleParityCheckCode ℤ V := by
  rintro _ ⟨v, rfl⟩
  rw [mulVecLin_apply, mem_singleParityCheckCode]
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

/-- Restriction to `V ∖ {q}` carries the image of the Laplacian in `singleParityCheckCode ℤ V`
onto the image of the reduced Laplacian. -/
theorem map_singleParityCheckCodeEquiv_comap_range_lapMatrix (q : V) :
    ((LinearMap.range (G.lapMatrix ℤ).mulVecLin).comap (singleParityCheckCode ℤ V).subtype).map
        (singleParityCheckCodeEquiv ℤ q : singleParityCheckCode ℤ V →ₗ[ℤ] {x // x ≠ q} → ℤ) =
      LinearMap.range (G.reducedLapMatrix q).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv⟩ := Submodule.mem_comap.1 hz
    refine ⟨fun y ↦ v y - v q, funext fun x ↦ ?_⟩
    rw [mulVecLin_apply, reducedLapMatrix_mulVec_sub_apply, LinearEquiv.coe_toLinearMap,
      singleParityCheckCodeEquiv_apply, ← mulVecLin_apply, hv, Submodule.subtype_apply]
  · rintro _ ⟨u, rfl⟩
    -- extend `u` by `0` at `q`
    let w : V → ℤ := fun y ↦ if h : y = q then 0 else u ⟨y, h⟩
    have hw : G.lapMatrix ℤ *ᵥ w ∈ LinearMap.range (G.lapMatrix ℤ).mulVecLin :=
      ⟨w, mulVecLin_apply _ _⟩
    refine ⟨⟨G.lapMatrix ℤ *ᵥ w, G.range_mulVecLin_lapMatrix_le_singleParityCheckCode hw⟩,
      Submodule.mem_comap.2 hw, funext fun x ↦ ?_⟩
    rw [LinearEquiv.coe_toLinearMap, singleParityCheckCodeEquiv_apply, mulVecLin_apply,
      Submodule.coe_mk, ← G.reducedLapMatrix_mulVec_sub_apply q w x]
    congr 1
    funext y
    simp [w, y.property]

/-- The **reduced-Laplacian presentation** of the critical group, as a linear equivalence:
`K(G) ≅ ℤ^{V ∖ {q}} / L[V ∖ {q}] ℤ^{V ∖ {q}}`, induced by restriction to `V ∖ {q}`. -/
noncomputable def criticalGroupEquivReduced (q : V) :
    G.criticalGroup ≃ₗ[ℤ]
      (({x // x ≠ q} → ℤ) ⧸ LinearMap.range (G.reducedLapMatrix q).mulVecLin) :=
  Submodule.Quotient.equiv _ _ (singleParityCheckCodeEquiv ℤ q)
    (G.map_singleParityCheckCodeEquiv_comap_range_lapMatrix q)

/-- `criticalGroupEquivReduced q` sends the class of `z` to the class of its restriction to
`V ∖ {q}`. -/
@[simp]
theorem criticalGroupEquivReduced_mk (q : V) (z : singleParityCheckCode ℤ V) :
    G.criticalGroupEquivReduced q (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (singleParityCheckCodeEquiv ℤ q z) := by
  simp [criticalGroupEquivReduced]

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

section Iso

variable {W : Type*} [Fintype W] [DecidableEq W] {G} {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Relabelling the coordinates along a graph isomorphism carries the image of the Laplacian of
`G` in `singleParityCheckCode ℤ V` onto the image of the Laplacian of `H` in
`singleParityCheckCode ℤ W`. -/
private theorem Iso.map_comap_range_lapMatrix (e : G ≃g H) :
    ((LinearMap.range (G.lapMatrix ℤ).mulVecLin).comap (singleParityCheckCode ℤ V).subtype).map
        ((LinearEquiv.funCongrLeft ℤ ℤ e.toEquiv.symm).ofSubmodules _ _
          (map_funCongrLeft_singleParityCheckCode ℤ e.toEquiv) :
          singleParityCheckCode ℤ V →ₗ[ℤ] singleParityCheckCode ℤ W) =
      (LinearMap.range (H.lapMatrix ℤ).mulVecLin).comap (singleParityCheckCode ℤ W).subtype := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext z
  simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
    LinearEquiv.ofSubmodules_symm_apply, LinearMap.mem_range, mulVecLin_apply]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v ∘ e.symm, ?_⟩
    rw [e.lapMatrix_mulVec_comp_symm, hv]
    ext x
    simp [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply]
  · rintro ⟨u, hu⟩
    refine ⟨u ∘ e, ?_⟩
    have hu' : (u ∘ e) ∘ e.symm = u := funext fun x ↦ by simp
    have h := e.lapMatrix_mulVec_comp_symm (u ∘ e)
    rw [hu', hu] at h
    ext x
    simpa [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply] using
      (congrFun h (e x)).symm

/-- **Isomorphic graphs have isomorphic critical groups**, by relabelling the coordinates along
the isomorphism. -/
noncomputable def Iso.criticalGroupEquiv (e : G ≃g H) :
    G.criticalGroup ≃ₗ[ℤ] H.criticalGroup :=
  Submodule.Quotient.equiv _ _
    ((LinearEquiv.funCongrLeft ℤ ℤ e.toEquiv.symm).ofSubmodules _ _
      (map_funCongrLeft_singleParityCheckCode ℤ e.toEquiv))
    e.map_comap_range_lapMatrix

/-- `e.criticalGroupEquiv` sends the class of `z` to the class of `z ∘ e.symm`. -/
@[simp]
theorem Iso.criticalGroupEquiv_mk (e : G ≃g H) (z : singleParityCheckCode ℤ V) :
    e.criticalGroupEquiv (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ((LinearEquiv.funCongrLeft ℤ ℤ e.toEquiv.symm).ofSubmodules _ _
        (map_funCongrLeft_singleParityCheckCode ℤ e.toEquiv) z) := by
  simp [criticalGroupEquiv]

end Iso

end SimpleGraph
