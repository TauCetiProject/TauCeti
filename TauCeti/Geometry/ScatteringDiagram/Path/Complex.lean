/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Chamber
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Germ
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
import TauCeti.Geometry.ScatteringDiagram.Path.Meridian
import TauCeti.Geometry.ScatteringDiagram.WallSubcomplex
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Paths in polyhedral complexes

An interior point of a full-dimensional cell is an allowed vertex. At a relative
interior point of a wall,
short segments in a transverse direction isolate that wall and cross it from
negative to positive for a normal positive on the direction.

The local crossing construction uses the singleton midpoint crossing theorem for
polyhedral complexes, adapted from
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
-/

public section

open Set Filter Topology

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)

/-- An interior point of a full-dimensional cell is a vertex off all walls. -/
def interiorVertex (P : C.cellsOfCodimension 0) (x : interior (P : Set V)) :
    WallComplement (fun Q : C.walls => (Q : Set V)) :=
  ⟨x, fun Q hx => Set.disjoint_left.mp
    (C.interior_disjoint_support_codimensionGE_one (mem_cellsOfCodimension.mp P.property).1)
    x.property (subset_support (C.cellsOfCodimension_subset_cells_codimensionGE 1 Q.property) hx)⟩

/-- Passing to the wall complement preserves the chosen interior point. -/
@[simp]
theorem interiorVertex_val (P : C.cellsOfCodimension 0) (x : interior (P : Set V)) :
    (C.interiorVertex P x).val = x := (rfl)

/-- Short segments centered at a relative interior point of a wall isolate that wall.
The sign condition orients the crossing from its negative side to its positive side. -/
theorem eventually_exists_positive_crossing {P : C.walls} {p v : V}
    (hp : p ∈ intrinsicInterior ℝ (P : Set V)) {ν : V →ₗ[ℝ] ℝ}
    (hν : ν.ker = (affineSpan ℝ (P : Set V)).direction) (hv : 0 < ν v) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ (x y : WallComplement (fun Q : C.walls => (Q : Set V))) (_ : x ⟶ y),
        x.val = p - a • v ∧ y.val = p + a • v ∧
        ν (x.val - p) < 0 ∧ 0 < ν (y.val - p) ∧
        WallComplement.crossings x y = {(P, 1 / 2)} := by
  have hreg : p ∉ singularSupport (fun Q : C.walls => (Q : Set V)) := by
    intro hs
    obtain ⟨Q, hQ, hpQ⟩ := mem_support.mp (C.singularSupport_walls_subset_support_codimensionGE hs)
    have hQP := (C.eventually_eq_of_mem_cells_codimensionGE P.property hp).self_of_nhds Q
      (C.cells_codimensionGE_antitone (by decide : 1 ≤ 2) hQ) hpQ
    subst Q
    have hdimQ := (mem_cells_codimensionGE.mp hQ).2
    have hdimP := (mem_cellsOfCodimension.mp P.property).2
    omega
  have htrans : v ∉ (affineSpan ℝ (P : Set V)).direction := by
    rw [← hν, LinearMap.mem_ker]
    exact hv.ne'
  filter_upwards [C.eventually_exists_orderedCrossings_eq_singleton_midpoint
    (intrinsicInterior_subset hp) hreg htrans,
    self_mem_nhdsWithin] with a ha hapos
  obtain ⟨x, y, e, hx, hy, hcross⟩ := ha
  have ha0 : 0 < a := hapos
  refine ⟨x, y, e, hx, hy, ?_, ?_, ?_⟩
  · rw [hx, sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul]
    exact neg_neg_of_pos (mul_pos ha0 hv)
  · rw [hy, add_sub_cancel_left, map_smul, smul_eq_mul]
    exact mul_pos ha0 hv
  · ext a
    rw [← C.mem_orderedCrossings e a, hcross, List.mem_singleton, Set.mem_singleton_iff]

/-- Every wall admits a segment crossing only that wall, with positive velocity under
a functional normal to the wall. -/
theorem exists_positive_single_crossing (Q : C.walls) {ν : V →ₗ[ℝ] ℝ}
    (hν : ν.ker = (affineSpan ℝ (Q : Set V)).direction) :
    ∃ (x y : WallComplement (fun Q : C.walls => (Q : Set V))) (_ : x ⟶ y) (t : ℝ),
      WallComplement.crossings x y = {(Q, t)} ∧ 0 < ν (y.val - x.val) := by
  let := h.finiteDimensional
  have hQc := (mem_cellsOfCodimension.mp Q.property).1
  obtain ⟨p, hp⟩ := (C.nonempty _ hQc).intrinsicInterior (C.isConvexPolyhedron hQc).convex
  have hne : ν ≠ 0 := by
    intro he
    have hd := (mem_cellsOfCodimension.mp Q.property).2
    rw [← hν, he, LinearMap.ker_zero, finrank_top] at hd
    omega
  obtain ⟨v, hv⟩ := (LinearMap.surjective_iff_ne_zero.mpr hne) 1
  obtain ⟨_, x, y, e, -, -, hx, hy, ht⟩ :=
    (C.eventually_exists_positive_crossing hp hν (hv ▸ zero_lt_one)).exists
  refine ⟨x, y, e, 1 / 2, ht, ?_⟩
  rw [map_sub] at hx hy ⊢
  linarith

end TauCeti.FinitePolyhedralComplex
