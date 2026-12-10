/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Chamber
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Germ

/-!
# Paths in polyhedral complexes

An interior point of a full-dimensional cell is an allowed vertex. At a relative
interior point of a wall,
short segments in a transverse direction isolate that wall and cross it from
negative to positive for a normal positive on the direction.

The local crossing construction specializes the midpoint crossing theorem of
`TauCeti.WallComplement`, adapted from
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

/-- A relative interior point of a wall lies on no other wall of the complex. -/
theorem eq_wall_of_mem_intrinsicInterior {P Q : C.walls} {x : V}
    (hx : x ∈ intrinsicInterior ℝ (P : Set V)) (hxQ : x ∈ (Q : Set V)) : Q = P := by
  let := h.finiteDimensional
  obtain ⟨hPC, hdP⟩ := mem_cellsOfCodimension.mp P.property
  obtain ⟨hQC, hdQ⟩ := mem_cellsOfCodimension.mp Q.property
  have hsub := C.subset_of_mem_intrinsicInterior hPC hQC hx hxQ
  exact Subtype.ext (C.eq_of_subset_of_finrank_direction_le hPC hQC hsub (by omega)).symm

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
  let := h.finiteDimensional
  have hreg : p ∉ singularSupport (fun Q : C.walls => (Q : Set V)) := by
    intro hs
    rcases mem_singularSupport.mp hs with ⟨Q, hQ⟩ | ⟨Q, S, hne, hQ, hS⟩
    · have hQP := C.eq_wall_of_mem_intrinsicInterior hp
        (intrinsicFrontier_subset (C.isClosed_wall Q) hQ)
      subst Q
      rw [← intrinsicClosure_sdiff_intrinsicInterior] at hQ
      exact hQ.2 hp
    · exact hne (congrArg (fun Q : C.walls => (affineSpan ℝ (Q : Set V)).direction)
        ((C.eq_wall_of_mem_intrinsicInterior hp hQ).trans
          (C.eq_wall_of_mem_intrinsicInterior hp hS).symm))
  have htrans (Q : C.walls) (hQ : p ∈ (Q : Set V)) :
      v ∉ (affineSpan ℝ (Q : Set V)).direction := by
    rw [C.eq_wall_of_mem_intrinsicInterior hp hQ, ← hν, LinearMap.mem_ker]
    exact hv.ne'
  filter_upwards [WallComplement.eventually_exists_crossings_midpoint C.isClosed_wall hreg htrans,
    self_mem_nhdsWithin] with a ha hapos
  obtain ⟨x, y, e, hx, hy, hcross⟩ := ha
  have ha0 : 0 < a := hapos
  refine ⟨x, y, e, hx, hy, ?_, ?_, ?_⟩
  · rw [hx, sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul]
    exact neg_neg_of_pos (mul_pos ha0 hv)
  · rw [hy, add_sub_cancel_left, map_smul, smul_eq_mul]
    exact mul_pos ha0 hv
  · ext ⟨Q, t⟩
    rw [hcross]
    simp only [mem_singleton_iff, Prod.mk.injEq]
    exact and_congr_left' ⟨C.eq_wall_of_mem_intrinsicInterior hp,
      fun hQP => hQP.symm ▸ intrinsicInterior_subset hp⟩

end TauCeti.FinitePolyhedralComplex
