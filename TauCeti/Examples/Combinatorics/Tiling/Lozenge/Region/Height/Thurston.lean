/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Region.Height.Thurston
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.Region.Height.Boundary

/-!
# Checks: Thurston's criterion

* `R = {W(0)}` has no boundary height, since round the triangle `c₀` sums to `0 + 0 − 1 ≠ 0`, so
  by Thurston's criterion it has no tiling.
* `R₆' = {W(0,0), B(1,0), W(1,0), W(1,1), B(1,1), B(2,1)}` is simply connected (shelling, each
  face glued along one edge and adding one vertex). Every boundary height rises by `1` from
  `(2,1)` to `(1,1)` along the boundary path `(2,1) → (3,2) → (2,2) → (1,2) → (1,1)`, while the
  step `(2,1) → (1,1)` along the interior edge `((1,1),0)` is negative, so
  `ρ_R((2,1),(1,1)) = 0`: the inequality fails and `R₆'` has no tiling, although it has three
  faces of each colour. It does have a boundary height, `h = 0` at `(0,0)`, `(1,0)`, `(2,0)`,
  `(2,1)` and `h = 1` at `(3,2)`, `(2,2)`, `(1,2)`, `(1,1)`.
* Unit hexagon: `h = -1` where `x + y < 0` and `h = 0` elsewhere is a boundary height, and the
  inequalities `h(v) − h(u) ≤ ρ_R(u,v)` hold on `∂R` because `h` rises by `0` or `1` along every
  edge and the hexagon is connected; so by the criterion the unit hexagon has a tiling.
-/

public section

namespace TauCeti.Examples.LozengeThurstonChecks

open TauCeti

/-! ### A single face -/

/-- A single white face has no boundary height, so by Thurston's criterion it has no tiling. -/
example : ¬ ∃ M, IsTiling {(⟨(0, 0), true⟩ : TriFace)} M := by
  rw [thurston_tileable_iff (Set.toFinite _) (isSimplyConnectedRegion_singleton _)]
  rintro ⟨h, hb, -⟩
  exact LozengeBoundaryHeightChecks.not_isBoundaryHeight_of_edges
    (fun k => mem_boundaryEdges_iff.2 (by fin_cases k <;> simp [Prod.ext_iff])) h hb

/-! ### Six faces with three of each colour and no tiling -/

/-- `R₆' = {W(0,0), B(1,0), W(1,0), W(1,1), B(1,1), B(2,1)}`. -/
abbrev sixFaces : Set TriFace :=
  insert ⟨(2, 1), false⟩ (insert ⟨(1, 1), false⟩ (insert ⟨(1, 1), true⟩
    (insert ⟨(1, 0), true⟩ (insert ⟨(1, 0), false⟩ {⟨(0, 0), true⟩}))))

/-- `R₆'` is simply connected, by shelling in the order `W(0,0)`, `B(1,0)`, `W(1,0)`, `W(1,1)`,
`B(1,1)`, `B(2,1)`, each face glued along one edge and adding one new vertex. -/
theorem isSimplyConnectedRegion_sixFaces : IsSimplyConnectedRegion sixFaces := by
  have h1 := isSimplyConnectedRegion_singleton (⟨(0, 0), true⟩ : TriFace)
  have h2 := h1.insert_of_notMem_regionVertices (f := ⟨(1, 0), false⟩) (i := 1) (p := (2, 1))
    (by simp) (by simp) (by simp [Prod.ext_iff])
  have h3 := h2.insert_of_notMem_regionVertices (f := ⟨(1, 0), true⟩) (i := 2) (p := (2, 0))
    (by simp) (by simp) (by simp [Prod.ext_iff])
  have h4 := h3.insert_of_notMem_regionVertices (f := ⟨(1, 1), true⟩) (i := 0) (p := (2, 2))
    (by simp) (by simp) (by simp [Prod.ext_iff])
  have h5 := h4.insert_of_notMem_regionVertices (f := ⟨(1, 1), false⟩) (i := 2) (p := (1, 2))
    (by simp) (by simp) (by simp [Prod.ext_iff])
  exact h5.insert_of_notMem_regionVertices (f := ⟨(2, 1), false⟩) (i := 1) (p := (3, 2))
    (by simp) (by simp) (by simp [Prod.ext_iff])

theorem mem_boundaryEdges_sixFaces (e : TriEdge)
    (he : (e.whiteFace ∈ sixFaces ↔ e.blackFace ∉ sixFaces) := by
      simp [sixFaces, Prod.ext_iff]) :
    e ∈ boundaryEdges sixFaces :=
  mem_boundaryEdges_iff.2 he

/-- Every boundary height of `R₆'` rises by `1` from `(2,1)` to `(1,1)`. -/
theorem sub_eq_one_of_isBoundaryHeight_sixFaces {h : ℤ × ℤ → ℤ} (hb : IsBoundaryHeight sixFaces h) :
    h (1, 1) - h (2, 1) = 1 := by
  have h₁ := hb.sub_eq (mem_boundaryEdges_sixFaces ⟨(2, 1), 2⟩)
  have h₂ := hb.sub_eq (mem_boundaryEdges_sixFaces ⟨(2, 2), 0⟩)
  have h₃ := hb.sub_eq (mem_boundaryEdges_sixFaces ⟨(1, 2), 0⟩)
  have h₄ := hb.sub_eq (mem_boundaryEdges_sixFaces ⟨(1, 1), 1⟩)
  simp only [TriEdge.target_mk, latticeDir_zero, latticeDir_one, latticeDir_two,
    neutralIncrement_def, Prod.mk_add_mk] at h₁ h₂ h₃ h₄
  norm_num at h₁ h₂ h₃ h₄
  omega

/-- The step `(2,1) → (1,1)` along the edge `((1,1),0)` of `W(1,1)` is negative, so
`ρ_R((2,1),(1,1)) = 0`. -/
theorem orientedDist_sixFaces : orientedDist sixFaces (2, 1) (1, 1) = 0 := by
  have hadj : (regionGraph sixFaces).Adj (2, 1) (1, 1) := by
    refine regionGraph_adj.2 ⟨⟨(1, 1), 0⟩, ?_, ?_⟩
    · exact mem_regionEdges.2 ⟨⟨(1, 1), true⟩, by simp, by simp⟩
    · simp [TriEdge.endpoints_def, Sym2.eq_swap]
  have hneg : ¬ IsPositiveStep (2, 1) (1, 1) := by
    simp [isPositiveStep_iff, Prod.ext_iff]
  have := orientedDist_le_positiveSteps (.cons hadj .nil)
  simp only [positiveSteps_cons, positiveSteps_nil, hneg, ite_false] at this
  omega

/-- **`R₆'` has no tiling**: the inequality of Thurston's criterion fails at `(2,1)`, `(1,1)`. -/
example : ¬ ∃ M, IsTiling sixFaces M := by
  rw [thurston_tileable_iff (Set.toFinite _) isSimplyConnectedRegion_sixFaces]
  rintro ⟨h, hb, hineq⟩
  have := hineq (2, 1) (v_mem_boundaryVertices (mem_boundaryEdges_sixFaces ⟨(2, 1), 2⟩)) (1, 1)
    (v_mem_boundaryVertices (mem_boundaryEdges_sixFaces ⟨(1, 1), 1⟩))
  rw [orientedDist_sixFaces, sub_eq_one_of_isBoundaryHeight_sixFaces hb] at this
  omega

/-- The explicit boundary height of `R₆'`: `0` at `(0,0)`, `(1,0)`, `(2,0)`, `(2,1)` and `1` at
`(3,2)`, `(2,2)`, `(1,2)`, `(1,1)`. -/
def sixFacesHeight (p : ℤ × ℤ) : ℤ := if p.2 = 2 ∨ p = (1, 1) then 1 else 0

/-- `sixFacesHeight` is a boundary height of `R₆'`: `R₆'` passes the boundary test of Thurston's
criterion and fails only the inequality. -/
theorem isBoundaryHeight_sixFacesHeight : IsBoundaryHeight sixFaces sixFacesHeight := by
  rw [isBoundaryHeight_def]
  rintro ⟨⟨x, y⟩, k⟩ he
  rw [mem_boundaryEdges_iff] at he
  fin_cases k <;>
    simp [sixFaces, Prod.ext_iff, sixFacesHeight, neutralIncrement_def] at he ⊢ <;>
    split_ifs <;> omega

/-! ### The unit hexagon -/

open LozengeBoundaryHeightChecks

/-- A height function on the whole lattice: `-1` where `x + y < 0` and `0` elsewhere. On the
boundary of the unit hexagon it is `0` at `(1,0)`, `(1,1)`, `(0,1)` and `-1` at `(-1,0)`,
`(-1,-1)`, `(0,-1)`. -/
def hexagonHeight (p : ℤ × ℤ) : ℤ := if p.1 + p.2 < 0 then -1 else 0

/-- `hexagonHeight` rises by `0` or `1` along every edge, so it is a height function on every
region. -/
theorem isHeightFunctionOn_hexagonHeight (R : Set TriFace) :
    IsHeightFunctionOn R hexagonHeight := by
  rw [isHeightFunctionOn_def]
  rintro ⟨⟨x, y⟩, k⟩ -
  fin_cases k <;> simp [hexagonHeight] <;> split_ifs <;> omega

/-- `hexagonHeight` is a boundary height of the unit hexagon. -/
theorem isBoundaryHeight_hexagonHeight : IsBoundaryHeight hexagon hexagonHeight := by
  rw [isBoundaryHeight_def]
  rintro ⟨⟨x, y⟩, k⟩ he
  rw [mem_boundaryEdges_iff] at he
  fin_cases k <;>
    simp [hexagon, vertexFaces_def, Prod.ext_iff, hexagonHeight, neutralIncrement_def] at he ⊢ <;>
    split_ifs <;> omega

/-- The unit hexagon is connected: its six faces share the vertex `0`. -/
theorem isConnectedRegion_hexagon : IsConnectedRegion hexagon := by
  simp only [hexagon, vertexFaces_def, Finset.coe_insert, Finset.coe_singleton]
  refine .insert_of_mem_regionVertices (u := (0, 0)) ?_ (by simp) (by simp)
  refine .insert_of_mem_regionVertices (u := (0, 0)) ?_ (by simp) (by simp)
  refine .insert_of_mem_regionVertices (u := (0, 0)) ?_ (by simp) (by simp)
  refine .insert_of_mem_regionVertices (u := (0, 0)) ?_ (by simp) (by simp)
  exact .insert_of_mem_regionVertices (u := (0, 0)) (isConnectedRegion_singleton _) (by simp)
    (by simp)

/-- **The unit hexagon satisfies Thurston's inequalities** for `hexagonHeight`:
`h(v) − h(u) ≤ ρ_R(u,v)` on `∂R`, since `hexagonHeight` is a height function on the connected
region `R`. -/
theorem hexagonHeight_sub_le_orientedDist {u v : ℤ × ℤ} (hu : u ∈ boundaryVertices hexagon)
    (hv : v ∈ boundaryVertices hexagon) :
    hexagonHeight v - hexagonHeight u ≤ orientedDist hexagon u v :=
  (isHeightFunctionOn_hexagonHeight _).sub_le_orientedDist
    (isConnectedRegion_def.1 isConnectedRegion_hexagon _
      (boundaryVertices_subset_regionVertices hu) _
      (boundaryVertices_subset_regionVertices hv))

/-- **The unit hexagon is tileable** by Thurston's criterion, with a tiling whose height cochain is
exact. -/
example : ∃ M, IsTiling hexagon M ∧ IsExactCochainOn hexagon (heightCochain M) :=
  (exists_isTiling_isExactCochainOn_iff (Set.toFinite _) isConnectedRegion_hexagon).2
    ⟨_, isBoundaryHeight_hexagonHeight, fun _ hu _ hv => hexagonHeight_sub_le_orientedDist hu hv⟩

end TauCeti.Examples.LozengeThurstonChecks
