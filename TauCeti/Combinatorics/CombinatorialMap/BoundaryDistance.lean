/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocallyFinite
public import TauCeti.Combinatorics.CombinatorialMap.SimpleBoundary
import TauCeti.Combinatorics.CombinatorialMap.Connectivity

/-!
# Distances from the boundary of a combinatorial map

In a map with a boundary, the boundary is the face of a root dart `ρ`. The *boundary distance*
`M.boundaryDist ρ d` is the least graph distance from a vertex of this face to the vertex of `d`. It
is the distance along which a triangulation with a boundary is explored layer by layer.

The face of `ρ` consists of all the integer iterates of `ρ` under the face permutation `φ`
(`TauCeti.CombinatorialMap.boundaryDist_eq_iInf_zpow`). When the face is finite, the iterates
`φ^i ρ` with `i ≥ 0` suffice (`TauCeti.CombinatorialMap.boundaryDist_eq_iInf_iterate`). When it is
infinite they can miss a part of the face: on the bi-infinite path they give a larger distance to
some vertices.

## Main definitions

* `TauCeti.CombinatorialMap.boundaryDist`: the least distance from a dart of the face of `ρ`.

## Main statements

* `TauCeti.CombinatorialMap.exists_rootDist_eq_boundaryDist`: the boundary distance is attained.
* `TauCeti.CombinatorialMap.boundaryDist_eq_zero_iff`: the darts at boundary distance `0` are those
  at the vertices of the boundary.
* `TauCeti.CombinatorialMap.boundaryDist_α_right_le`: crossing an edge increases the boundary
  distance by at most `1`.
* `TauCeti.CombinatorialMap.boundaryDist_ne_top_iff`: the boundary distance of a dart is finite iff
  a path joins its vertex to the vertex of `ρ`.
* `TauCeti.LocallyFiniteMap.finite_setOf_boundaryDist_lt`: in a locally finite map, finitely many
  darts lie at bounded distance from a finite face.

## References

* N. Curien and J.-F. Le Gall, *First-passage percolation and local modifications of distances in
  random triangulations*, Ann. Sci. Éc. Norm. Supér. (4) 52 (2019), 631-701, §2.3 (the balls of a
  triangulation with a boundary, for the distance from the boundary).
-/

open Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-- The *boundary distance* of `d`: the least extended graph distance from a vertex of the face of
`ρ` to the vertex of `d`. It is `⊤` when no path joins the two. -/
noncomputable def boundaryDist (ρ d : D) : ℕ∞ :=
  ⨅ (x : D) (_ : M.faceOf x = M.faceOf ρ), M.rootDist x d

/-- The boundary distance is the infimum of the distances from the darts of the face of `ρ`. -/
theorem boundaryDist_def (ρ d : D) :
    M.boundaryDist ρ d = ⨅ (x : D) (_ : M.faceOf x = M.faceOf ρ), M.rootDist x d := (rfl)

variable {M}

/-- The boundary distance of `d` is at least `n` iff every dart of the face of `ρ` is at distance
at least `n` from `d`. -/
theorem le_boundaryDist_iff {ρ d : D} {n : ℕ∞} :
    n ≤ M.boundaryDist ρ d ↔ ∀ x, M.faceOf x = M.faceOf ρ → n ≤ M.rootDist x d := by
  simp only [boundaryDist_def, le_iInf_iff]

/-- The boundary distance of `d` is less than `n` iff a dart of the face of `ρ` is at distance less
than `n` from `d`. -/
theorem boundaryDist_lt_iff {ρ d : D} {n : ℕ∞} :
    M.boundaryDist ρ d < n ↔ ∃ x, M.faceOf x = M.faceOf ρ ∧ M.rootDist x d < n := by
  simp only [boundaryDist_def, iInf_lt_iff, exists_prop]

/-- The boundary distance is at most the distance from any dart of the face of `ρ`. -/
theorem boundaryDist_le_rootDist_of_faceOf_eq {ρ x : D} (h : M.faceOf x = M.faceOf ρ) (d : D) :
    M.boundaryDist ρ d ≤ M.rootDist x d :=
  le_boundaryDist_iff.1 le_rfl x h

variable (M) in
/-- The boundary distance is at most the distance from the root. -/
theorem boundaryDist_le_rootDist (ρ d : D) : M.boundaryDist ρ d ≤ M.rootDist ρ d :=
  boundaryDist_le_rootDist_of_faceOf_eq rfl d

variable (M) in
/-- **The boundary distance is attained** at a dart of the face of `ρ`. -/
theorem exists_rootDist_eq_boundaryDist (ρ d : D) :
    ∃ x, M.faceOf x = M.faceOf ρ ∧ M.rootDist x d = M.boundaryDist ρ d := by
  have : Nonempty {x // M.faceOf x = M.faceOf ρ} := ⟨⟨ρ, rfl⟩⟩
  obtain ⟨x, hx⟩ := ENat.exists_eq_iInf fun x : {x // M.faceOf x = M.faceOf ρ} ↦ M.rootDist x d
  exact ⟨x, x.property, by rw [hx, boundaryDist_def, iInf_subtype]⟩

/-! ### The boundary walk -/

variable (M) in
/-- The boundary distance is the least distance from an integer iterate of `ρ` under the face
permutation. The face can be infinite. -/
theorem boundaryDist_eq_iInf_zpow (ρ d : D) :
    M.boundaryDist ρ d = ⨅ n : ℤ, M.rootDist ((M.facePerm ^ n) ρ) d := by
  have hface (x : D) : M.faceOf x = M.faceOf ρ ↔ x ∈ range fun n : ℤ ↦ (M.facePerm ^ n) ρ :=
    eq_comm.trans M.faceOf_eq_faceOf_iff
  simp only [boundaryDist_def, hface, iInf_range]

/-- When the face of `ρ` is finite, the boundary distance is the least distance from an iterate
`φ^i ρ` with `i ≥ 0`. This can fail when the face is infinite, as on the bi-infinite path. -/
theorem boundaryDist_eq_iInf_iterate {ρ : D} (hρ : ρ ∈ periodicPts M.facePerm) (d : D) :
    M.boundaryDist ρ d = ⨅ i : ℕ, M.rootDist (M.facePerm^[i] ρ) d := by
  refine le_antisymm (le_iInf fun i ↦
    boundaryDist_le_rootDist_of_faceOf_eq (M.faceOf_iterate_facePerm i ρ) d) ?_
  obtain ⟨x, hx, hxd⟩ := M.exists_rootDist_eq_boundaryDist ρ d
  obtain ⟨i, -, rfl⟩ := (M.faceOf_eq_faceOf_iff_exists_iterate hρ).1 hx
  exact hxd ▸ iInf_le _ i

/-! ### Boundary distances and the cells of the map -/

/-- A dart is at boundary distance `0` iff its vertex is on the boundary of the face of `ρ`. -/
@[simp]
theorem boundaryDist_eq_zero_iff {ρ d : D} :
    M.boundaryDist ρ d = 0 ↔ M.vertexOf d ∈ M.boundaryVertices (M.faceOf ρ) := by
  simp only [boundaryDist_def, ENat.iInf_eq_zero, exists_prop, rootDist_eq_zero_iff,
    mem_boundaryVertices]

/-- The darts of the face of `ρ` are at boundary distance `0`. -/
theorem boundaryDist_eq_zero_of_faceOf_eq {ρ d : D} (h : M.faceOf d = M.faceOf ρ) :
    M.boundaryDist ρ d = 0 :=
  boundaryDist_eq_zero_iff.2 (h ▸ M.vertexOf_mem_boundaryVertices d)

variable (M) in
/-- The root is at boundary distance `0`. -/
@[simp]
theorem boundaryDist_self (ρ : D) : M.boundaryDist ρ ρ = 0 := boundaryDist_eq_zero_of_faceOf_eq rfl

/-- The boundary distance depends only on the face of `ρ` and on the vertex of `d`. -/
theorem boundaryDist_congr {ρ ρ' d d' : D} (hρ : M.faceOf ρ = M.faceOf ρ')
    (hd : M.vertexOf d = M.vertexOf d') : M.boundaryDist ρ d = M.boundaryDist ρ' d' := by
  simp only [boundaryDist_def, hρ, M.rootDist_congr rfl hd]

variable (M) in
/-- The darts at a vertex are at the same boundary distance. -/
@[simp]
theorem boundaryDist_σ_right (ρ d : D) : M.boundaryDist ρ (M.σ d) = M.boundaryDist ρ d :=
  boundaryDist_congr rfl (M.vertexOf_σ d)

variable (M) in
/-- The dart `σ (α ρ)`, the next dart of the face of `ρ`, defines the same boundary distance. -/
@[simp]
theorem boundaryDist_σ_α_left (ρ d : D) : M.boundaryDist (M.σ (M.α ρ)) d = M.boundaryDist ρ d :=
  boundaryDist_congr (M.faceOf_σ_α ρ) rfl

variable (M) in
/-- The boundary distance of `d'` is at most that of `d` plus the distance from `d` to `d'`. -/
theorem boundaryDist_le_add_rootDist (ρ d d' : D) :
    M.boundaryDist ρ d' ≤ M.boundaryDist ρ d + M.rootDist d d' := by
  obtain ⟨x, hx, hxd⟩ := M.exists_rootDist_eq_boundaryDist ρ d
  rw [← hxd]
  exact (boundaryDist_le_rootDist_of_faceOf_eq hx d').trans (M.rootDist_triangle x d d')

variable (M) in
/-- Crossing an edge increases the boundary distance by at most `1`. -/
theorem boundaryDist_α_right_le (ρ d : D) : M.boundaryDist ρ (M.α d) ≤ M.boundaryDist ρ d + 1 :=
  (M.boundaryDist_le_add_rootDist ρ d _).trans (by gcongr; exact M.rootDist_α_le_one d)

/-- A dart is at finite boundary distance iff a path joins its vertex to the vertex of the root. -/
theorem boundaryDist_ne_top_iff {ρ d : D} :
    M.boundaryDist ρ d ≠ ⊤ ↔ M.graph.Reachable (M.vertexOf ρ) (M.vertexOf d) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx, hxd⟩ := M.exists_rootDist_eq_boundaryDist ρ d
    exact (reachable_vertexOf_iff.2 (M.mem_orbit_cartographicGroup_of_faceOf_eq hx)).trans
      (M.rootDist_ne_top_iff.1 (hxd ▸ h))
  · exact ne_top_of_le_ne_top (M.rootDist_ne_top_iff.2 h) (M.boundaryDist_le_rootDist ρ d)

/-- In a connected map, all boundary distances are finite. -/
theorem IsConnected.boundaryDist_ne_top (hM : M.IsConnected) (ρ d : D) :
    M.boundaryDist ρ d ≠ ⊤ :=
  boundaryDist_ne_top_iff.2 (hM.graph_connected.preconnected _ _)

/-! ### Mirror image and transport -/

variable (M) in
/-- The distance from the face of `ρ` in the mirror image is the distance from the face of the
opposite dart `α ρ` in the map. -/
@[simp]
theorem boundaryDist_mirror (ρ d : D) :
    M.mirror.boundaryDist ρ d = M.boundaryDist (M.α ρ) d := by
  simp only [boundaryDist_def, faceOf_mirror_eq_iff, rootDist_mirror]
  -- The rotation carries the darts of the mirror face to those of the original face.
  refine M.σ.iInf_congr fun x ↦ ?_
  rw [faceOf_σ, rootDist_σ_left]

variable (M) in
/-- Transport preserves the boundary distance: that of `d` from the face of `ρ` in the transported
map is that of their preimages. -/
@[simp]
theorem boundaryDist_transport {D' : Type*} (e : D ≃ D') (ρ d : D') :
    (M.transport e).boundaryDist ρ d = M.boundaryDist (e.symm ρ) (e.symm d) := by
  simp only [boundaryDist_def, faceOf_transport_eq_iff, rootDist_transport]
  exact e.symm.iInf_congr fun _ ↦ rfl

end CombinatorialMap

/-! ### Finiteness -/

/-- **Finitely many darts lie near a finite face.** In a locally finite map, if the face of `ρ` is
finite, then finitely many darts are at boundary distance less than `r`. -/
theorem LocallyFiniteMap.finite_setOf_boundaryDist_lt {D : Type*} (M : LocallyFiniteMap D) {ρ : D}
    (hρ : ρ ∈ periodicPts M.facePerm) (r : ℕ) : {d | M.boundaryDist ρ d < r}.Finite := by
  refine ((M.finite_preimage_faceOf hρ).biUnion fun x _ ↦
    M.finite_setOf_rootDist_lt x r).subset fun d hd ↦ ?_
  obtain ⟨x, hx, hxd⟩ := CombinatorialMap.boundaryDist_lt_iff.1 hd
  exact mem_biUnion hx hxd

end TauCeti
