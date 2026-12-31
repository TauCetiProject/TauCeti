/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Address
public import TauCeti.Combinatorics.Tree.Plane.Address
public import TauCeti.Combinatorics.Tree.Plane.OrderedTree

/-!
# Translating zero-based addresses to plane tree addresses

The equivalence `TauCeti.PlaneTree.equivOrderedTree` preserves child order but the two
address conventions differ by one at each letter. Adding one identifies all vertices,
and identifies leaves with the plane vertices of degree zero. The translation is
distance preserving by `List.addressDist_map`.
-/

public section

namespace TauCeti.PlaneTree

private theorem mem_image_map_succ_equivOrderedTree (t : PlaneTree Unit) (v : List ℕ) :
    (v ∈ (equivOrderedTree t).vertices.image (List.map Nat.succ) ↔ v ∈ t.vertices) ∧
    (v ∈ (equivOrderedTree t).leaves.image (List.map Nat.succ) ↔
      v ∈ t.vertices ∧ t.degreeAt v = 0) := by
  induction t using PlaneTree.rec' generalizing v with
  | step a ts ih =>
    cases a
    rw [equivOrderedTree_node]
    cases v with
    | nil => simp
    | cons j v =>
      cases j with
      | zero => simp [-vertices_node, List.map_eq_cons_iff]
      | succ j =>
        rw [succ_cons_mem_vertices_node]
        by_cases hj : j < ts.length
        · have h := ih ts[j] (List.getElem_mem hj) v
          simpa [List.map_eq_cons_iff, hj] using h
        · simp [List.map_eq_cons_iff, hj]

/-- Adding one to every child index gives exactly the plane vertex addresses. -/
@[simp] theorem image_map_succ_vertices_equivOrderedTree (t : PlaneTree Unit) :
    (equivOrderedTree t).vertices.image (List.map Nat.succ) = t.vertices.toFinset := by
  ext v
  rw [List.mem_toFinset]
  exact (mem_image_map_succ_equivOrderedTree t v).1

/-- An address is valid exactly when its one-based translation is a plane vertex. -/
@[simp] theorem map_succ_mem_vertices_iff {t : PlaneTree Unit} {u : List ℕ} :
    u.map Nat.succ ∈ t.vertices ↔ u ∈ (equivOrderedTree t).vertices := by
  rw [← List.mem_toFinset, ← image_map_succ_vertices_equivOrderedTree]
  exact (List.map_injective_iff.mpr Nat.succ_injective).mem_finset_image

/-- The same translation identifies the leaf addresses with the childless plane vertices. -/
@[simp] theorem image_map_succ_leaves_equivOrderedTree (t : PlaneTree Unit) :
    (equivOrderedTree t).leaves.image (List.map Nat.succ) =
      t.vertices.toFinset.filter (fun v ↦ t.degreeAt v = 0) := by
  ext v
  rw [Finset.mem_filter, List.mem_toFinset]
  exact (mem_image_map_succ_equivOrderedTree t v).2

/-- An address is a leaf exactly when its one-based translation is a plane vertex of
degree zero. -/
theorem map_succ_mem_vertices_and_degreeAt_eq_zero_iff {t : PlaneTree Unit} {u : List ℕ} :
    (u.map Nat.succ ∈ t.vertices ∧ t.degreeAt (u.map Nat.succ) = 0) ↔
      u ∈ (equivOrderedTree t).leaves := by
  rw [← (mem_image_map_succ_equivOrderedTree t (u.map Nat.succ)).2]
  exact (List.map_injective_iff.mpr Nat.succ_injective).mem_finset_image

end TauCeti.PlaneTree
