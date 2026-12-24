/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.OneDimensional

/-!
# Combinatorial one-manifolds in low dimensions

Uses of the valence description of combinatorial `1`-manifolds
(`isCombinatorialManifold_one_iff`) and of their boundary vertices.

* The standard `1`-simplex is a combinatorial `1`-manifold whose two vertices have one-point
  links (`0`-balls), so both are boundary vertices; `∂Δ²` is a combinatorial `1`-manifold whose
  three vertices have two-point links (`0`-spheres), so none is a boundary vertex.
* The path `0 - 1 - 2 - 3` is a combinatorial `1`-manifold whose boundary vertices are exactly its
  two ends `0` and `3`.
* The tripod, three edges at the vertex `0`, is not a combinatorial `1`-manifold: `0` has three
  neighbours. An edge together with an isolated vertex is not one either: the isolated vertex
  has none.
-/

public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TauCeti.OneManifolds

/-! ### The standard `1`-simplex and the boundary of the `2`-simplex -/

/-- Both vertices of the standard `1`-simplex are boundary vertices: each has one neighbour. -/
theorem singleton_mem_manifoldBoundary_simplex_pair (i : Fin 2) :
    ({i} : Finset (Fin 2)) ∈ manifoldBoundary (simplex Finset.univ) := by
  have hK : IsCombinatorialManifold (simplex (Finset.univ : Finset (Fin 2))) 1 :=
    isCombinatorialManifold_simplex (by simp)
  have hN : {w | w ≠ i ∧ ({i, w} : Finset (Fin 2)) ∈ simplex Finset.univ} = {1 - i} := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_simplex, Finset.insert_nonempty, Finset.subset_univ,
      and_self, and_true, Set.mem_singleton_iff]
    revert i w
    decide
  rw [hK.singleton_mem_manifoldBoundary_iff_ncard, hN, Set.ncard_singleton]

/-- No vertex of `∂Δ²` is a boundary vertex: each has two neighbours. -/
theorem singleton_notMem_manifoldBoundary_simplexBoundary (i : Fin 3) :
    ({i} : Finset (Fin 3)) ∉ manifoldBoundary (simplexBoundary Finset.univ) := by
  have hK : IsCombinatorialManifold (simplexBoundary (Finset.univ : Finset (Fin 3))) 1 :=
    isCombinatorialManifold_simplexBoundary (by simp)
  have hN : {w | w ≠ i ∧ ({i, w} : Finset (Fin 3)) ∈ simplexBoundary Finset.univ} =
      ((Finset.univ.erase i : Finset (Fin 3)) : Set (Fin 3)) := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_simplexBoundary, Finset.insert_nonempty, true_and,
      Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff]
    revert i w
    decide
  have hi : ({i} : Finset (Fin 3)) ∈ simplexBoundary Finset.univ :=
    singleton_mem_simplexBoundary.mpr ⟨Finset.mem_univ i, fun h => by
      simpa using congrArg Finset.card h⟩
  rw [hK.singleton_notMem_manifoldBoundary_iff hi, hN, Set.ncard_coe_finset]
  simp

/-! ### The path on four vertices -/

/-- The path `0 - 1 - 2 - 3`. -/
abbrev path : _root_.PreAbstractSimplicialComplex (Fin 4) :=
  ofGenerators {{0, 1}, {1, 2}, {2, 3}}

/-- The neighbours of each vertex of the path. -/
def pathNeighbours : Fin 4 → Finset (Fin 4) := ![{1}, {0, 2}, {1, 3}, {2}]

/-- The neighbours of a vertex of the path, as listed by `pathNeighbours`. -/
theorem neighbours_path (v : Fin 4) :
    {w | w ≠ v ∧ ({v, w} : Finset (Fin 4)) ∈ path} = (pathNeighbours v : Set (Fin 4)) := by
  ext w
  simp only [Set.mem_ofPred_eq, mem_ofGenerators, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, Finset.insert_nonempty, true_and, Finset.mem_coe]
  revert v w
  decide

/-- Every face of the path has at most two vertices. -/
theorem dimension_path_le_one : dimension path ≤ 1 := by
  refine dimension_le_iff.mpr fun σ hσ => ?_
  obtain ⟨-, t, ht, hσt⟩ := mem_ofGenerators.mp hσ
  have ht2 : t.card = 2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> rfl
  have := Finset.card_le_card hσt
  exact_mod_cast (show σ.card - 1 ≤ 1 by omega)

/-- **The path is a combinatorial `1`-manifold**: every vertex has one or two neighbours. -/
theorem isCombinatorialManifold_path : IsCombinatorialManifold path 1 := by
  refine isCombinatorialManifold_one_iff.mpr ⟨dimension_path_le_one, fun v _ => ?_⟩
  have key : ∀ v : Fin 4, (pathNeighbours v).card = 1 ∨ (pathNeighbours v).card = 2 := by
    decide
  rw [neighbours_path, Set.ncard_coe_finset]
  exact key v

/-- The boundary vertices of the path are exactly its two ends. -/
theorem singleton_mem_manifoldBoundary_path_iff (v : Fin 4) :
    ({v} : Finset (Fin 4)) ∈ manifoldBoundary path ↔ v = 0 ∨ v = 3 := by
  rw [isCombinatorialManifold_path.singleton_mem_manifoldBoundary_iff_ncard, neighbours_path,
    Set.ncard_coe_finset]
  revert v
  decide

/-! ### Two non-manifolds -/

/-- The tripod: three edges at the vertex `0`. -/
abbrev tripod : _root_.PreAbstractSimplicialComplex (Fin 4) :=
  ofGenerators {{0, 1}, {0, 2}, {0, 3}}

/-- **The tripod is not a combinatorial `1`-manifold**: its centre has three neighbours. -/
theorem not_isCombinatorialManifold_tripod : ¬ IsCombinatorialManifold tripod 1 := by
  intro h
  have hN : {w | w ≠ 0 ∧ ({0, w} : Finset (Fin 4)) ∈ tripod} =
      (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_ofGenerators, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, Finset.insert_nonempty, true_and, Finset.coe_insert,
      Finset.coe_singleton]
    revert w
    decide
  have h0 : ({0} : Finset (Fin 4)) ∈ tripod :=
    mem_ofGenerators.mpr ⟨by simp, {0, 1}, by simp, by simp⟩
  have := (isCombinatorialManifold_one_iff.mp h).2 h0
  rw [hN, Set.ncard_coe_finset] at this
  simp at this

/-- An edge together with an isolated vertex. -/
abbrev edgeAndPoint : _root_.PreAbstractSimplicialComplex (Fin 3) :=
  ofGenerators {{0, 1}, {2}}

/-- **An edge with an isolated vertex is not a combinatorial `1`-manifold**: the isolated vertex
has no neighbour. -/
theorem not_isCombinatorialManifold_edgeAndPoint :
    ¬ IsCombinatorialManifold edgeAndPoint 1 := by
  intro h
  have hN : {w | w ≠ 2 ∧ ({2, w} : Finset (Fin 3)) ∈ edgeAndPoint} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_ofGenerators, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, Finset.insert_nonempty, true_and, Set.mem_empty_iff_false,
      iff_false]
    revert w
    decide
  have h2 : ({2} : Finset (Fin 3)) ∈ edgeAndPoint :=
    mem_ofGenerators.mpr ⟨by simp, {2}, by simp, subset_rfl⟩
  have := (isCombinatorialManifold_one_iff.mp h).2 h2
  rw [hN, Set.ncard_empty] at this
  simp at this

end TauCeti.OneManifolds
