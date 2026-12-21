/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Flat.Lattice
public import TauCeti.Combinatorics.Matroid.Graphic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Setoid

/-!
# Flats of the braid matroid

The braid matroid on a vertex type `V` is `SimpleGraph.cycleMatroid` of the complete graph.
Each flat is a disjoint union of complete graphs on the blocks of a partition of `V`,
with isolated vertices forming singleton blocks.

* `SimpleGraph.cycleMatroid_top_closure_eq` describes closure as completing each connected
  component to a clique.
* `Setoid.isFlat_cycleMatroid_top` gives the flat of all edges within the blocks.
* `Matroid.Flat.braidOrderIso` identifies the lattice of flats with equivalence relations
  ordered by refinement. The forward map takes connected components and the
  inverse takes the edges of the graph given by `SimpleGraph.fromRel`, as described by
  `Setoid.coe_braidOrderIso_symm_apply`.
* `Matroid.Flat.toNat_eRk_add_card_quotient_braidOrderIso` expresses the rank of a flat on
  a finite vertex type as the number of vertices minus the number of blocks, using
  `Matroid.IsGraphicMatroid.toNat_eRk_add_numComponents`.

On finite vertex sets this identifies sums over flats of a fixed rank with sums over
partitions having a fixed number of blocks.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  §2.5 (braid matroids).
-/

public section

open SimpleGraph

variable {V : Type*}

/-- In the complete graph, closure joins all distinct pairs within each connected component
of the graph defined by `A`. Diagonal pairs in `A` have no effect. -/
theorem SimpleGraph.cycleMatroid_top_closure_eq {A : Set (Sym2 V)} :
    (⊤ : SimpleGraph V).cycleMatroid.closure A =
      (fromRel (fromEdgeSet A).reachableSetoid).edgeSet := by
  ext ⟨u, v⟩
  rw [mem_cycleMatroid_closure_iff _ le_top]
  simp [and_comm]

/-- The edges joining distinct vertices in the same class of an equivalence relation
form a flat of the braid matroid. -/
theorem Setoid.isFlat_cycleMatroid_top (r : Setoid V) :
    (⊤ : SimpleGraph V).cycleMatroid.IsFlat (fromRel r).edgeSet := by
  rw [Matroid.isFlat_iff_closure_eq, cycleMatroid_top_closure_eq, fromEdgeSet_edgeSet,
    Setoid.fromRel_reachableSetoid]

namespace Matroid.Flat

/-- The order isomorphism from flats of the braid matroid to partitions of the vertices,
ordered by refinement. The inverse includes every edge within each block. -/
noncomputable def braidOrderIso (V : Type*) : (⊤ : SimpleGraph V).cycleMatroid.Flat ≃o Setoid V :=
  Equiv.toOrderIso
    { toFun := fun F ↦ (fromEdgeSet F).reachableSetoid
      invFun := fun r ↦ ⟨_, r.isFlat_cycleMatroid_top⟩
      left_inv := by
        intro F
        apply SetLike.ext'
        rw [coe_mk, ← cycleMatroid_top_closure_eq, F.isFlat.closure]
      right_inv := by
        intro r
        simp only [coe_mk, fromEdgeSet_edgeSet, Setoid.fromRel_reachableSetoid] }
    (fun F H h ↦ by
      simp only [Equiv.coe_fn_mk, Setoid.le_iff_rel_le, reachableSetoid_rel_eq]
      exact Reachable.mono' (fromEdgeSet_mono (SetLike.coe_subset_coe.mpr h)))
    (fun _ _ h ↦ by
      simp only [Equiv.coe_fn_symm_mk, ← SetLike.coe_subset_coe, coe_mk]
      exact edgeSet_mono (fromRel_monotone (Setoid.le_iff_rel_le.mp h)))

-- Only the pointwise rule is a simp lemma so inverse laws and comparisons simplify first.
/-- The partition of a flat is its reachability relation on all vertices. -/
theorem braidOrderIso_apply (F : (⊤ : SimpleGraph V).cycleMatroid.Flat) :
    braidOrderIso V F = (fromEdgeSet F).reachableSetoid := by
  simp only [braidOrderIso, Equiv.toOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]

/-- Two vertices are in the same block of the partition exactly when joined in the flat. -/
@[simp] theorem braidOrderIso_apply_apply (F : (⊤ : SimpleGraph V).cycleMatroid.Flat)
    (u v : V) : braidOrderIso V F u v ↔ (fromEdgeSet F).Reachable u v := by
  rw [braidOrderIso_apply, reachableSetoid_apply]

/-- The flat of a partition consists of all distinct pairs in the same class. -/
@[simp] theorem _root_.Setoid.coe_braidOrderIso_symm_apply (r : Setoid V) :
    ((braidOrderIso V).symm r : Set (Sym2 V)) = (fromRel r).edgeSet := by
  simp only [braidOrderIso, Equiv.toOrderIso, OrderIso.symm_mk, RelIso.coe_fn_mk,
    Equiv.coe_fn_symm_mk, coe_mk]

/-- Membership of a pair in the flat of a partition. -/
@[simp] theorem mem_braidOrderIso_symm_apply {r : Setoid V} {u v : V} :
    s(u, v) ∈ (braidOrderIso V).symm r ↔ r u v ∧ u ≠ v := by
  rw [← SetLike.mem_coe, r.coe_braidOrderIso_symm_apply]
  simp

/-- On a finite vertex set the rank of a braid matroid flat plus the number of blocks of
its partition is the number of vertices. -/
theorem toNat_eRk_add_card_quotient_braidOrderIso [Finite V]
    (F : (⊤ : SimpleGraph V).cycleMatroid.Flat) :
    ((⊤ : SimpleGraph V).cycleMatroid.eRk F).toNat +
      Nat.card (Quotient (braidOrderIso V F)) = Nat.card V := by
  let G := fromEdgeSet (F : Set (Sym2 V))
  -- Both `G.ConnectedComponent` and `Quotient G.reachableSetoid` unfold to `Quot G.Reachable`.
  have h : G.ConnectedComponent = Quotient G.reachableSetoid := rfl
  rw [braidOrderIso_apply, ← h, ← numComponents_def]
  exact (⊤ : SimpleGraph V).isGraphicMatroid_cycleMatroid.toNat_eRk_add_numComponents
    (F.coe_subset_ground.trans_eq (cycleMatroid_ground _))

end Matroid.Flat
