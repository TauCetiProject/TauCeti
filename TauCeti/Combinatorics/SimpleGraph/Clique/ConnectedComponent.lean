/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Represents

/-!
# Independent representatives of connected components

Choosing one vertex from each component of an induced subgraph gives an independent set in
the original graph. Each vertex of the induced subgraph has at most one neighbour in this set.
The representatives from `SimpleGraph.ConnectedComponent.Represents.image_out` thus bound the number
of components by the independence number.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- If the induced graph on `s` has finitely many components, there is an independent finset in `s`
of size equal to the number of components. Each vertex of `s` has at most one neighbour in it. -/
theorem exists_isIndepSet_card_eq_card_connectedComponent_induce (G : SimpleGraph V)
    (s : Set V) [Finite (G.induce s).ConnectedComponent] :
    ∃ R : Finset V, (R : Set V) ⊆ s ∧ G.IsIndepSet (R : Set V) ∧
      R.card = Nat.card (G.induce s).ConnectedComponent ∧
      ∀ v ∈ s, (G.neighborSet v ∩ (R : Set V)).Subsingleton := by
  classical
  let T : Set s := Quot.out '' Set.univ (α := (G.induce s).ConnectedComponent)
  have hT : ConnectedComponent.Represents T Set.univ :=
    ConnectedComponent.Represents.image_out _
  have hTf : T.Finite := (Set.finite_univ (α := (G.induce s).ConnectedComponent)).image Quot.out
  let R := (hTf.image Subtype.val).toFinset
  have hR : (R : Set V) = Subtype.val '' T := Set.Finite.coe_toFinset _
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · rw [hR]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rw [hR]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact hne (congrArg Subtype.val (hT.injOn hx hy
      (ConnectedComponent.connectedComponentMk_eq_of_adj (induce_adj.mpr hadj))))
  · rw [← Set.ncard_coe_finset, hR, Set.ncard_image_of_injective _ Subtype.val_injective,
      hT.ncard_eq, Set.ncard_univ]
  · intro v hv
    rw [hR]
    rintro _ ⟨hxv, x, hx, rfl⟩ _ ⟨hyv, y, hy, rfl⟩
    have component_eq {a : s} (ha : G.Adj v a.val) :
        (G.induce s).connectedComponentMk ⟨v, hv⟩ = (G.induce s).connectedComponentMk a :=
      ConnectedComponent.connectedComponentMk_eq_of_adj (induce_adj.mpr ha)
    exact congrArg Subtype.val (hT.injOn hx hy ((component_eq hxv).symm.trans (component_eq hyv)))

/-- The number of connected components of a subgraph induced in a finite graph is at most
the independence number of the original graph. -/
theorem card_connectedComponent_induce_le_indepNum (G : SimpleGraph V) [Finite V] (s : Set V) :
    Nat.card (G.induce s).ConnectedComponent ≤ G.indepNum := by
  obtain ⟨R, _, hR, hcard, _⟩ := G.exists_isIndepSet_card_eq_card_connectedComponent_induce s
  exact hcard ▸ hR.card_le_indepNum

end SimpleGraph
