/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.MinorSparse.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-!
# The sharp minor-sparsity bound for complete graphs

Selecting one vertex in each member bounds the order of every quotient by the order of
the original graph. For a complete graph, the family of all singletons realizes the
largest possible edge density.
-/

public section

open Set SimpleGraph

namespace Graph

variable {V E : Type*} {c : ℝ}

/-- A multigraph on `n` vertices is `(c, 0)`-minor-sparse whenever `n - 1 ≤ 2c`. -/
theorem isMinorSparse_of_ncard_vertexSet_sub_one_le (G : Graph V E) [Finite V(G)]
    (hc : (V(G).ncard : ℝ) - 1 ≤ 2 * c) : G.IsMinorSparse c 0 := by
  classical
  apply isMinorSparse_iff.mpr
  intro S hS
  choose f hf using fun A : S ↦ hS.nonempty A.property
  let g : S → V(G) := fun A ↦ ⟨f A, hS.subset_vertexSet A A.property (hf A)⟩
  have hinj : Function.Injective g := by
    intro A B h
    have heq : f A = f B := congrArg Subtype.val h
    exact Subtype.ext (hS.pairwiseDisjoint.elim A.property B.property
      (Set.not_disjoint_iff.mpr ⟨f A, hf A, heq.symm ▸ hf B⟩))
  let := Fintype.ofFinite V(G)
  have hcard : S.card ≤ V(G).ncard := by
    simpa using Fintype.card_le_of_injective g hinj
  have hs : (S.card : ℝ) - 1 ≤ 2 * c :=
    le_trans (sub_le_sub (Nat.cast_le.mpr hcard) le_rfl) hc
  rw [add_zero, ← coe_edgeFinset, ncard_coe_finset]
  calc
    _ ≤ ((Fintype.card S).choose 2 : ℝ) :=
      Nat.cast_le.mpr card_edgeFinset_le_card_choose_two
    _ = (S.card : ℝ) * (S.card - 1 : ℝ) / 2 := by rw [Fintype.card_coe, Nat.cast_choose_two]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg S.card)]

/-- A complete graph on a nonempty finite vertex type is `(c, 0)`-minor-sparse exactly
when the degree of a vertex is at most `2c`. -/
theorem isMinorSparse_ofSimpleGraph_completeGraph_iff [Fintype V] [Nonempty V] :
    (ofSimpleGraph (completeGraph V)).IsMinorSparse c 0 ↔
      (Fintype.card V : ℝ) - 1 ≤ 2 * c := by
  classical
  let G := ofSimpleGraph (completeGraph V)
  constructor
  · intro hG
    let S : Finset (Set V) := Finset.univ.image singleton
    have hcard : S.card = Fintype.card V := by
      unfold S
      rw [Finset.card_image_of_injective _ Set.singleton_injective,
        Finset.card_univ]
    have hS : G.IsConnectedFamily S := by
      constructor
      · intro A hA B hB hne
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hB
        simpa [Function.onFun] using hne
      · exact fun _ _ ↦ Set.subset_univ _
      · intro A hA
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hA
        exact connected_of_vertexSet_eq_singleton (vertexSet_induce _ _)
    have htop : G.quotientGraph S = ⊤ := by
      apply top_unique
      intro A B h
      have hne := (top_adj A B).mp h
      obtain ⟨a, ha⟩ := hS.nonempty A.property
      obtain ⟨b, hb⟩ := hS.nonempty B.property
      refine quotientGraph_adj.mpr ⟨hne, a, ha, b, hb, (ofSimpleGraph_adj_iff a b).mpr ?_⟩
      intro hab
      exact hne (Subtype.ext (hS.pairwiseDisjoint.elim A.property B.property
        (Set.not_disjoint_iff.mpr ⟨a, ha, hab.symm ▸ hb⟩)))
    have h := isMinorSparse_iff.mp hG S hS
    change ((G.quotientGraph S).edgeSet.ncard : ℝ) ≤ _ at h
    rw [htop, ← coe_edgeFinset, ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_coe, hcard, Nat.cast_choose_two, add_zero] at h
    have hp : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact le_of_mul_le_mul_left (by linarith only [h]) hp
  · intro hc
    apply isMinorSparse_of_ncard_vertexSet_sub_one_le
    simpa [ofSimpleGraph] using hc

end Graph
