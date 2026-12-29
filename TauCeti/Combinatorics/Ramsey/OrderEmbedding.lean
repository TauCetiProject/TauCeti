/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option
import TauCeti.Combinatorics.Ramsey.Simultaneous

/-!
# The finite Ramsey theorem for order embeddings

For finite linear orders `V` and `W` and finitely many colours, there is `N` such that every
colouring of the order embeddings of `V` in `Fin N` is constant on the embeddings that factor
through some order embedding of `W` in `Fin N`
(`TauCeti.exists_forall_orderEmbedding_trans_eq`). This is
the finite Ramsey theorem for subsets of size `#V`, for arbitrary finite linear orders instead of
`Fin`. It says that finite linear orders have the Ramsey property for embeddings, which is the
input of the partite construction for ordered graphs.
-/

public section

namespace TauCeti

/-- **The finite Ramsey theorem for order embeddings.** Let `W` be a finite linear order and `K` a
finite set of colours. For some `N`, every colouring of the order embeddings of `V` in `Fin N` is
constant on the embeddings that factor through some order embedding of `W` in `Fin N`. -/
theorem exists_forall_orderEmbedding_trans_eq (V W K : Type*) [LinearOrder V] [LinearOrder W]
    [Finite W] [Finite K] :
    ∃ N : ℕ, ∀ c : (V ↪o Fin N) → K, ∃ j : W ↪o Fin N, ∀ e₁ e₂ : V ↪o W,
      c (e₁.trans j) = c (e₂.trans j) := by
  have := Fintype.ofFinite W
  let oW := (Fintype.orderIsoFinOfCardEq W rfl).symm
  by_cases hV : Finite V
  · have := Fintype.ofFinite V
    let oV := (Fintype.orderIsoFinOfCardEq V rfl).symm
    obtain ⟨N, -, hN⟩ := Fin.exists_orderEmbedding_simultaneous_ramsey (Fintype.card V)
      (Fintype.card W) fun _ ↦ Option K
    refine ⟨N, fun c ↦ ?_⟩
    obtain ⟨j, hj⟩ := hN fun i s ↦ if h : Fintype.card V = i then
      some (c ((oV.trans (Fin.castOrderIso h)).toOrderEmbedding.trans s)) else none
    refine ⟨oW.toOrderEmbedding.trans j, fun e₁ e₂ ↦ ?_⟩
    have key := hj _ le_rfl ((oV.symm.toOrderEmbedding.trans e₁).trans oW.toOrderEmbedding)
      ((oV.symm.toOrderEmbedding.trans e₂).trans oW.toOrderEmbedding)
    simp only [dite_true, Option.some.injEq] at key
    convert key using 2 <;> ext <;> simp
  · exact ⟨_, fun _ ↦ ⟨oW.toOrderEmbedding, fun e ↦ absurd (.of_injective e e.injective) hV⟩⟩

end TauCeti
