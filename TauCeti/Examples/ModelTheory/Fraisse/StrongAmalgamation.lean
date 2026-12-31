/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Graph.StrongAmalgamation
public import TauCeti.ModelTheory.Fraisse.LinearOrderStrongAmalgamation
import TauCeti.ModelTheory.BackAndForth.Graph

/-!
# Regression examples: strong amalgamation

Two edges sharing a root vertex amalgamate freely into a graph with three vertices, whose images
meet exactly in the root. Two chains `a < b` and `a < c` amalgamate into the chain `a < b < c`.
-/

public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set SimpleGraph

namespace TauCeti.StrongAmalgamationExamples

/-- The embedding of the one-vertex edgeless graph into the edge on `Fin 2`, sending the root
vertex to `0`. -/
def graphRoot :
    letI := (⊥ : SimpleGraph (Fin 1)).structure
    letI := (⊤ : SimpleGraph (Fin 2)).structure
    Fin 1 ↪[Language.graph] Fin 2 := by
  let := (⊥ : SimpleGraph (Fin 1)).structure
  let := (⊤ : SimpleGraph (Fin 2)).structure
  exact
    { toFun := fun _ => 0
      inj' := fun _ _ _ => Subsingleton.elim _ _
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun
        | .adj, x => by
          rw [SimpleGraph.relMap_adj, SimpleGraph.relMap_adj]
          simp }

private theorem graphRoot_apply (x : Fin 1) :
    letI := (⊥ : SimpleGraph (Fin 1)).structure
    letI := (⊤ : SimpleGraph (Fin 2)).structure
    graphRoot x = 0 := by
  let := (⊥ : SimpleGraph (Fin 1)).structure
  let := (⊤ : SimpleGraph (Fin 2)).structure
  rw [graphRoot]
  rfl

private theorem graphRoot_range :
    letI := (⊥ : SimpleGraph (Fin 1)).structure
    letI := (⊤ : SimpleGraph (Fin 2)).structure
    range graphRoot = {0} := by
  let := (⊥ : SimpleGraph (Fin 1)).structure
  let := (⊤ : SimpleGraph (Fin 2)).structure
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [graphRoot_apply, mem_singleton_iff]
  · intro hx
    rw [mem_singleton_iff] at hx
    exact ⟨0, (graphRoot_apply 0).trans hx.symm⟩

-- Two edges sharing a root amalgamate freely in three vertices. Their images meet exactly in
-- the root, and the two new vertices are not adjacent.
/-- Two edges sharing a root amalgamate freely in three vertices. -/
theorem graph_check : (
    letI := (⊥ : SimpleGraph (Fin 1)).structure
    letI := (⊤ : SimpleGraph (Fin 2)).structure
    letI := (Language.graph.freeAmalgamGraph graphRoot graphRoot).structure
    Nat.card (Fin 2 ⊕ Σ _ : Unit, ↥(range graphRoot)ᶜ) = 3 ∧
      range (Language.graph.freeAmalgamInlEmbedding graphRoot graphRoot) ∩
          range (Language.graph.freeAmalgamInrEmbedding graphRoot graphRoot) =
        {Sum.inl 0} ∧
      ¬ (Language.graph.freeAmalgamGraph graphRoot graphRoot).Adj
        (Language.graph.freeAmalgamInlEmbedding graphRoot graphRoot 1)
        (Language.graph.freeAmalgamInrEmbedding graphRoot graphRoot 1)) := by
  let := (⊥ : SimpleGraph (Fin 1)).structure
  let := (⊤ : SimpleGraph (Fin 2)).structure
  let := (Language.graph.freeAmalgamGraph graphRoot graphRoot).structure
  have h1 : (1 : Fin 2) ∉ range graphRoot := by
    rw [graphRoot_range, mem_singleton_iff]
    decide
  refine ⟨?_, ?_, Language.graph.not_freeAmalgamGraph_adj_of_notMem_range _ _ h1 h1⟩
  · have hc : Nat.card ↥(range graphRoot)ᶜ = 1 := by
      rw [graphRoot_range]
      let e : ↥({0} : Set (Fin 2))ᶜ ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨1, by simp⟩
          left_inv := by
            rintro ⟨x, hx⟩
            apply Subtype.ext
            rcases x with ⟨x, hx'⟩
            match x, hx' with
            | 0, _ => exact (hx rfl).elim
            | 1, _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_unique]
    rw [Nat.card_sum, Nat.card_sigma]
    have hu : (∑ _ : Unit, Nat.card ↥(range graphRoot)ᶜ) = 1 := by
      simpa using hc
    rw [hu]
    simp
  · rw [Language.graph.range_freeAmalgam_inter]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [Embedding.comp_apply, Language.graph.freeAmalgamInlEmbedding_apply, graphRoot_apply]
      exact mem_singleton _
    · intro hx
      rw [mem_singleton_iff] at hx
      refine ⟨0, ?_⟩
      rw [Embedding.comp_apply, Language.graph.freeAmalgamInlEmbedding_apply, graphRoot_apply]
      exact hx.symm

attribute [local instance] orderStructure

/-- The embedding of the one-element linear order into the chain on `Fin 2`, sending the root
point to `0`. -/
def orderRoot : Fin 1 ↪[Language.order] Fin 2 :=
  StrongHomClass.toEmbedding
    (⟨⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩, fun {x y} => by
      simp [Subsingleton.elim x y]⟩ : Fin 1 ↪o Fin 2)

private theorem orderRoot_apply (x : Fin 1) : orderRoot x = 0 := by
  unfold orderRoot StrongHomClass.toEmbedding
  -- The order embedding sends every root point to zero.
  rfl

-- The extensions `a < b` and `a < c` of the root `a` amalgamate as `a < b < c`, with
-- distinct `b` and `c`.
/-- Two chains extending a single root amalgamate into a three-element chain. -/
theorem linearOrder_check :
    let b : linearOrderAmalgamCarrier (B := Fin 2) orderRoot := .inl 1
    let c : linearOrderAmalgamCarrier (B := Fin 2) orderRoot :=
      linearOrderAmalgamInr orderRoot orderRoot 1
    let a : linearOrderAmalgamCarrier (B := Fin 2) orderRoot := .inl 0
    linearOrderAmalgamLE orderRoot orderRoot a b ∧
      linearOrderAmalgamLE orderRoot orderRoot b c ∧ a ≠ b ∧ b ≠ c := by
  intro b c a
  have h1 : (1 : Fin 2) ∉ range orderRoot := by
    rintro ⟨x, hx⟩
    rw [orderRoot_apply] at hx
    exact (by decide : (0 : Fin 2) ≠ 1) hx
  have hc : c = .inr ⟨1, h1⟩ := linearOrderAmalgamInr_of_notMem orderRoot orderRoot h1
  have hpred : linearOrderAmalgamPred orderRoot orderRoot (.inl 1) =
      linearOrderAmalgamPred orderRoot orderRoot (.inr ⟨1, h1⟩) := by
    rw [linearOrderAmalgamPred_inl, linearOrderAmalgamPred_inr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (linearOrderAmalgamLE_inl_inl orderRoot orderRoot 0 1).2 (by decide)
  · rw [hc]
    exact (linearOrderAmalgamLE_inl_inr_of_pred_eq orderRoot orderRoot hpred).1
  · intro h
    have hh : (Sum.inl 0 : linearOrderAmalgamCarrier (B := Fin 2) orderRoot) = .inl 1 := h
    exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inl_injective hh)
  · intro h
    have hh : (Sum.inl 1 : linearOrderAmalgamCarrier (B := Fin 2) orderRoot) = .inr ⟨1, h1⟩ :=
      h.trans hc
    cases hh

end TauCeti.StrongAmalgamationExamples
