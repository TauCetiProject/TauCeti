/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Graph.StrongAmalgamation
public import TauCeti.ModelTheory.Fraisse.LinearOrderStrongAmalgamation
public import TauCeti.ModelTheory.BackAndForth.Graph

/-!
# Regression examples: strong amalgamation

Two edges sharing a root vertex amalgamate freely into a graph with three vertices, whose images
meet exactly in the root. Two chains `a < b` and `a < c` amalgamate into the chain `a < b < c`.
-/

public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set SimpleGraph TauCeti

namespace TauCeti.StrongAmalgamationExamples

/-- The embedding of the one-vertex edgeless graph into the edge on `Fin 2`, sending the root
vertex to `0`. -/
def graphRoot :
    letI := (⊥ : SimpleGraph (Fin 1)).structure
    letI := (⊤ : SimpleGraph (Fin 2)).structure
    Fin 1 ↪[Language.graph] Fin 2 := by
  let := (⊥ : SimpleGraph (Fin 1)).structure
  let := (⊤ : SimpleGraph (Fin 2)).structure
  exact SimpleGraph.Embedding.toLanguageEmbedding
    ⟨⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩, by simp⟩

private theorem graphRoot_apply (x : Fin 1) :
    letI := (⊥ : SimpleGraph (Fin 1)).structure
    letI := (⊤ : SimpleGraph (Fin 2)).structure
    graphRoot x = 0 := by
  let := (⊥ : SimpleGraph (Fin 1)).structure
  let := (⊤ : SimpleGraph (Fin 2)).structure
  simp only [graphRoot, SimpleGraph.Embedding.toLanguageEmbedding_apply, RelEmbedding.coe_mk]
  exact congrFun (Function.Embedding.coeFn_mk _ _) x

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
      classical
      have h := Nat.card_congr (Equiv.Set.sumCompl ({0} : Set (Fin 2)))
      rw [Nat.card_sum, Nat.card_unique (α := ↥({0} : Set (Fin 2))), Nat.card_fin] at h
      omega
    rw [Nat.card_sum, Nat.card_sigma]
    have hu : (∑ _ : Unit, Nat.card ↥(range graphRoot)ᶜ) = 1 := by
      simpa using hc
    rw [hu]
    simp
  · rw [Language.graph.range_freeAmalgamInlEmbedding_inter_range_freeAmalgamInrEmbedding]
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
  simp only [orderRoot, StrongHomClass.toEmbedding_toFun, RelEmbedding.coe_mk]
  exact congrFun (Function.Embedding.coeFn_mk _ _) x

-- The extensions `a < b` and `a < c` of the root `a` amalgamate as `a < b < c`, with
-- distinct `b` and `c`.
/-- Two chains extending a single root amalgamate into a three-element chain. -/
theorem linearOrder_check :
    let o : Fin 1 ↪o Fin 2 := OrderEmbedding.ofStrictMono orderRoot (HomClass.strictMono orderRoot)
    let b : linearOrderAmalgamCarrier o o := linearOrderAmalgamInl o o 1
    let c : linearOrderAmalgamCarrier o o :=
      linearOrderAmalgamGlue o o 1
    let a : linearOrderAmalgamCarrier o o := linearOrderAmalgamInl o o 0
    Nat.card (linearOrderAmalgamCarrier o o) = 3 ∧ a < b ∧ b < c := by
  intro o b c a
  have h1 : (1 : Fin 2) ∉ range orderRoot := by
    rintro ⟨x, hx⟩
    rw [orderRoot_apply] at hx
    exact (by decide : (0 : Fin 2) ≠ 1) hx
  have hc : c = linearOrderAmalgamInr o o ⟨1, h1⟩ := linearOrderAmalgamGlue_of_notMem o o h1
  have hcut : linearOrderAmalgamCut o o (linearOrderAmalgamInl o o 1) =
      linearOrderAmalgamCut o o (linearOrderAmalgamInr o o ⟨1, h1⟩) := by
    rw [linearOrderAmalgamCut_inl, linearOrderAmalgamCut_inr]
  have ho : (o : Fin 1 → Fin 2) = ⇑orderRoot :=
    OrderEmbedding.coe_ofStrictMono (HomClass.strictMono orderRoot)
  have hr : range o = ({0} : Set (Fin 2)) := by
    rw [ho]
    ext x
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact orderRoot_apply y
    · intro hx
      exact ⟨0, (orderRoot_apply 0).trans hx.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · have hcomp : Nat.card {c : Fin 2 // c ∉ range o} = 1 := by
      rw [hr, Nat.card_eq_fintype_card]
      decide
    rw [Nat.card_congr (linearOrderAmalgamEquiv o o), Nat.card_sum, Nat.card_fin, hcomp]
  · refine lt_of_le_of_ne
      ((linearOrderAmalgamInl_le_linearOrderAmalgamInl_iff o o 0 1).2 (by decide)) ?_
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (linearOrderAmalgamInl_injective o o h)
  · rw [hc]
    exact lt_of_le_of_ne (linearOrderAmalgamInl_le_linearOrderAmalgamInr_of_cut_eq o o hcut)
      (linearOrderAmalgamInl_ne_linearOrderAmalgamInr o o 1 ⟨1, h1⟩)

end TauCeti.StrongAmalgamationExamples
