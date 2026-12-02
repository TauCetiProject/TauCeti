/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Graph
public import TauCeti.ModelTheory.Interpolation.Malitz

/-!
# Examples: Malitz interpolation for `L_{ω₁ω}`

Downstream regression and worked examples exercising the public Malitz interpolation interface
`malitz_interpolation`, which gives a universal interpolant whenever the consequent is universal:

* **Degenerate interpolants**: over any relational language, when `φ` is unsatisfiable
  (`φ ⊨ ⊥`), `⊥` is a universal interpolant of `φ ⊨ ψ` with empty relation support; when `ψ` is
  valid (`⊤ ⊨ ψ`), `⊤` is one; and `malitz_interpolation` applies in both cases once `ψ` is
  universal.
* **A non-degenerate universal interpolant**: over a language with a shared binary relation `R`
  and side relations `P, Q`, the sentence `(∀ x y, R(x, y)) ∧ (∃ x y, P(x, y))` is not universal
  and entails the universal sentence `∀ x y, R(x, y) ∨ Q(x, y)`. Malitz interpolation produces a
  universal interpolant mentioning only `R`, which holds on `Unit` when every relation is full and
  fails on `Unit` when every relation is empty.
* **The consequent must be universal**: over `Language.graph`, the existential sentence
  `∃ x y, adj(x, y)` entails itself, yet no universal sentence lies between it and itself.
  Universal sentences descend to substructures, and the one-vertex graph embeds into the complete
  graph on `Bool`, which has an edge while the one-vertex graph has none.

The two worked examples are
`TauCeti.MalitzInterpolationExample.exists_isUniversal_interpolant` and
`TauCeti.MalitzInterpolationExample.not_exists_isUniversal_interpolant_hasEdge`.

## References

* J. Malitz, *Universal classes in infinitary languages*, Duke Mathematical Journal 36 (1969),
  621–630.
* M. Harrison-Trainor and M. Kretschmer, *Infinitary logic has no expressive efficiency over
  finitary logic*, Journal of Symbolic Logic 89 (2024), Theorem 4.5.
-/

public section

universe u v

namespace TauCeti

open FirstOrder FirstOrder.Language

/-! ### Degenerate interpolants -/

-- An unsatisfiable antecedent admits `⊥` as a universal relation-free interpolant, and
-- `malitz_interpolation` applies to every universal consequent.
example {L : Language.{u, v}} [L.IsRelational] {φ ψ : L.Sentenceω} (hψ : ψ.IsUniversal)
    (hφ : Sentenceω.Entails φ ⊥) :
    (⊥ : L.Sentenceω).IsUniversal ∧
      (⊥ : L.Sentenceω).relationsIn = ∅ ∧
      Sentenceω.Entails φ ⊥ ∧
      Sentenceω.Entails (⊥ : L.Sentenceω) ψ ∧
      ∃ θ : L.Sentenceω, θ.IsUniversal ∧
        θ.relationsIn ⊆ φ.relationsIn ∩ ψ.relationsIn ∧
          Sentenceω.Entails φ θ ∧ Sentenceω.Entails θ ψ := by
  have hbotψ : Sentenceω.Entails (⊥ : L.Sentenceω) ψ :=
    Sentenceω.entails_iff.2 fun _ _ _ hbot => False.elim (SentenceInf.realize_bot.1 hbot)
  exact ⟨BoundedFormulaInf.universalSigned_bot true, BoundedFormulaInf.relationsIn_bot, hφ,
    hbotψ, malitz_interpolation φ ψ hψ (hφ.trans hbotψ)⟩

-- A valid universal consequent admits `⊤` as a universal relation-free interpolant, and
-- `malitz_interpolation` applies to every antecedent.
example {L : Language.{u, v}} [L.IsRelational] {φ ψ : L.Sentenceω} (hψ : ψ.IsUniversal)
    (hvalid : Sentenceω.Entails ⊤ ψ) :
    (⊤ : L.Sentenceω).IsUniversal ∧
      (⊤ : L.Sentenceω).relationsIn = ∅ ∧
      Sentenceω.Entails φ ⊤ ∧
      Sentenceω.Entails ⊤ ψ ∧
      ∃ θ : L.Sentenceω, θ.IsUniversal ∧
        θ.relationsIn ⊆ φ.relationsIn ∩ ψ.relationsIn ∧
          Sentenceω.Entails φ θ ∧ Sentenceω.Entails θ ψ := by
  have hφtop : Sentenceω.Entails φ ⊤ :=
    Sentenceω.entails_iff.2 fun _ _ _ _ => by
      simp [SentenceInf.realize_def, FormulaInf.realize_def]
  exact ⟨BoundedFormulaInf.universalSigned_top true, BoundedFormulaInf.relationsIn_top, hφtop,
    hvalid, malitz_interpolation φ ψ hψ (hφtop.trans hvalid)⟩

/-! ### A non-degenerate universal interpolant -/

namespace MalitzInterpolationExample

/-- Three copies of the language of graphs, providing a shared binary relation and two side
relations. -/
abbrev ThreeGraph := Language.graph.sum (Language.graph.sum Language.graph)

/-- The binary relation shared by the antecedent and the consequent. -/
def sharedRel : ThreeGraph.Relations 2 := .inl Language.adj

/-- The binary relation occurring only in the antecedent. -/
def leftRel : ThreeGraph.Relations 2 := .inr (.inl Language.adj)

/-- The binary relation occurring only in the consequent. -/
def rightRel : ThreeGraph.Relations 2 := .inr (.inr Language.adj)

/-- The sentence `(∀ x y, R(x, y)) ∧ (∃ x y, P(x, y))` for the shared relation `R` and the left
relation `P`; it is not universal. -/
def fullAndLeftEdge : ThreeGraph.Sentenceω :=
  BoundedFormulaInf.all (BoundedFormulaInf.all (.rel sharedRel ![&0, &1])) ⊓
    BoundedFormulaInf.ex (BoundedFormulaInf.ex (.rel leftRel ![&0, &1]))

/-- The universal sentence `∀ x y, R(x, y) ∨ Q(x, y)` for the shared relation `R` and the right
relation `Q`. -/
def sharedOrRight : ThreeGraph.Sentenceω :=
  BoundedFormulaInf.all (BoundedFormulaInf.all
    (.rel sharedRel ![&0, &1] ⊔ .rel rightRel ![&0, &1]))

/-- The structure on `Unit` in which every relation holds (`full = true`) or none does. -/
abbrev unitStructure (full : Bool) : ThreeGraph.Structure Unit :=
  ⟨fun f => isEmptyElim f, fun _ _ => full⟩

@[simp]
private theorem relMap_unitStructure (full : Bool) {n : ℕ} (r : ThreeGraph.Relations n)
    (xs : Fin n → Unit) : (unitStructure full).RelMap r xs ↔ full = true :=
  Iff.rfl

private theorem isUniversal_sharedOrRight : sharedOrRight.IsUniversal := by
  simp [sharedOrRight, BoundedFormulaInf.IsUniversal]

private theorem entails_fullAndLeftEdge_sharedOrRight :
    Sentenceω.Entails fullAndLeftEdge sharedOrRight := by
  refine Sentenceω.entails_iff.2 fun M _ _ h => ?_
  simp only [fullAndLeftEdge, sharedOrRight, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_inf, BoundedFormulaInf.realize_sup, BoundedFormulaInf.realize_all,
    BoundedFormulaInf.realize_ex] at h ⊢
  exact fun x y => .inl (h.1 x y)

private theorem relationsIn_inter_subset :
    fullAndLeftEdge.relationsIn ∩ sharedOrRight.relationsIn ⊆ {⟨2, sharedRel⟩} := by
  rintro r ⟨hL, hR⟩
  have hL' : r = ⟨2, leftRel⟩ ∨ r = ⟨2, sharedRel⟩ := by simpa [fullAndLeftEdge] using hL
  have hR' : r = ⟨2, rightRel⟩ ∨ r = ⟨2, sharedRel⟩ := by simpa [sharedOrRight] using hR
  rcases hL' with rfl | rfl
  · -- `leftRel` has different constructors from `rightRel` and `sharedRel`, so `cases` refutes `h`.
    rcases hR' with h | h <;> cases h
  · exact Set.mem_singleton _

/-- Malitz interpolation of `fullAndLeftEdge ⊨ sharedOrRight` yields a universal interpolant that
mentions only the shared relation, holds on `Unit` when every relation is full, and fails on `Unit`
when every relation is empty. -/
theorem exists_isUniversal_interpolant :
    ∃ θ : ThreeGraph.Sentenceω, θ.IsUniversal ∧
      θ.relationsIn ⊆ {⟨2, sharedRel⟩} ∧
      Sentenceω.Entails fullAndLeftEdge θ ∧
      Sentenceω.Entails θ sharedOrRight ∧
      @SentenceInf.Realize _ ℕ θ Unit (unitStructure true) ∧
      ¬@SentenceInf.Realize _ ℕ θ Unit (unitStructure false) := by
  obtain ⟨θ, hθ, hrel, h₁, h₂⟩ := malitz_interpolation fullAndLeftEdge sharedOrRight
    isUniversal_sharedOrRight entails_fullAndLeftEdge_sharedOrRight
  refine ⟨θ, hθ, hrel.trans relationsIn_inter_subset, h₁, h₂, ?_, fun hθ => ?_⟩
  · let := unitStructure true
    refine Sentenceω.entails_iff.1 h₁ Unit ?_
    simp only [fullAndLeftEdge, SentenceInf.realize_def, FormulaInf.realize_def,
      BoundedFormulaInf.realize_inf, BoundedFormulaInf.realize_all, BoundedFormulaInf.realize_ex,
      BoundedFormulaInf.realize_rel, relMap_unitStructure]
    exact ⟨fun _ _ => trivial, (), (), trivial⟩
  · let := unitStructure false
    have h := Sentenceω.entails_iff.1 h₂ Unit hθ
    simp [sharedOrRight, SentenceInf.realize_def, FormulaInf.realize_def,
      BoundedFormulaInf.realize_sup, BoundedFormulaInf.realize_all,
      BoundedFormulaInf.realize_rel] at h

-- The antecedent is not universal, so it is not itself a Malitz interpolant.
example : ¬fullAndLeftEdge.IsUniversal := by
  simp [fullAndLeftEdge, BoundedFormulaInf.IsUniversal]

/-! ### The consequent must be universal -/

/-- The existential sentence `∃ x y, adj(x, y)` of the language of graphs: there is an edge. -/
def hasEdge : Language.graph.Sentenceω :=
  BoundedFormulaInf.ex (BoundedFormulaInf.ex (.rel Language.adj ![&0, &1]))

-- `G.structure` interprets `adj` at a pair as `G.Adj` of its entries, by definition.
private theorem relMap_adj_structure {V : Type*} (G : SimpleGraph V) (xs : Fin 2 → V) :
    G.structure.RelMap Language.adj xs ↔ G.Adj (xs 0) (xs 1) :=
  Iff.rfl

private theorem realize_hasEdge_iff {V : Type*} (G : SimpleGraph V) :
    @SentenceInf.Realize _ ℕ hasEdge V G.structure ↔ ∃ x y, G.Adj x y := by
  let := G.structure
  simp [hasEdge, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_ex, BoundedFormulaInf.realize_rel, relMap_adj_structure, Fin.snoc]

-- The edgeless graph on `Unit` embeds in the complete graph on `Bool`.
private def unitEmbedding :
    @Language.Embedding Language.graph Unit Bool (⊥ : SimpleGraph Unit).structure
      (⊤ : SimpleGraph Bool).structure :=
  letI := (⊥ : SimpleGraph Unit).structure
  letI := (⊤ : SimpleGraph Bool).structure
  { toFun := fun _ => false
    inj' := fun _ _ _ => rfl
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun
      | .adj, _ => by simp [relMap_adj_structure] }

/-- The sentence `∃ x y, adj(x, y)` entails itself and is not universal, and no universal sentence
lies between it and itself: the hypothesis of `malitz_interpolation` that the consequent is
universal cannot be dropped. -/
theorem not_exists_isUniversal_interpolant_hasEdge :
    Sentenceω.Entails hasEdge hasEdge ∧ ¬hasEdge.IsUniversal ∧
      ¬∃ θ : Language.graph.Sentenceω, θ.IsUniversal ∧
        Sentenceω.Entails hasEdge θ ∧ Sentenceω.Entails θ hasEdge := by
  refine ⟨.refl _, by simp [hasEdge, BoundedFormulaInf.IsUniversal], ?_⟩
  rintro ⟨θ, hθ, h₁, h₂⟩
  let := (⊤ : SimpleGraph Bool).structure
  let := (⊥ : SimpleGraph Unit).structure
  have hBool : SentenceInf.Realize θ Bool :=
    Sentenceω.entails_iff.1 h₁ Bool ((realize_hasEdge_iff _).2 ⟨false, true, by simp⟩)
  have hUnit : SentenceInf.Realize θ Unit :=
    hθ.realize_sentence_of_embedding unitEmbedding hBool
  obtain ⟨_, _, hxy⟩ := (realize_hasEdge_iff _).1 (Sentenceω.entails_iff.1 h₂ Unit hUnit)
  exact hxy

end MalitzInterpolationExample

end TauCeti
