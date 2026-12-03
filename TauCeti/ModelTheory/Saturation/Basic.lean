/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Types
public import TauCeti.ModelTheory.LanguageMap

/-!
# Saturation of first-order structures

`FirstOrder.Language.IsSaturated` requires realization of Mathlib complete one-types over
small sets of parameters. It is monotone toward smaller cardinal bounds and invariant under
equivalence of structures.
-/

public section

namespace FirstOrder.Language

universe w

/-- An `L`-structure is `κ`-saturated if every complete one-type over a parameter set of
cardinality less than `κ` is realized. The parameter set is presented by an embedding `a`,
and types are taken over the complete theory in the language naming the parameters.
For `A : Set M` in the indexing universe, the parameter embedding can be the subtype inclusion. -/
structure IsSaturated (L : Language) (κ : Cardinal.{w}) (M : Type*) [L.Structure M] : Prop where
  /-- Every complete type with one free variable over the parameters named by `a` has a
  realization in `M` if there are fewer than `κ` parameters. -/
  realize {ι : Type w} (a : ι ↪ M) (ha : Cardinal.mk ι < κ) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∀ p : (L[[ι]].completeTheory M).CompleteType Unit,
      ∃ x : M, ∀ φ : L[[ι]].Formula Unit, Formula.equivSentence φ ∈ p →
        φ.Realize (fun _ => x)

namespace IsSaturated

variable {L : Language} {κ κ' : Cardinal.{w}} {M N : Type*} [L.Structure M] [L.Structure N]

/-- A `κ`-saturated structure is saturated at any smaller cardinal bound. -/
theorem mono (h : L.IsSaturated κ M) (hκ : κ' ≤ κ) : L.IsSaturated κ' M :=
  ⟨fun a ha => h.realize a (ha.trans_le hκ)⟩

/-- Saturation at `κ` is preserved by an equivalence of `L`-structures. -/
theorem of_equiv (h : L.IsSaturated κ M) (e : M ≃[L] N) : L.IsSaturated κ N := by
  constructor
  intro ι a ha
  let b : ι ↪ M := a.trans e.symm.toEquiv.toEmbedding
  let : (constantsOn ι).Structure N := constantsOn.structure a
  let : (constantsOn ι).Structure M := constantsOn.structure b
  let E : N ≃[L[[ι]]] M := e.symm.liftConstants a
  have hTheory : L[[ι]].completeTheory N = L[[ι]].completeTheory M :=
    (StrongHomClass.elementarilyEquivalent E).completeTheory_eq
  have hRealize (p : (L[[ι]].completeTheory N).CompleteType Unit) :
      ∃ x : M, ∀ φ : L[[ι]].Formula Unit, Formula.equivSentence φ ∈ p →
        φ.Realize (fun _ => x) := by
    revert p
    rw [hTheory]
    exact h.realize b ha
  intro p
  obtain ⟨x, hx⟩ := hRealize p
  have hEx : E (e x) = x :=
    (Equiv.liftConstants_apply e.symm a (e x)).trans (e.symm_apply_apply x)
  have hv : (E ∘ fun _ : Unit => e x) = fun _ => x := funext fun _ => hEx
  refine ⟨e x, fun φ hφ => (StrongHomClass.realize_formula E φ).1 ?_⟩
  rw [hv]
  exact hx φ hφ

end IsSaturated

end FirstOrder.Language
