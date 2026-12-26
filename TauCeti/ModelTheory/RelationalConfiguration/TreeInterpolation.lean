/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.AnalyticPC
import TauCeti.ModelTheory.Interpolation.Craig

/-!
# Interpolation between tree presentations of analytic classes

The sentence `pcSentence T` describes both a structure and witnesses for a branch through
`T`. Which consequences can be expressed without the witness symbols? By
`pcSentence_entails_iff`, they are exactly the sentences true on the projection of the tree,
even when that projection is not closed under isomorphism.

Two such presentations can use different enumerations of the same structure. Thus the
obstruction to separating them in the original language is an isomorphic pair across the
projections (`exists_interpolant_pcSentence_iff`). For trees representing an invariant Borel
class and its complement, every such interpolant defines the original class.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, Math 512 notes, Fall 2013, Lemma 4.24
  and Theorem 4.26. Here the numeral axiom of the relational witness language supplies an
  enumeration of every model, so disjointness holds directly in every universe.
-/

public section

open FirstOrder FirstOrder.Language Descriptive Descriptive.Tree Set
open scoped Pointwise

namespace TauCeti.RelationalConfiguration

variable {L : Language} [L.IsRelational] [∀ n, Countable (L.Relations n)]
  {A B : Set (RelationalConfiguration L ℕ)} {T U : tree (Bool × ℕ)}

/-- A tree sentence entails the translation of a sentence in the original language exactly
when every code in the tree projection satisfies that sentence. -/
theorem pcSentence_entails_iff
    (hT : A = {c | ∃ g : ℕ → ℕ, (fun n => (queryCode c n, g n)) ∈ body T})
    {θ : L.Sentenceω} :
    Sentenceω.Entails (pcSentence T) (LHom.sumInl.onBoundedFormulaInf θ) ↔ A ⊆ modelsOf θ := by
  constructor
  · intro h c hc
    have hpc : c ∈ ⋃ σ : Equiv.Perm ℕ, σ • A :=
      mem_iUnion.2 ⟨1, by simpa using hc⟩
    rw [iUnion_smul_eq_setOf_pcMem_pcSentence hT, mem_ofPred_eq] at hpc
    let := c.toStructure
    exact mem_modelsOf.2 (hpc.realize_of_entails h)
  · refine fun h => Sentenceω.entails_iff.2 fun M _ _ hM => ?_
    let : L.Structure M := (LHom.sumInl : L →ᴸ L.sum pcWitnessLanguage).reduct M
    obtain ⟨e, he⟩ := pcMem_pcSentence_iff.1 (LHom.pcMem_of_isExpansionOn hM)
    have heA : e.encodeVia (L := L) ∈ A := by rwa [hT]
    exact (LHom.sumInl.realize_sentenceInf_onBoundedFormulaInf θ).2
      ((e.realize_encodeVia θ).1 (mem_modelsOf.1 (h heA)))

/-- If no code in one projection is isomorphic to a code in the other, no structure has
expansions satisfying both tree sentences, even with independently chosen witnesses. -/
theorem not_pcMem_pcSentence_of_forall_not_isoSetoid
    (hT : A = {c | ∃ g : ℕ → ℕ, (fun n => (queryCode c n, g n)) ∈ body T})
    (hU : B = {c | ∃ g : ℕ → ℕ, (fun n => (queryCode c n, g n)) ∈ body U})
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ isoSetoid L ℕ a b)
    {M : Type*} [L.Structure M]
    (hM : (LHom.sumInl : L →ᴸ L.sum pcWitnessLanguage).PCMem (pcSentence T) M) :
    ¬ (LHom.sumInl : L →ᴸ L.sum pcWitnessLanguage).PCMem (pcSentence U) M := by
  intro hM'
  obtain ⟨e, he⟩ := pcMem_pcSentence_iff.1 hM
  obtain ⟨f, hf⟩ := pcMem_pcSentence_iff.1 hM'
  rw [hT, hU] at hAB
  exact hAB _ he _ hf ((Equiv.isoSetoid_encodeVia_iff e f).2 ⟨Language.Equiv.refl L M⟩)

/-- Two tree sentences admit a separating sentence using only the original symbols if and
only if their projections have no isomorphic pair. Mere disjointness of projections is
insufficient because each expansion can choose its own enumeration. -/
theorem exists_interpolant_pcSentence_iff
    (hT : A = {c | ∃ g : ℕ → ℕ, (fun n => (queryCode c n, g n)) ∈ body T})
    (hU : B = {c | ∃ g : ℕ → ℕ, (fun n => (queryCode c n, g n)) ∈ body U}) :
    (∃ θ : L.Sentenceω,
      Sentenceω.Entails (pcSentence T) (LHom.sumInl.onBoundedFormulaInf θ) ∧
      Sentenceω.Entails (pcSentence U) (LHom.sumInl.onBoundedFormulaInf θ).not) ↔
      ∀ a ∈ A, ∀ b ∈ B, ¬ isoSetoid L ℕ a b := by
  constructor
  · rintro ⟨θ, hθ, hnot⟩ a ha b hb hab
    rw [← LHom.onBoundedFormulaInf_not, pcSentence_entails_iff hU, modelsOf_not] at hnot
    have haθ := (pcSentence_entails_iff hT).1 hθ ha
    exact hnot hb (((isomorphismInvariant_modelsOf θ).mem_iff hab).1 haθ)
  · intro hAB
    exact pcSeparation_entails (pcSentence T) (pcSentence U) fun (_ : Type) _ _ _ =>
      not_pcMem_pcSentence_of_forall_not_isoSetoid hT hU hAB

end TauCeti.RelationalConfiguration
