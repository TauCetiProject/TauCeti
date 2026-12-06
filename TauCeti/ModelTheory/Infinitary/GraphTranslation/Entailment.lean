/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.GraphTranslation.BackTranslate
public import TauCeti.ModelTheory.Infinitary.GraphTranslation.Reconstruct
public import TauCeti.ModelTheory.Infinitary.Satisfiability

/-!
# Transfer of entailment through the graph translation

The graph translation `BoundedFormulaInf.relationalize` sends `L_{ω₁ω}` sentences of a language
`L` to sentences of the relational graph language `L.graphLanguage`. Together with the graph
axioms `FirstOrder.Language.graphAxioms`, whose countable conjunction says that the graph
relations of the given function symbols are graphs of functions, it transfers entailment:
`φ ⊨ ψ` holds exactly when the graph axioms of the function symbols of `φ` together with the
translation of `φ` entail that the graph axioms of the function symbols of `ψ` imply the
translation of `ψ` (`Sentenceω.entails_iff_graphTranslation`). The forward direction reads an
`L`-structure off a model of the graph axioms (`reconstructStructure`); the backward direction
uses the graph expansion of an `L`-structure.

The graph language is relational, so this is how entailments between sentences of an arbitrary
language reach theorems proved for relational languages, such as interpolation theorems.
Conversely, entailments to or from a graph-language sentence return to `L` along
`BoundedFormulaInf.backTranslate`
(`Sentenceω.entails_backTranslate_of_graphAxioms_inf_relationalize`,
`Sentenceω.backTranslate_entails_of_graphAxioms_imp_relationalize`).

## Main results

* `FirstOrder.Language.Sentenceω.entails_iff_graphTranslation`: entailment between sentences of
  `L` is entailment between their translations, relative to the graph axioms.
* `FirstOrder.Language.Sentenceω.entails_backTranslate_of_graphAxioms_inf_relationalize` and
  `FirstOrder.Language.Sentenceω.backTranslate_entails_of_graphAxioms_imp_relationalize`:
  entailments in the graph language between a translation and another sentence return to `L`
  along back-translation.

## References

* The transfer of entailment follows `entails_graphTranslation` of
  `cameronfreer/infinitary-logic` at commit `518a366cba97b1ae8c4dc64a297a396939bc3e0b`, in
  `InfinitaryLogic/Methods/Interpolation/CraigArbitrary.lean`. Divergences from that source:
  languages and structures live in arbitrary universes, the graph axioms are the countable
  conjunction of the theory `graphAxioms`, and the transfer is stated as an equivalence.
-/

public section

universe u v

namespace FirstOrder

namespace Language

open BoundedFormulaInf

variable {L : Language.{u, v}}

/-- **Entailment through the graph translation**: a sentence `φ` of `L` entails `ψ` exactly when,
in the graph language, the graph axioms of the function symbols of `φ` together with the
translation of `φ` entail that the graph axioms of the function symbols of `ψ` imply the
translation of `ψ`. -/
theorem Sentenceω.entails_iff_graphTranslation {φ ψ : L.Sentenceω}
    {hφ : (graphAxioms φ.functionsIn).Countable} {hψ : (graphAxioms ψ.functionsIn).Countable} :
    φ.Entails ψ ↔
      Sentenceω.Entails ((graphAxioms φ.functionsIn).conjunction hφ ⊓ φ.relationalize)
        (((graphAxioms ψ.functionsIn).conjunction hψ).imp ψ.relationalize) := by
  simp only [Sentenceω.entails_iff, SentenceInf.realize_inf, SentenceInf.realize_imp,
    Theoryω.realize_conjunction_iff]
  constructor
  · rintro h N _ _ ⟨hAφ, hφN⟩ hAψ
    have hA : (graphAxioms (φ.functionsIn ∪ ψ.functionsIn)).Model N := by
      rw [graphAxioms_union]
      exact Theoryω.model_union_iff.2 ⟨hAφ, hAψ⟩
    let := reconstructStructure L N
    rw [SentenceInf.realize_def, FormulaInf.realize_def,
      realize_relationalize_reconstructStructure φ hA Set.subset_union_left] at hφN
    rw [SentenceInf.realize_def, FormulaInf.realize_def,
      realize_relationalize_reconstructStructure ψ hA Set.subset_union_right]
    have hψN := h N (by rwa [SentenceInf.realize_def, FormulaInf.realize_def])
    rwa [SentenceInf.realize_def, FormulaInf.realize_def] at hψN
  · intro h M _ _ hφM
    let := graphExpansion L M
    have hψM := h M ⟨model_graphAxioms_graphExpansion L M _, by
      simpa only [SentenceInf.realize_def, FormulaInf.realize_def, realize_relationalize]
        using hφM⟩ (model_graphAxioms_graphExpansion L M _)
    simpa only [SentenceInf.realize_def, FormulaInf.realize_def, realize_relationalize] using hψM

/-- **Left entailment transfer along back-translation**: if the countable conjunction of
`graphAxioms F` together with `φ.relationalize` entails `θ` in `L.graphLanguage`, then `φ` entails
`θ.backTranslate` in `L`. -/
theorem Sentenceω.entails_backTranslate_of_graphAxioms_inf_relationalize
    {F : Set (Σ n, L.Functions n)} {hF : (graphAxioms F).Countable}
    {φ : L.Sentenceω} {θ : L.graphLanguage.Sentenceω}
    (h : Sentenceω.Entails ((graphAxioms F).conjunction hF ⊓ φ.relationalize) θ) :
    Sentenceω.Entails φ θ.backTranslate := by
  refine Sentenceω.entails_iff.2 fun M _ _ hφM => ?_
  let := graphExpansion L M
  have hA : SentenceInf.Realize ((graphAxioms F).conjunction hF) M :=
    (Theoryω.realize_conjunction_iff hF).2 (model_graphAxioms_graphExpansion L M F)
  have hθM := Sentenceω.entails_iff.1 h M (SentenceInf.realize_inf.2 ⟨hA, by
    simpa only [SentenceInf.realize_def, FormulaInf.realize_def, realize_relationalize]
      using hφM⟩)
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def, realize_backTranslate] using hθM

/-- **Right entailment transfer along back-translation**: if `θ` entails in `L.graphLanguage` that
the countable conjunction of `graphAxioms F` implies `ψ.relationalize`, then `θ.backTranslate`
entails `ψ` in `L`. -/
theorem Sentenceω.backTranslate_entails_of_graphAxioms_imp_relationalize
    {F : Set (Σ n, L.Functions n)} {hF : (graphAxioms F).Countable}
    {ψ : L.Sentenceω} {θ : L.graphLanguage.Sentenceω}
    (h : Sentenceω.Entails θ (((graphAxioms F).conjunction hF).imp ψ.relationalize)) :
    Sentenceω.Entails θ.backTranslate ψ := by
  refine Sentenceω.entails_iff.2 fun M _ _ hθM => ?_
  let := graphExpansion L M
  have hA : SentenceInf.Realize ((graphAxioms F).conjunction hF) M :=
    (Theoryω.realize_conjunction_iff hF).2 (model_graphAxioms_graphExpansion L M F)
  have hψM := SentenceInf.realize_imp.1 (Sentenceω.entails_iff.1 h M (by
    simpa only [SentenceInf.realize_def, FormulaInf.realize_def, realize_backTranslate]
      using hθM)) hA
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def, realize_relationalize] using hψM

end Language

end FirstOrder
