/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.Functional.Coding
public import TauCeti.ModelTheory.Infinitary.GraphTranslation.Reconstruct

/-!
# Graph codes, the graph axioms and the reconstruction

The graph code of a functional configuration `F` is the code of the graph expansion of its decoded
structure (`TauCeti.FunctionalConfiguration.toStructure_graphCode`). This file compares the range
of the graph code, and the configuration read off a graph code, with the model-theoretic
description of the same objects by the graph axioms and the reconstruction of a structure from the
graphs of its functions.

* A code of the graph language is a graph code exactly when its decoded structure is a model of
  the graph axioms of all function symbols: totality and functionality of every graph relation.
  So the range of the graph code is the class of models of these axioms.
* On a nonempty carrier, decoding the functional configuration read off a graph code `c` (the
  inverse image of `c` under the graph code) gives the reconstruction
  `FirstOrder.Language.reconstructStructure` of the decoded structure of `c`: relations are read
  from the base relations and each function from its graph.
* Hence, on a graph code, the relational translation of an `L_{ω₁ω}` formula holds in the decoded
  structure exactly when the formula holds in the decoded functional configuration.

## Main results

* `TauCeti.FunctionalConfiguration.isGraphCode_iff_model_graphAxioms` and
  `TauCeti.FunctionalConfiguration.range_graphCode_eq_setOf_model_graphAxioms`: the graph codes
  are the codes whose decoded structure models the graph axioms of all function symbols.
* `TauCeti.FunctionalConfiguration.toStructure_ofGraphCode`: the decoded structure of the
  functional configuration read off a graph code is the reconstruction of the decoded structure of
  the code.
* `TauCeti.FunctionalConfiguration.realize_relationalize_iff_realize_ofGraphCode`: on a graph
  code, the relational translation of a formula holds exactly when the formula holds in the
  decoded functional configuration.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995, §16.C (function symbols
  coded by their graphs in the space of countable structures).
-/

public section

universe u v w

open FirstOrder FirstOrder.Language Set

namespace TauCeti.FunctionalConfiguration

variable {L : Language.{u, v}} {V : Type w}

/-- A code of the graph language is a graph code exactly when its decoded structure is a model of
the graph axioms of all function symbols. -/
theorem isGraphCode_iff_model_graphAxioms {c : RelationalConfiguration L.graphLanguage V} :
    IsGraphCode c ↔
      @Theoryω.Model _ (graphAxioms (univ : Set (Σ k, L.Functions k))) V c.toStructure := by
  let := c.toStructure
  rw [model_graphAxioms_iff, isGraphCode_iff]
  simp only [mem_univ, forall_const, Sigma.forall, RelationalConfiguration.toStructure_relMap]

/-- **The range of the graph code** is the class of codes whose decoded structure is a model of
the graph axioms of all function symbols. -/
theorem range_graphCode_eq_setOf_model_graphAxioms :
    range (graphCode (L := L) (V := V)) =
      {c | @Theoryω.Model _ (graphAxioms (univ : Set (Σ k, L.Functions k))) V c.toStructure} := by
  ext c
  rw [mem_range_graphCode_iff, isGraphCode_iff_model_graphAxioms, mem_ofPred_eq]

/-- **Decoding the inverse of the graph code is reconstruction.** On a nonempty carrier, the
decoded structure of the functional configuration read off a graph code `c` is the reconstruction
of the decoded structure of `c`: the base relations of `c` interpret the relation symbols, and the
graph relation of each function symbol, a total function by the graph axioms, interprets that
symbol. -/
theorem toStructure_ofGraphCode [Nonempty V]
    (c : {c : RelationalConfiguration L.graphLanguage V // IsGraphCode c}) :
    (ofGraphCode c).toStructure = @reconstructStructure L V c.val.toStructure _ := by
  let := c.val.toStructure
  ext k f xs
  · rw [toStructure_funMap, eq_comm, funMap_reconstructStructure_eq_iff
      (by simpa using isGraphCode_iff.1 c.property f xs)]
    simp
  · simp

/-- **Formulas on graph codes.** On a nonempty carrier, the relational translation of an
`L_{ω₁ω}` formula holds in the decoded structure of a graph code `c` exactly when the formula holds
in the decoded structure of the functional configuration read off `c`. -/
theorem realize_relationalize_iff_realize_ofGraphCode [Nonempty V]
    (c : {c : RelationalConfiguration L.graphLanguage V // IsGraphCode c}) {α : Type*} {n : ℕ}
    (φ : L.BoundedFormulaω α n) (v : α → V) (xs : Fin n → V) :
    @BoundedFormulaInf.Realize _ ℕ α V c.val.toStructure n φ.relationalize v xs ↔
      @BoundedFormulaInf.Realize L ℕ α V (ofGraphCode c).toStructure n φ v xs := by
  let := c.val.toStructure
  rw [toStructure_ofGraphCode]
  exact BoundedFormulaInf.realize_relationalize_reconstructStructure φ
    (isGraphCode_iff_model_graphAxioms.1 c.property) (subset_univ _) v xs

end TauCeti.FunctionalConfiguration
