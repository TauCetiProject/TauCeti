/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.EM.SkolemTower.Stage
public import TauCeti.ModelTheory.Order

/-!
# Regression examples: the finite stages of the Skolem tower

Over the language of orders, start from the single least-element formula `ψ(x₀) = ∀y (x₀ ≤ y)`.
Stage zero is exactly `{ψ}`: it is not closed under negation. Stage one is a successor family, so
it contains the negation of the image of `ψ`. Every stage has countably many function symbols,
relation symbols and formulas.
-/

public section

open FirstOrder FirstOrder.Language

namespace TauCeti.Examples.SkolemStage

/-- The least-element formula `∀y (x₀ ≤ y)` of the language of orders. -/
abbrev leastFormula : Language.order.BoundedFormulaω Empty 1 :=
  (((Term.var (Sum.inr 0)).le (Term.var (Sum.inr 1)) :
    Language.order.BoundedFormula Empty 2).all).toInf

/-- Stage zero: the language of orders with the least-element formula alone. -/
abbrev leastStage : SkolemStage.{0, 0} :=
  ⟨Language.order, {⟨1, leastFormula⟩}⟩

-- Stage zero is exactly the supplied set: it does not contain the negation of its member. The
-- simp lemma `tower_zero` cannot rewrite the goal, because the type of the formulas depends on the
-- stage, so the goal is restated by the definitional equality of stage zero.
example : (⟨1, leastFormula.not⟩ : Σ n, Language.order.BoundedFormulaω Empty n) ∉
    (leastStage.tower 0).formulas := by
  change _ ∉ ({⟨1, leastFormula⟩} : Set (Σ n, Language.order.BoundedFormulaω Empty n))
  simp [BoundedFormulaInf.not]

-- Stage one contains the negation of the image of the least-element formula. Stage zero is
-- `leastStage` by definition, so its formulas are the singleton `{⟨1, leastFormula⟩}`.
example : (⟨1, ((leastStage.tower 0).toSucc.onBoundedFormulaInf leastFormula).not⟩ :
      Σ n, (leastStage.tower 1).language.BoundedFormulaω Empty n) ∈
    (leastStage.tower 1).formulas :=
  (negationClosed_skolemSuccFragment _).not_mem
    (SkolemStage.onBoundedFormulaInf_mem_succ_formulas (s := leastStage.tower 0)
      (Set.mem_singleton _))

-- Every stage has countably many function symbols and formulas.
example (k : ℕ) : Countable (Σ n, (leastStage.tower k).language.Functions n) ∧
    (leastStage.tower k).formulas.Countable :=
  leastStage.countable_functions_and_formulas_tower (Set.countable_singleton _) k

-- Every stage has countably many relation symbols.
example (k : ℕ) : Countable (Σ n, (leastStage.tower k).language.Relations n) :=
  leastStage.countable_relations_tower k

end TauCeti.Examples.SkolemStage
