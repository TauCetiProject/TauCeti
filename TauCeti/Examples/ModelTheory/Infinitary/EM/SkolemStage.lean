/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.EM.SkolemStage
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

-- Stage zero is exactly the supplied set: it does not contain the negation of its member.
example : (⟨1, leastFormula.not⟩ : Σ n, Language.order.BoundedFormulaω Empty n) ∉
    (skolemStage leastStage 0).formulas := by
  change _ ∉ ({⟨1, leastFormula⟩} : Set (Σ n, Language.order.BoundedFormulaω Empty n))
  simp [BoundedFormulaInf.not]

-- Stage one contains the negation of the image of the least-element formula.
example : (⟨1, ((skolemStage leastStage 0).toSucc.onBoundedFormulaInf leastFormula).not⟩ :
      Σ n, (skolemStage leastStage 1).language.BoundedFormulaω Empty n) ∈
    (skolemStage leastStage 1).formulas :=
  (negationClosed_skolemSuccFragment _).not_mem
    (onBoundedFormulaInf_mem_skolemStage_succ leastStage (k := 0) rfl)

-- Every stage has countably many function symbols and formulas.
example (k : ℕ) : Countable (Σ n, (skolemStage leastStage k).language.Functions n) ∧
    (skolemStage leastStage k).formulas.Countable :=
  countable_skolemStage leastStage (Set.countable_singleton _) k

-- Every stage has countably many relation symbols.
example (k : ℕ) : Countable (Σ n, (skolemStage leastStage k).language.Relations n) :=
  countable_relations_skolemStage leastStage k

end TauCeti.Examples.SkolemStage
