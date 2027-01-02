/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.ModelTheory.Infinitary.EM.SkolemTower.Stage
public import TauCeti.ModelTheory.Infinitary.EM.SkolemTower.Union

/-!
# Regression examples: the union language of the Skolem tower

Start the tower from the language of orders with the least-element formula alone. Its union
language is countable, and the Skolem constant for a least element, adjoined at stage one, has the
same image from stage one as from stage two, and is not a symbol of stage zero.
-/

public section

open FirstOrder FirstOrder.Language

namespace TauCeti.Examples.SkolemStage

/-- The Skolem constant of the least-element formula. -/
abbrev leastConstant : (skolemLanguage (leastStage.tower 0).formulas).Functions 0 :=
  ⟨leastFormula, Set.mem_singleton _⟩

-- The union language has countably many function and relation symbols.
example : Countable (Σ n, leastStage.unionLanguage.Functions n) ∧
    Countable (Σ n, leastStage.unionLanguage.Relations n) :=
  ⟨leastStage.countable_functions_unionLanguage (Set.countable_singleton _), inferInstance⟩

-- From stage one, the Skolem constant goes to the symbol with stage index `0`.
example : (leastStage.toUnion 1).onFunction (Sum.inr leastConstant) =
    (Sum.inr ⟨0, leastConstant⟩ : leastStage.unionLanguage.Functions 0) :=
  leastStage.toUnion_succ_onFunction_inr leastConstant

-- From stage two, it goes to the same symbol.
example : (leastStage.toUnion 2).onFunction
      ((leastStage.tower 1).toSucc.onFunction (Sum.inr leastConstant)) =
    (Sum.inr ⟨0, leastConstant⟩ : leastStage.unionLanguage.Functions 0) :=
  (leastStage.toUnion_succ_onFunction_toSucc (k := 1) _).trans
    (leastStage.toUnion_succ_onFunction_inr leastConstant)

-- The Skolem constant is not a symbol of stage zero.
example : ¬ ∃ f, (leastStage.toUnion 0).onFunction f =
    (Sum.inr ⟨0, leastConstant⟩ : leastStage.unionLanguage.Functions 0) :=
  fun ⟨f, h⟩ => Sum.inl_ne_inr ((leastStage.toUnion_zero_onFunction f).symm.trans h)

end TauCeti.Examples.SkolemStage
