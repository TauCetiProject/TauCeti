/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.ModelTheory.RelationalConfiguration.AnalyticPC
public import TauCeti.ModelTheory.Counting.OneElement
public import TauCeti.ModelTheory.Counting.Vaught
import Mathlib.Analysis.Real.Cardinality

/-!
# More than continuum many one-element models

In the language `TauCeti.AnalyticPCExample.realPredicates` of unary predicates `P_r`, one for each
real number `r`, the sentence `TauCeti.oneElementSentence` asserting that there is exactly one
element has `2 ^ 𝔠` countable models up to isomorphism: a model on `Fin 1` is a truth value for
each predicate, and on a one-element carrier isomorphism is equality.

So the bound `TauCeti.countableModelCount_le_continuum` fails without countably many relation
symbols, and so does the implication `TauCeti.HasVaughtDichotomy.cardinal`. The sentence has
perfectly many countable models, witnessed on `Fin 1`, so it satisfies the perfect-set form
`TauCeti.HasVaughtDichotomy` of Vaught's dichotomy, but its count is neither at most `ℵ₀` nor
`𝔠`, so it fails the cardinal form `TauCeti.HasVaughtCount`.
-/

public section

open FirstOrder FirstOrder.Language Cardinal

namespace TauCeti.RealPredicateCounting

open AnalyticPCExample

/-- The relation symbols of `realPredicates` are the reals, all of arity one. -/
def relationsEquiv : (Σ n, realPredicates.Relations n) ≃ ℝ where
  toFun
    | ⟨0, R⟩ => nomatch R
    | ⟨1, r⟩ => r
    | ⟨_ + 2, R⟩ => nomatch R
  invFun r := ⟨1, r⟩
  left_inv
    | ⟨0, R⟩ => nomatch R
    | ⟨1, _⟩ => rfl
    | ⟨_ + 2, R⟩ => nomatch R
  right_inv _ := rfl

/-- The one-element sentence of `realPredicates` has `2 ^ 𝔠` countable models, all with one
element. -/
theorem countableModelCount_oneElementSentence :
    countableModelCount (oneElementSentence realPredicates) = 2 ^ 𝔠 := by
  rw [TauCeti.countableModelCount_oneElementSentence, mk_congr relationsEquiv, mk_real]

/-- The one-element sentence of `realPredicates` has more than continuum many countable models:
the bound `TauCeti.countableModelCount_le_continuum` needs countably many relation symbols. -/
theorem continuum_lt_countableModelCount_oneElementSentence :
    𝔠 < countableModelCount (oneElementSentence realPredicates) :=
  countableModelCount_oneElementSentence ▸ cantor 𝔠

/-- The one-element sentence of `realPredicates` satisfies the perfect-set form of Vaught's
dichotomy, through its perfect set of one-element models. -/
theorem hasVaughtDichotomy_oneElementSentence :
    HasVaughtDichotomy (oneElementSentence realPredicates) :=
  hasVaughtDichotomy_iff.2 <| .inr <| hasPerfectlyManyCountableModels_oneElementSentence_iff.2 <|
    .of_injective _ relationsEquiv.symm.injective

/-- The one-element sentence of `realPredicates` fails the cardinal form of Vaught's dichotomy, so
`TauCeti.HasVaughtDichotomy` does not imply `TauCeti.HasVaughtCount` without countably many
relation symbols. -/
theorem not_hasVaughtCount_oneElementSentence :
    ¬ HasVaughtCount (oneElementSentence realPredicates) := by
  rw [hasVaughtCount_iff, not_or, not_le]
  exact ⟨aleph0_lt_continuum.trans continuum_lt_countableModelCount_oneElementSentence,
    continuum_lt_countableModelCount_oneElementSentence.ne'⟩

end TauCeti.RealPredicateCounting
