/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Infinitary.NegationClosed

/-!
# Regression examples: negation-closed fragments of `L_{ω₁ω}`

These examples exercise negation closure from a downstream module, through public statements only:

* the negation closure of the empty fragment is the empty fragment: no `⊥` is added at an arity
  without a member;
* over an arbitrary language, with no countability assumption on its symbols, the negation closure
  of the fragment of a single sentence is countable and contains its double negation.
-/

universe u v

open FirstOrder FirstOrder.Language

-- The empty fragment is its own negation closure.
example {L : Language.{u, v}} : Fragment.negationClosure (⊥ : Fragment L) = ⊥ :=
  Fragment.negationClosure_bot

-- Over any language, the negation closure of one sentence is countable and contains `¬¬φ`.
example {L : Language.{u, v}} (φ : L.Sentenceω) :
    ((Fragment.negationClosure (Fragment.ofSentence φ) : Fragment L) :
        Set (Σ n, L.BoundedFormulaω Empty n)).Countable ∧
      (⟨0, φ.not.not⟩ : Σ n, L.BoundedFormulaω Empty n) ∈
        Fragment.negationClosure (Fragment.ofSentence φ) := by
  have h := Fragment.negationClosed_negationClosure (Fragment.ofSentence φ)
  exact ⟨Fragment.negationClosure_countable (Fragment.ofSentence_countable φ),
    h.not_mem (h.not_mem (Fragment.negationClosure.le_closure _ (Fragment.mem_ofSentence φ)))⟩
