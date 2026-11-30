/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Infinitary.Subst.Closed
import Mathlib.ModelTheory.Order

/-!
# Regression examples: negation-substitution closures

* The body of a universal closure is recovered by component closure alone, in every fragment.
* In the negation-substitution closure of `S`, a generator can be negated and then relabelled.
* Over a language with countably many function symbols, a countable set has a countable
  negation-substitution closure.
-/

open FirstOrder FirstOrder.Language

-- The body of a member universal closure is a member of any fragment.
example {L : Language} (A : Fragment L) {n : ℕ} (φ : L.BoundedFormulaω Empty n)
    (h : (⟨0, φ.alls⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A :=
  A.mem_of_alls_mem h

-- A generator, negated and relabelled along any map of bound positions, is in the closure.
example {L : Language} {S : Set (Σ n, L.BoundedFormulaω Empty n)} {m k : ℕ}
    {φ : L.BoundedFormulaω Empty m} (hφ : (⟨m, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ S)
    (g : Fin m → Fin k) :
    (⟨k, φ.not.mapBound g⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Fragment.negationSubstClosure S :=
  (Fragment.substClosed_negationSubstClosure S).mapBound_mem g
    ((Fragment.negationClosed_negationSubstClosure S).not_mem
      (Fragment.subset_negationSubstClosure S hφ))

-- Over the language of orders, which has no function symbols, the closure of a single formula is
-- countable.
example (φ : Language.order.BoundedFormulaω Empty 2) :
    (SetLike.coe (Fragment.negationSubstClosure
      {(⟨2, φ⟩ : Σ n, Language.order.BoundedFormulaω Empty n)})).Countable :=
  Fragment.negationSubstClosure_countable (Set.countable_singleton _)
