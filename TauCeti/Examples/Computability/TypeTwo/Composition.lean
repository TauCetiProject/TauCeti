/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.TypeTwo.Composition
import TauCeti.Examples.Computability.TypeTwo.Computable

/-!
# Regression examples: composition with joined advice

With the identity as both maps, and for both the program that reads the input at the odd address
`2 n + 1`, the composite program computes the identity relative to `join p q`. Composing the
constant map at `a`, computed relative to `a`, with the constant map at `b`, computed relative to
`b`, gives the constant map at `b`, the outer map's constant, relative to `join a b`.
-/

open TauCeti.Oracle.Single TauCeti.TypeTwo

-- The composite of two copies of the identity program computes the identity relative to `join p q`.
example : ∃ c : Code → Code → Code, ∃ e : Code, ∀ p q : ℕ → ℕ,
    ComputesIn (join p q) (c e e) fun x => x := by
  obtain ⟨c, -, hc⟩ := exists_compose
  obtain ⟨e, he⟩ := exists_forall_computesIn_id
  exact ⟨c, e, fun p q => hc p q e e _ _ (he p) (he q)⟩

-- Composing the constants at `a` and at `b` gives the outer constant `b`, relative to `join a b`.
example (a b : ℕ → ℕ) : Type2ComputableIn (join a b) fun _ => b := by
  obtain ⟨e, he⟩ := TauCeti.Examples.TypeTwo.exists_forall_computesIn_const
  exact (type2ComputableIn_iff.2 ⟨e, he a⟩).comp (type2ComputableIn_iff.2 ⟨e, he b⟩)
