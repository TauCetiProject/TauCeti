/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.TypeTwo.Composition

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
  -- the constant map at `a` is computable relative to `a`, by the program that queries `2 n`
  have hconst (a : ℕ → ℕ) : Type2ComputableIn a fun _ => a := by
    obtain ⟨c, hc⟩ := Code.exists_code_of_computable (g := fun z => 2 * z)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
    refine type2ComputableIn_iff.2 ⟨.comp .oracle c, computesIn_iff.2 fun x n => ?_⟩
    rw [Code.eval_comp, hc]
    exact (Part.bind_some _ _).trans (by rw [Code.eval_oracle, PFun.coe_val, join_two_mul])
  exact (hconst a).comp (hconst b)
