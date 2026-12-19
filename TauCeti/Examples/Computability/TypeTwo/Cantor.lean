/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.TypeTwo.Cantor
import TauCeti.Computability.TypeTwo.Computable

/-!
# Regression examples: the uniform modulus on Cantor space

The identity of Cantor space is computable relative to every advice, by the program that reads the
input at the odd address `2 n + 1`. Its uniform modulus satisfies `n < μ n`: the `n`-th output is
the `n`-th input bit, so it is not determined by the input below `n`.

The contrast on Baire space, where `x ↦ (n ↦ x (x 0))` has no prefix length serving every input,
is a regression example in `TauCeti/Examples/Computability/TypeTwo/Basic.lean`.
-/

open TauCeti.TypeTwo

-- The identity of Cantor space has a modulus recursive in any advice, and it exceeds `n` at `n`.
example (p : ℕ → ℕ) :
    ∃ μ : ℕ → ℕ, Nat.RecursiveIn {(p : ℕ →. ℕ)} (μ : ℕ →. ℕ) ∧ ∀ n, n < μ n := by
  obtain ⟨e, he⟩ := exists_forall_computesIn_id
  have hF : CantorComputableIn p fun x => x := cantorComputableIn_iff.2
    ⟨e, fun x n => by rw [computesIn_iff.1 (he p) (toBaire x) n, toBaire_apply]⟩
  obtain ⟨μ, hμ, hmod⟩ := hF.exists_modulus
  refine ⟨μ, hμ, fun n => not_le.1 fun h => ?_⟩
  -- the zero stream and the indicator of `n` agree below `μ n ≤ n` but differ at `n`
  have := hmod (fun _ => false) (fun i => decide (i = n)) n fun i hi => by
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    omega
  simp at this
