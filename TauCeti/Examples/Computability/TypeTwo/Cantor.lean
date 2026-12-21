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

By the characterization, the map `x ↦ (n ↦ x (f n))` is computable relative to some advice for
every `f : ℕ → ℕ`, computable or not, and the zero test, `false` everywhere at the zero stream and
`true` everywhere elsewhere, is computable relative to no advice.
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

-- Reindexing by any `f`, computable or not, is computable relative to some advice.
example (f : ℕ → ℕ) : ∃ p, CantorComputableIn p fun x n => x (f n) :=
  continuous_iff_exists_cantorComputableIn.1 <| continuous_pi fun n => continuous_apply (f n)

-- The zero test is computable relative to no advice: every cylinder around the zero stream
-- contains a nonzero stream.
open Classical in
example (p : ℕ → ℕ) :
    ¬ CantorComputableIn p fun x _ => if x = fun _ => false then false else true := by
  intro hp
  obtain ⟨μ, -, hμ⟩ := hp.exists_modulus
  have := hμ (fun _ => false) (fun i => decide (μ 0 ≤ i)) 0 fun i hi => by simp [not_le.2 hi]
  have hne : (fun i => decide (μ 0 ≤ i)) ≠ fun _ => false := fun h => by
    simpa using congrFun h (μ 0)
  simp [hne] at this
