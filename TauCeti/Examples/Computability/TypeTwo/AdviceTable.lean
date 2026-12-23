/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.AdviceTable
import TauCeti.Computability.TypeTwo.Interpreter

/-!
# Regression examples: the advice table

For a constant map at a stream `a`, the empty prefix already determines every output coordinate,
so the entry at the empty prefix is `a n + 1`. Hence the table computes `a`, and it is not
computable when `a` is not. For the map
`x ↦ (n ↦ x 0)`, the empty prefix does not determine the output, so the entry there is `0`, while
the prefix of length `1` does, with entry `x 0 + 1`.
-/

public section

open TauCeti.TypeTwo

namespace TauCeti.Examples.TypeTwo

-- For a constant map, the empty prefix determines the output: the entry is `a n + 1`.
example (a x : ℕ → ℕ) (n : ℕ) :
    adviceTable (fun _ => a) (Nat.pair n (prefixCode x 0)) = a n + 1 := by
  rw [adviceTable_pair_prefixCode, ite_eq_left fun _ _ => rfl]

-- So the advice table of the constant map at a noncomputable stream is not computable.
example {a : ℕ → ℕ} (ha : ¬ Computable a) : ¬ Computable (adviceTable fun _ => a) := fun h =>
  ha <| (turingReducible_adviceTable (F := fun _ => a) continuous_const
    (Computable.const 0).partrec.turingReducible).partrec_of_oracle fun _ hg =>
      Set.mem_singleton_iff.1 hg ▸ h

-- For `x ↦ (n ↦ x 0)`, the empty prefix does not determine the output.
example (x : ℕ → ℕ) (n : ℕ) :
    adviceTable (fun y _ => y 0) (Nat.pair n (prefixCode x 0)) = 0 := by
  rw [adviceTable_pair_prefixCode, ite_eq_right]
  intro h
  have := h (fun _ => x 0 + 1) (PiNat.mem_cylinder_iff.2 fun i hi => absurd hi (Nat.not_lt_zero i))
  omega

-- The prefix of length `1` does, with entry `x 0 + 1`.
example (x : ℕ → ℕ) (n : ℕ) :
    adviceTable (fun y _ => y 0) (Nat.pair n (prefixCode x 1)) = x 0 + 1 := by
  rw [adviceTable_pair_prefixCode,
    ite_eq_left fun y hy => PiNat.mem_cylinder_iff.1 hy 0 Nat.one_pos]

end TauCeti.Examples.TypeTwo
