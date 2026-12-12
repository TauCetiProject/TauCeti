/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.SingleOracle.FiniteUse

/-!
# Regression examples: finite use on total oracles

The program `comp oracle oracle` computes `O (O n)`. At every oracle its value on input `0` is
determined by a finite prefix of the oracle, but by no single prefix length for every oracle: the
use, `O 0 + 1`, depends on the oracle.
-/

open TauCeti.Oracle.Single

-- The program `comp oracle oracle` computes `O (O n)`.
example (O : ℕ → ℕ) (n : ℕ) :
    Code.eval (O : ℕ →. ℕ) (.comp .oracle .oracle) n = Part.some (O (O n)) := by
  rw [Code.eval_comp, Code.eval_oracle, PFun.coe_val]
  exact Part.bind_some _ _

-- At each oracle, the value on input `0` is determined by a finite prefix.
example (O : ℕ → ℕ) : ∃ m, ∀ O' ∈ PiNat.cylinder O m,
    O (O 0) ∈ Code.eval (O' : ℕ →. ℕ) (.comp .oracle .oracle) 0 :=
  Code.exists_cylinder_mem_eval (by
    rw [Code.eval_comp, Code.eval_oracle, PFun.coe_val,
      show Part.some (O 0) >>= (O : ℕ →. ℕ) = Part.some (O (O 0)) from Part.bind_some _ _]
    exact Part.mem_some _)

-- No single prefix length determines the value on input `0` at every oracle.
example : ¬ ∃ m, ∀ (O : ℕ → ℕ), ∀ O' ∈ PiNat.cylinder O m,
    Code.eval (O' : ℕ →. ℕ) (.comp .oracle .oracle) 0 =
      Code.eval (O : ℕ →. ℕ) (.comp .oracle .oracle) 0 := by
  have key (P : ℕ → ℕ) :
      Code.eval (P : ℕ →. ℕ) (.comp .oracle .oracle) 0 = Part.some (P (P 0)) := by
    rw [Code.eval_comp, Code.eval_oracle, PFun.coe_val]
    exact Part.bind_some _ _
  rintro ⟨m, hm⟩
  let O : ℕ → ℕ := fun i => if i = 0 then m else 0
  have := hm O (fun i => if i < m then O i else 1)
    (PiNat.mem_cylinder_iff.2 fun i hi => by simp [hi])
  rw [key, key, Part.some_inj] at this
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [O] at this
  · simp [O, hpos, hpos.ne'] at this
