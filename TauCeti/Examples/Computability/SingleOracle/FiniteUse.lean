/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.FiniteUse

/-!
# Regression examples: finite use on total oracles

The program `comp oracle oracle` computes `O (O n)`. At every oracle its value on input `0` is
determined by a finite prefix of the oracle, but by no single prefix length for every oracle: the
use, `O 0 + 1`, depends on the oracle.

The program that queries address `1` and then address `2 * O 1 + 1` behaves in the same way. Its
value at `O` is determined by the prefix of length `2 * O 1 + 2` and by no shorter prefix.
-/

public section

open TauCeti.Oracle.Single

namespace TauCeti.Examples.FiniteUse

/-- The program `comp oracle oracle` computes `O (O n)`. -/
theorem eval_comp_oracle_oracle (O : ℕ → ℕ) (n : ℕ) :
    Code.eval (O : ℕ →. ℕ) (.comp .oracle .oracle) n = Part.some (O (O n)) := by
  rw [Code.eval_comp, Code.eval_oracle, PFun.coe_val]
  exact Part.bind_some _ _

-- At each oracle, the value on input `0` is determined by a finite prefix.
example (O : ℕ → ℕ) : ∃ m, ∀ O' ∈ PiNat.cylinder O m,
    O (O 0) ∈ Code.eval (O' : ℕ →. ℕ) (.comp .oracle .oracle) 0 :=
  Code.exists_cylinder_mem_eval (by rw [eval_comp_oracle_oracle]; exact Part.mem_some _)

-- No single prefix length determines the value on input `0` at every oracle.
example : ¬ ∃ m, ∀ (O : ℕ → ℕ), ∀ O' ∈ PiNat.cylinder O m,
    Code.eval (O' : ℕ →. ℕ) (.comp .oracle .oracle) 0 =
      Code.eval (O : ℕ →. ℕ) (.comp .oracle .oracle) 0 := by
  rintro ⟨m, hm⟩
  let O : ℕ → ℕ := fun i => if i = 0 then m else 0
  have := hm O (fun i => if i < m then O i else 1)
    (PiNat.mem_cylinder_iff.2 fun i hi => by simp [hi])
  rw [eval_comp_oracle_oracle, eval_comp_oracle_oracle, Part.some_inj] at this
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [O] at this
  · simp [O, hpos, hpos.ne'] at this

/-- One program queries address `1` and then address `2 * O 1 + 1`, at every oracle and input. -/
theorem exists_forall_eval_eq_apply_two_mul_add_one :
    ∃ e : Code, ∀ (O : ℕ → ℕ) n, Code.eval (O : ℕ →. ℕ) e n = Part.some (O (2 * O 1 + 1)) := by
  obtain ⟨k, hk⟩ := Code.exists_code_of_computable (g := fun _ => 1) (Computable.const 1)
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable (g := fun z => 2 * z + 1)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp
  refine ⟨.comp .oracle (.comp c (.comp .oracle k)), fun O n => ?_⟩
  have h : Code.eval (O : ℕ →. ℕ) (.comp c (.comp .oracle k)) n = Part.some (2 * O 1 + 1) := by
    rw [Code.eval_comp, Code.eval_comp_oracle (hk _ n), PFun.coe_val]
    exact (Part.bind_some _ _).trans (hc _ _)
  rw [Code.eval_comp_oracle h, PFun.coe_val]

-- At each oracle `O`, the shortest prefix that determines its value on input `0` has length
-- `2 * O 1 + 2`. These lengths are unbounded, so no single length serves every oracle.
example : ∃ e : Code,
    (∀ O : ℕ → ℕ, IsLeast {m | ∀ O' ∈ PiNat.cylinder O m,
      Code.eval (O' : ℕ →. ℕ) e 0 = Code.eval (O : ℕ →. ℕ) e 0} (2 * O 1 + 2)) ∧
    ¬ ∃ m, ∀ (O : ℕ → ℕ), ∀ O' ∈ PiNat.cylinder O m,
      Code.eval (O' : ℕ →. ℕ) e 0 = Code.eval (O : ℕ →. ℕ) e 0 := by
  obtain ⟨e, he⟩ := exists_forall_eval_eq_apply_two_mul_add_one
  have hleast (O : ℕ → ℕ) : IsLeast {m | ∀ O' ∈ PiNat.cylinder O m,
      Code.eval (O' : ℕ →. ℕ) e 0 = Code.eval (O : ℕ →. ℕ) e 0} (2 * O 1 + 2) := by
    refine ⟨fun O' hO' => ?_, fun m hm => not_lt.1 fun hlt => ?_⟩
    · have h := PiNat.mem_cylinder_iff.1 hO'
      rw [he, he, h 1 (by omega), h (2 * O 1 + 1) (by omega)]
    · -- changing the entry at `2 * O 1 + 1` keeps the first `m` entries and changes the value
      by_cases h1 : O 1 = 0
      · have := hm (fun i => if i = 0 then O 0 else 1)
          (PiNat.mem_cylinder_iff.2 fun i hi => by simp [show i = 0 by omega])
        simp [he, h1] at this
      · have := hm (Function.update O (2 * O 1 + 1) (O (2 * O 1 + 1) + 1))
          (PiNat.mem_cylinder_iff.2 fun i hi => Function.update_of_ne (by omega) _ _)
        rw [he, he, Function.update_of_ne (by omega : 1 ≠ 2 * O 1 + 1), Function.update_self,
          Part.some_inj] at this
        omega
  refine ⟨e, hleast, fun ⟨m, hm⟩ => ?_⟩
  have := (hleast fun _ => m).2 (hm fun _ => m)
  omega

end TauCeti.Examples.FiniteUse
