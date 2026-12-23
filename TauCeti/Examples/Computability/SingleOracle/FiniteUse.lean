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

Some program returns `O (2 * O 1 + 1)` at every oracle `O`, and on input `0` its run has use exactly
`2 * O 1 + 2`. Its value there is determined by the prefix of `O` of length `2 * O 1 + 2` and by no
shorter prefix.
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

/-- A computable function is computed by a program that makes no queries, whatever answers are
supplied. -/
private theorem exists_forall_evaln_eq_some_of_computable {g : ℕ → ℕ} (hg : Computable g) :
    ∃ c : Code, ∀ σ n, ∃ k, Code.evaln σ k c n = some ⟨g n, 0⟩ := by
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable hg
  refine ⟨c, fun σ n => ?_⟩
  -- the program halts when no answer is supplied, so it makes no query
  obtain ⟨k, ⟨y, u⟩, hd, rfl⟩ := Code.exists_evaln_eq_some_of_mem_eval (σ := fun _ => none)
    (O := fun _ => Part.none) (by simp) (hc _ n ▸ Part.mem_some (g n))
  obtain rfl : u = 0 := Nat.le_zero.1 (Code.evaln_use_le_of_forall_eq_none (fun _ _ => rfl) hd)
  exact ⟨k, Code.evaln_eq_some_of_eqOn hd fun z hz => absurd hz (Nat.not_lt_zero z)⟩

/-- Some program returns `O (2 * O 1 + 1)` at every oracle `O` and input, by a run with use exactly
`2 * O 1 + 2`. -/
theorem exists_forall_eval_eq_apply_two_mul_add_one :
    ∃ e : Code, ∀ (O : ℕ → ℕ) n, Code.eval (O : ℕ →. ℕ) e n = Part.some (O (2 * O 1 + 1)) ∧
      ∃ k, Code.evaln (fun z => some (O z)) k e n = some ⟨O (2 * O 1 + 1), 2 * O 1 + 2⟩ := by
  obtain ⟨c₁, h₁⟩ := exists_forall_evaln_eq_some_of_computable (g := fun _ => 1)
    (Computable.const 1)
  obtain ⟨c, hc⟩ := exists_forall_evaln_eq_some_of_computable (g := fun z => 2 * z + 1)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp
  refine ⟨.comp .oracle (.comp c (.comp .oracle c₁)), fun O n => ?_⟩
  suffices h : ∃ k, Code.evaln (fun z => some (O z)) k
      (.comp .oracle (.comp c (.comp .oracle c₁))) n = some ⟨O (2 * O 1 + 1), 2 * O 1 + 2⟩ from
    ⟨Part.eq_some_iff.2 (h.elim fun _ hk => Code.evaln_sound hk (by simp)), h⟩
  obtain ⟨k₁, hk₁⟩ := h₁ (fun z => some (O z)) n
  obtain ⟨k₂, hk₂⟩ := hc (fun z => some (O z)) (O 1)
  have hn := Code.evaln_bound hk₁
  -- fuel for both computable parts, the input and the two queries
  let K := k₁ + k₂ + 2 * O 1 + 1
  have hread : Code.evaln (fun z => some (O z)) (K + 1) (.comp .oracle c₁) n =
      some ⟨O 1, 2⟩ := by
    rw [Code.evaln_comp_oracle, Code.evaln_mono (by omega) hk₁]
    simp [K]
  have haddr : Code.evaln (fun z => some (O z)) (K + 1) (.comp c (.comp .oracle c₁)) n =
      some ⟨2 * O 1 + 1, 2⟩ :=
    Code.evaln_succ_comp_eq_some.2
      ⟨by omega, _, _, hread, Code.evaln_mono (by omega) hk₂, by simp⟩
  refine ⟨K + 1, ?_⟩
  rw [Code.evaln_comp_oracle, haddr]
  simp [K]

-- At each oracle `O`, the use on input `0` is `2 * O 1 + 2`, and this is also the length of the
-- shortest prefix that determines the value. These lengths are unbounded, so no single length
-- serves every oracle.
example : ∃ e : Code,
    (∀ O : ℕ → ℕ, ∃ k, Code.evaln (fun z => some (O z)) k e 0 =
      some ⟨O (2 * O 1 + 1), 2 * O 1 + 2⟩) ∧
    (∀ O : ℕ → ℕ, IsLeast {m | ∀ O' ∈ PiNat.cylinder O m,
      Code.eval (O' : ℕ →. ℕ) e 0 = Code.eval (O : ℕ →. ℕ) e 0} (2 * O 1 + 2)) ∧
    ¬ ∃ m, ∀ (O : ℕ → ℕ), ∀ O' ∈ PiNat.cylinder O m,
      Code.eval (O' : ℕ →. ℕ) e 0 = Code.eval (O : ℕ →. ℕ) e 0 := by
  obtain ⟨e, h⟩ := exists_forall_eval_eq_apply_two_mul_add_one
  have he (O : ℕ → ℕ) := (h O 0).1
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
  refine ⟨e, fun O => (h O 0).2, hleast, fun ⟨m, hm⟩ => ?_⟩
  have := (hleast fun _ => m).2 (hm fun _ => m)
  omega

end TauCeti.Examples.FiniteUse
