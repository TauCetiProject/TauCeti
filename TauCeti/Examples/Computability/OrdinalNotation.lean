/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.OrdinalNotation.Basic

/-!
# Examples of Kleene's ordinal notations

Relative to every oracle, `1`, `2`, `4` and `16` denote `0`, `1`, `2` and `3`, while `0` is not a
notation and `1` is not `<*`-below itself. A limit code denotes `ω`: a program with the values
`2, 2 ^ 2, 2 ^ 2 ^ 2, …` lists notations for `1, 2, 3, …`.
-/

public section

open Denumerable Encodable TauCeti.Oracle.Single

namespace TauCeti.OrdinalNotation

variable {Y : Set ℕ}

example : ¬ KleeneO Y 0 := not_kleeneO_zero

example : ¬ StarLT Y 1 1 := not_starLT_one

example : ¬ StarLT Y 0 1 := not_starLT_one

example : ¬ StarLT Y 1 0 := by simp

example : Denotes Y 1 0 := .one

example : Denotes Y 2 1 := by simpa using Denotes.two_pow (Y := Y) .one

example : Denotes Y 4 2 := by
  simpa [← one_add_one_eq_two] using Denotes.two_pow (Y := Y) (.two_pow .one)

example : Denotes Y 16 3 := by
  simpa [← two_add_one_eq_three, ← one_add_one_eq_two] using
    Denotes.two_pow (Y := Y) (.two_pow (.two_pow .one))

/-- The predecessors of the notation `4` are exactly `1` and `2`. -/
example (b : ℕ) : LtO Y b 4 ↔ b = 2 ∨ b = 1 := by
  have h4 : KleeneO Y 4 := (kleeneO_one.two_pow).two_pow
  rw [ltO_iff, and_iff_right h4, show (4 : ℕ) = 2 ^ 2 from rfl, starLT_two_pow_iff two_ne_zero]
  refine or_congr_right ?_
  rw [show (2 : ℕ) = 2 ^ 1 from rfl, starLT_two_pow_iff one_ne_zero, or_iff_left not_starLT_one]

/-- A single limit code denotes `ω` relative to every oracle. -/
example : ∃ e, ∀ Y, Denotes Y (3 * 5 ^ e) Ordinal.omega0 := by
  let f : ℕ → ℕ := fun n => (2 ^ ·)^[n + 1] 1
  have hf : Computable f := by
    refine (Primrec.nat_iterate Primrec.succ (.const 1) ?_).to_comp
    exact ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) .snd).to₂
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable hf
  have hsucc (n : ℕ) : f (n + 1) = 2 ^ f n := Function.iterate_succ_apply' ..
  refine ⟨encode c, fun Y => ?_⟩
  have hd (n : ℕ) : Denotes Y (f n) (n + 1 : ℕ) := by
    induction n with
    | zero => simpa [f] using Denotes.two_pow (Y := Y) .one
    | succ n ih => simpa [hsucc] using ih.two_pow
  refine denotes_three_mul_five_pow_iff.2
    ⟨f, fun n => (n + 1 : ℕ), fun n => ?_, hd, fun n => ?_, ?_⟩
  · simp [hc]
  · rw [hsucc]
    exact (StarGen.two_pow (hd n).one_le).starLT
  · refine le_antisymm (ciSup_le' fun n => (Ordinal.natCast_lt_omega0 _).le) ?_
    refine Ordinal.omega0_le.2 fun n => ?_
    exact (Nat.cast_le.2 n.le_succ).trans (Ordinal.le_iSup (fun n : ℕ => ((n + 1 : ℕ) : Ordinal)) n)

end TauCeti.OrdinalNotation
