/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.ZMod.Basic

/-!
# Divisibility and integer-valued functions after division

A family of integers not all divisible by a nonzero natural number gives a nonintegral
parameter after division in a characteristic-zero division ring. This detects when a
rational parameter lies outside the integer lattice. For a nonzero family of residues modulo
`N`, the same holds for the least nonnegative representatives divided by `N`
(`ZMod.fun_val_div_natCast_ne_fun_cast`).
-/

public section

namespace Int

/-- Dividing an integer family not all divisible by `N` by `N` cannot give an integer family
in a characteristic-zero division ring. -/
theorem fun_cast_div_natCast_ne_fun_cast {ι K : Type*} [DivisionRing K] [CharZero K]
    {N : ℕ} [NeZero N]
    {a : ι → ℤ} (ha : ¬ ∀ j, (N : ℤ) ∣ a j) (t : ι → ℤ) :
    (fun j ↦ (a j : K) / N) ≠ fun j ↦ (t j : K) := by
  intro h
  refine ha fun j ↦ ⟨t j, ?_⟩
  have hN : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hj := (div_eq_iff hN).mp (congrFun h j)
  rw [← Int.cast_natCast, ← Int.cast_mul, Int.cast_inj] at hj
  exact hj.trans (mul_comm _ _)

end Int

namespace ZMod

/-- Dividing the least nonnegative representatives of a nonzero family of residues modulo `N` by
`N` cannot give an integer family in a characteristic-zero division ring. -/
theorem fun_val_div_natCast_ne_fun_cast {ι K : Type*} [DivisionRing K] [CharZero K]
    {N : ℕ} [NeZero N] {a : ι → ZMod N} (ha : a ≠ 0) (t : ι → ℤ) :
    (fun j ↦ ((a j).val : K) / N) ≠ fun j ↦ (t j : K) := by
  have hdvd : ¬ ∀ j, (N : ℤ) ∣ ((a j).val : ℤ) := fun h ↦ ha <| funext fun j ↦ by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (h j)
  simpa using Int.fun_cast_div_natCast_ne_fun_cast (K := K) hdvd t

end ZMod
