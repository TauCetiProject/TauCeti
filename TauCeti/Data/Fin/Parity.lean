/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Card

/-!
# Parity on initial segments

The odd indices of `Fin n` are in bijection with the indices of `Fin (n / 2)`. A Boolean sequence
on `Fin (k + 1)` whose consecutive values differ takes its initial value exactly at the even
indices (`Fin.apply_eq_apply_zero_iff_even`). In `Fin 2`, even and odd natural numbers reduce to `0`
and `1` (`Fin.ofNat_two_mul`, `Fin.ofNat_two_mul_add_one`).
-/

public section

namespace Fin

/-- There are `⌊n / 2⌋` odd indices in the zero-based initial segment `Fin n`. -/
@[simp] theorem card_filter_odd (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ Odd i.val).card = n / 2 := by
  let e : Fin (n / 2) ↪ Fin n :=
    ⟨fun i ↦ ⟨2 * i.val + 1, by have := i.isLt; omega⟩,
      fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have heval (j : Fin (n / 2)) : (e j).val = 2 * j.val + 1 := rfl
  have he : Finset.univ.map e = Finset.univ.filter (fun i : Fin n ↦ Odd i.val) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Nat.odd_iff]
    constructor
    · rintro ⟨j, rfl⟩
      rw [heval]
      omega
    · intro hi
      refine ⟨⟨i.val / 2, by omega⟩, Fin.ext ?_⟩
      rw [heval]
      exact (by omega : 2 * (i.val / 2) + 1 = i.val)
  rw [← he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **A Boolean sequence whose consecutive values differ alternates**: it takes its initial value
exactly at the even indices. -/
theorem apply_eq_apply_zero_iff_even {k : ℕ} {b : Fin (k + 1) → Bool}
    (hb : ∀ t : Fin k, b t.castSucc ≠ b t.succ) (t : Fin (k + 1)) :
    b t = b 0 ↔ Even (t : ℕ) := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
    -- Consecutive values are complements, so each step flips both the value and the parity.
    have hflip : b t.succ = !b t.castSucc := Bool.eq_not_iff.mpr (hb t).symm
    simp [hflip, Nat.even_add_one, Bool.eq_not_iff, ih]

/-- In an even cyclic index set, addition preserves parity exactly for even shifts. -/
lemma even_val_add_nat {n : ℕ} [NeZero n] (t : Fin (2 * n)) (m : ℕ) :
    Even (t + Fin.ofNat (2 * n) m).val ↔ (Even t.val ↔ Even m) := by
  have hd : 2 ∣ 2 * n := dvd_mul_right 2 n
  rw [Nat.even_iff, Fin.val_add, Fin.val_ofNat, Nat.mod_mod_of_dvd _ hd, Nat.add_mod,
    Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod, Nat.even_iff, Nat.even_iff, Nat.add_mod]; omega

/-- In an even cyclic index set, subtraction preserves parity exactly for even shifts. -/
lemma even_val_sub_nat {n : ℕ} [NeZero n] (t : Fin (2 * n)) (m : ℕ) :
    Even (t - Fin.ofNat (2 * n) m).val ↔ (Even t.val ↔ Even m) := by
  have h := even_val_add_nat (t - Fin.ofNat (2 * n) m) m
  rw [sub_add_cancel] at h; tauto

/-- An even natural number reduces to `0` in `Fin 2`. -/
theorem ofNat_two_mul (m : ℕ) : Fin.ofNat 2 (2 * m) = 0 := by
  ext; simp

/-- An odd natural number reduces to `1` in `Fin 2`. -/
theorem ofNat_two_mul_add_one (m : ℕ) : Fin.ofNat 2 (2 * m + 1) = 1 := by
  ext; simp [Nat.add_mod]

end Fin
