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

The odd indices of `Fin n` are in bijection with the indices of `Fin (n / 2)`. In particular
`Fin.oddFinEquiv` numbers the odd elements of `Fin n` by `i / 2`. A Boolean sequence
on `Fin (k + 1)` whose consecutive values differ takes its initial value exactly at the even
indices (`Fin.apply_eq_apply_zero_iff_even`). In `Fin 2`, even and odd natural numbers reduce to `0`
and `1` (`Fin.ofNat_two_mul`, `Fin.ofNat_two_mul_add_one`).
-/

public section

namespace Fin

/-- The odd elements of `Fin n`, numbered by `(i - 1) / 2`. -/
def oddFinEquiv (n : ℕ) : {i : Fin n // Odd (i : ℕ)} ≃ Fin (n / 2) where
  toFun i :=
    ⟨i.val.val / 2, by
      have hi : i.val.val < n := i.val.isLt
      have : i.val.val % 2 = 1 := Nat.odd_iff.1 i.property
      omega⟩
  invFun j := ⟨⟨2 * j.val + 1, by have := j.isLt; omega⟩, odd_two_mul_add_one _⟩
  left_inv i := Subtype.ext <| Fin.ext <| by
    have : Odd i.val.val := i.property
    rw [Nat.odd_iff] at this
    -- By definition, numbering an odd index and going back gives this natural number.
    change 2 * (i.val.val / 2) + 1 = i.val.val
    omega
  right_inv j := Fin.ext <| by
    -- By definition, the inverse followed by the numbering gives this natural number.
    change (2 * j.val + 1) / 2 = j.val
    omega

/-- The numbering of an odd element of `Fin n` is its value divided by two. -/
@[simp]
lemma oddFinEquiv_apply (n : ℕ) (i : {i : Fin n // Odd (i : ℕ)}) :
    (oddFinEquiv n i : ℕ) = (i.val : ℕ) / 2 := by
  -- This holds by the definition of `oddFinEquiv`.
  simp [oddFinEquiv]

/-- The odd element of `Fin n` numbered `j` is `2j + 1`. -/
@[simp]
lemma oddFinEquiv_symm_apply (n : ℕ) (j : Fin (n / 2)) :
    (((oddFinEquiv n).symm j).val : ℕ) = 2 * (j : ℕ) + 1 := by
  -- This holds by the definition of `oddFinEquiv`.
  simp [oddFinEquiv]

/-- There are `⌊n / 2⌋` odd indices in the zero-based initial segment `Fin n`. -/
@[simp] theorem card_filter_odd (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ Odd i.val).card = n / 2 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (oddFinEquiv n), Fintype.card_fin]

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
