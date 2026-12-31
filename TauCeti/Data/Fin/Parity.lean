/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Basic

/-!
# Parity on initial segments

The odd indices of `Fin n` are in bijection with the indices of `Fin (n / 2)`. In particular
`Fin.oddFinEquiv` numbers the odd elements of `Fin (2k + 1)` by `(i - 1) / 2`. A Boolean sequence
on `Fin (k + 1)` whose consecutive values differ takes its initial value exactly at the even
indices (`Fin.apply_eq_apply_zero_iff_even`).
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

/-- The odd elements of `Fin (2k + 1)`, numbered by `(i - 1) / 2`. -/
@[expose]
def oddFinEquiv (k : ℕ) : {i : Fin (2 * k + 1) // Odd (i : ℕ)} ≃ Fin k where
  toFun i :=
    ⟨i.val.val / 2, by
      have hi : i.val.val < 2 * k + 1 := i.val.isLt
      have : i.val.val % 2 = 1 := Nat.odd_iff.1 i.property
      omega⟩
  invFun j := ⟨⟨2 * j.val + 1, by omega⟩, odd_two_mul_add_one _⟩
  left_inv i := Subtype.ext <| Fin.ext <| by
    have : Odd i.val.val := i.property
    rw [Nat.odd_iff] at this
    simp
    omega
  right_inv j := Fin.ext <| by
    simp
    omega

/-- The numbering of an odd element of `Fin (2k + 1)` is its value divided by two. -/
@[simp]
lemma oddFinEquiv_apply (k : ℕ) (i : {i : Fin (2 * k + 1) // Odd (i : ℕ)}) :
    (oddFinEquiv k i : ℕ) = (i.val : ℕ) / 2 :=
  -- This holds by the definition of `oddFinEquiv`.
  (rfl)

/-- The odd element of `Fin (2k + 1)` numbered `j` is `2j + 1`. -/
@[simp]
lemma oddFinEquiv_symm_apply (k : ℕ) (j : Fin k) :
    (((oddFinEquiv k).symm j).val : ℕ) = 2 * (j : ℕ) + 1 :=
  -- This holds by the definition of `oddFinEquiv`.
  (rfl)

end Fin
