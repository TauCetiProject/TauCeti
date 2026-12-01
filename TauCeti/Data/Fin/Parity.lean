/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Card

/-!
# Parity on initial segments

The odd indices of `Fin n` are in bijection with the indices of `Fin (n / 2)`; at least that
many indices have even parity after an arbitrary shift. A Boolean sequence on `Fin (k + 1)`
whose consecutive values differ takes its initial value exactly at the even indices
(`Fin.apply_eq_apply_zero_iff_even`).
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

/-- An initial segment of length `n` contains at least `⌊n / 2⌋` indices of even parity
relative to any starting offset. -/
theorem div_two_le_card_filter_even_add (start n : ℕ) :
    n / 2 ≤ (Finset.univ.filter fun i : Fin n ↦ Even (start + i.val)).card := by
  by_cases h : Odd start
  · simp [Nat.even_add', h]
  · simp only [Nat.even_add', h, false_iff]
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ Odd i.val)
    simp only [card_filter_odd, Finset.card_univ, Fintype.card_fin] at hc
    omega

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

end Fin
