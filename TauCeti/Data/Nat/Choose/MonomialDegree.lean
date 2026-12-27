/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Choose.Monotone
import Mathlib.Data.Nat.Find

/-!
# Monomial degrees in increasing order

In `H` blocks with `d` variables there are `H * (d + m).choose d` monomials through degree
`m`. For positive `H` and `d`, `TauCeti.monomialDegreeAt_le_iff` characterizes the degree at
each position by this count. The degrees are nondecreasing
(`TauCeti.monotone_monomialDegreeAt`) and reduce to integer division in one variable
(`TauCeti.monomialDegreeAt_one_var`).
-/

public section

namespace TauCeti

private theorem exists_monomialDegreeAt {H d : ℕ} (hH : 0 < H) (hd : 0 < d) (k : ℕ) :
    ∃ m : ℕ, k < H * (d + m).choose d := by
  refine ⟨k, ?_⟩
  have h := Nat.choose_add_le_choose_add hd (le_refl k)
  rw [Nat.choose_one_right, Nat.add_comm 1] at h
  exact h.trans (Nat.le_mul_of_pos_left _ hH)

/-- Total degree at zero-based position `k` in `H` copies of the monomials in `d` variables,
sorted by increasing degree. The value is zero if there is no such position. -/
def monomialDegreeAt (H d k : ℕ) : ℕ :=
  if h : 0 < H ∧ 0 < d then Nat.find (exists_monomialDegreeAt h.1 h.2 k) else 0

@[simp] theorem monomialDegreeAt_zero_blocks (d k : ℕ) : monomialDegreeAt 0 d k = 0 := by
  simp [monomialDegreeAt]

@[simp] theorem monomialDegreeAt_zero_vars (H k : ℕ) : monomialDegreeAt H 0 k = 0 := by
  simp [monomialDegreeAt]

/-- The cumulative binomial count characterizes each degree cutoff. -/
theorem monomialDegreeAt_le_iff {H d k m : ℕ} (hH : 0 < H) (hd : 0 < d) :
    monomialDegreeAt H d k ≤ m ↔ k < H * (d + m).choose d := by
  rw [monomialDegreeAt, dite_eq_left ⟨hH, hd⟩]
  have hex := exists_monomialDegreeAt hH hd k
  exact ⟨fun h ↦ (Nat.find_spec hex).trans_le (Nat.mul_le_mul_left H
    (Nat.choose_le_choose d (Nat.add_le_add_left h d))), Nat.find_min' hex⟩

/-- The first `H` rows have degree zero. -/
theorem monomialDegreeAt_eq_zero_iff {H d k : ℕ} (hH : 0 < H) (hd : 0 < d) :
    monomialDegreeAt H d k = 0 ↔ k < H := by
  simpa using (monomialDegreeAt_le_iff (k := k) (m := 0) hH hd)

/-- The list of degrees is nondecreasing in the position. -/
theorem monotone_monomialDegreeAt (H d : ℕ) : Monotone (monomialDegreeAt H d) := by
  intro k l hkl
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  exact (monomialDegreeAt_le_iff hH hd).mpr
    (hkl.trans_lt ((monomialDegreeAt_le_iff hH hd).mp le_rfl))

@[simp] theorem monomialDegreeAt_apply_zero (H d : ℕ) : monomialDegreeAt H d 0 = 0 := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  exact (monomialDegreeAt_eq_zero_iff hH hd).mpr hH

/-- Exact interval for a positive degree. The width is the number of blocks times the
stars-and-bars count of monomials of degree `m + 1`. -/
theorem monomialDegreeAt_eq_succ_iff {H d k m : ℕ} :
    monomialDegreeAt H d k = m + 1 ↔
      H * (d + m).choose d ≤ k ∧ k < H * (d + (m + 1)).choose d := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rw [← not_lt (a := k), ← monomialDegreeAt_le_iff hH hd, ← monomialDegreeAt_le_iff hH hd]
  omega

/-- With one variable the degree increases after every block of `H` rows. -/
@[simp] theorem monomialDegreeAt_one_var (H k : ℕ) : monomialDegreeAt H 1 k = k / H := by
  by_cases h : H = 0
  · simp [h]
  apply eq_of_forall_ge_iff
  intro m
  rw [monomialDegreeAt_le_iff (Nat.pos_of_ne_zero h) Nat.zero_lt_one, Nat.choose_one_right,
    Nat.add_comm 1, Nat.mul_comm, ← Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h)]
  exact Nat.lt_succ_iff

end TauCeti
