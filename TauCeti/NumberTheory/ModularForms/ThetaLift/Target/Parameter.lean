/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The target row parameter of a theta-lift chain

At each infinite place the target parameter has a stem of `k - 1` successive integers, followed
by an arithmetic progression. The finite parameter for a chain of length `m`
takes the first `m` entries of that progression, and the enlarged target takes one more entry.
We give the block decomposition and the distance of the doubled parameter from the signed lift
centres. The latter is used when inserting the blocks of the discrete-series parameters.
On the stem the parameter is at most `⌊(k - 1) / 2⌋` in absolute value
(`abs_targetParameter_le_of_succ_lt`).

The normalization is that of `New.Data.targetParameter` and `New.Data.targetParameter_eq` in
`grh/src/New/Reduction/Data/LevelAndTwists.lean` of lsernau/grh-lean (`72fead1`).
-/

public section

namespace TauCeti.OneSidedBound

/-- The zero-indexed target row at one place, with source rank `k`, base weight `κ`, and half-gap
`g`. For positive `k`, the stem decreases by one and the tail starts at `-κ - 2g` and
has step `-2g`. -/
def targetParameter (k κ g i : ℕ) : ℤ :=
  if i + 1 < k then (↑(k / 2) : ℤ) - 1 - i else -((κ : ℤ) + ((i : ℤ) + 2 - k) * (2 * g))

/-- The initial `k - 1` entries of the row decrease by one. -/
@[simp] theorem targetParameter_of_succ_lt {k i : ℕ} (κ g : ℕ) (hi : i + 1 < k) :
    targetParameter k κ g i = (↑(k / 2) : ℤ) - 1 - i := by
  rw [targetParameter, ite_eq_left hi]

/-- On the stem the target parameter is at most `⌊(k - 1) / 2⌋` in absolute value. -/
theorem abs_targetParameter_le_of_succ_lt {k i : ℕ} (κ g : ℕ) (hi : i + 1 < k) :
    |targetParameter k κ g i| ≤ ((k - 1) / 2 : ℕ) := by
  rw [targetParameter_of_succ_lt _ _ hi, abs_le]
  omega

/-- If `k ≤ k / 2 + κ + 2 g`, a doubled stem entry is less than `2 κ + 4 g` in absolute value. -/
theorem abs_two_mul_targetParameter_add_one_le_of_succ_lt {k κ g i : ℕ}
    (hk : k ≤ k / 2 + κ + 2 * g) (hi : i + 1 < k) :
    |2 * targetParameter k κ g i| + 1 ≤ 2 * κ + 4 * g := by
  have hs := abs_targetParameter_le_of_succ_lt κ g hi
  rw [abs_mul, abs_two]
  -- `2 ⌊(k - 1) / 2⌋ + 1 ≤ k` and `k - ⌊k / 2⌋ ≤ κ + 2 g`
  have : (((k - 1) / 2 : ℕ) : ℤ) * 2 + 1 ≤ 2 * κ + 4 * g := by omega
  linarith

/-- The shifted part of the row is an arithmetic progression of step `-2g`. -/
@[simp] theorem targetParameter_of_le_succ {k i : ℕ} (κ g : ℕ) (hi : k ≤ i + 1) :
    targetParameter k κ g i = -((κ : ℤ) + ((i : ℤ) + 2 - k) * (2 * g)) := by
  rw [targetParameter, ite_eq_right (not_lt.mpr hi)]

/-- Indexing from the beginning of the tail gives the centre `κ + (2(j + 1) + 1)g` with its
sign reversed and with the half-gap `g` added back. -/
@[simp] theorem targetParameter_sub_one_add {k : ℕ} (hk : 0 < k) (κ g j : ℕ) :
    targetParameter k κ g (k - 1 + j) = (g : ℤ) - (κ + (2 * (j + 1) + 1) * g) := by
  rw [targetParameter_of_le_succ _ _ (by omega)]
  have h : ((k - 1 + j : ℕ) : ℤ) + 2 - k = (j : ℤ) + 1 := by omega
  rw [h]
  ring

/-- The finite row is the stem of length `k - 1` followed by the `m` shifted entries. -/
theorem targetParameter_fin_eq_append {k : ℕ} (hk : 0 < k) (κ g m : ℕ) :
    (fun i : Fin (k - 1 + m) ↦ targetParameter k κ g i) =
      Fin.append (fun i : Fin (k - 1) ↦ (↑(k / 2) : ℤ) - 1 - (i : ℕ))
        (fun j : Fin m ↦ (g : ℤ) - (κ + (2 * ((j : ℕ) + 1) + 1) * g)) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left, Fin.val_castAdd]
    exact targetParameter_of_succ_lt _ _ (by omega)
  · intro j
    rw [Fin.append_right, Fin.val_natAdd]
    exact targetParameter_sub_one_add hk _ _ _

/-- The row is strictly decreasing exactly when the tail gap is positive and, if the stem is
nonempty, the first tail entry is strictly below the last stem entry. -/
theorem strictAnti_targetParameter_iff {k κ g : ℕ} :
    StrictAnti (targetParameter k κ g) ↔ 0 < g ∧ (2 ≤ k → k ≤ κ + 2 * g + k / 2) := by
  constructor
  · intro h
    have ht := h (Nat.lt_succ_self k)
    rw [targetParameter_of_le_succ _ _ (by omega), targetParameter_of_le_succ _ _ (by omega)] at ht
    constructor
    · by_contra! hg
      have : g = 0 := by omega
      simp [this] at ht
    · intro hk
      have hb := h (Nat.lt_succ_self (k - 2))
      rw [targetParameter_of_le_succ _ _ (by omega),
        targetParameter_of_succ_lt _ _ (by omega)] at hb
      have he : ((k - 2 + 1 : ℕ) : ℤ) + 2 - k = 1 := by omega
      rw [he, one_mul] at hb
      omega
  · rintro ⟨hg, hb⟩
    apply strictAnti_nat_of_succ_lt
    intro i
    by_cases hi : i + 2 < k
    · rw [targetParameter_of_succ_lt _ _ hi, targetParameter_of_succ_lt _ _ (by omega)]
      omega
    · rw [targetParameter_of_le_succ _ _ (by omega)]
      by_cases hj : i + 1 < k
      · rw [targetParameter_of_succ_lt _ _ hj]
        have he : ((i + 1 : ℕ) : ℤ) + 2 - k = 1 := by omega
        rw [he, one_mul]
        have := hb (by omega)
        omega
      · rw [targetParameter_of_le_succ _ _ (by omega)]
        push_cast
        have hgap : (0 : ℤ) < 2 * g := by omega
        nlinarith only [hgap]

/-- A difference from a stem entry to a tail entry is at least the base weight when the gap
pays for the possible negative part of the stem. -/
theorem le_targetParameter_sub_of_lt_stem {a κ g i j : ℕ}
    (hg : a ≤ (a + 1) / 2 + 2 * g) (hi : i < a) :
    (κ : ℤ) ≤ targetParameter (a + 1) κ g i - targetParameter (a + 1) κ g (a + j) := by
  have hrow := targetParameter_sub_one_add (k := a + 1) (by omega) κ g j
  simp only [Nat.add_sub_cancel] at hrow
  rw [targetParameter_of_succ_lt _ _ (by omega), hrow]
  push_cast
  have h : (a : ℤ) ≤ ((a + 1) / 2 : ℕ) + 2 * (g : ℤ) := by exact_mod_cast hg
  push_cast at h
  have hi' : (i : ℤ) + 1 ≤ a := by exact_mod_cast hi
  nlinarith only [h, hi', mul_nonneg (Nat.cast_nonneg (α := ℤ) j) (Nat.cast_nonneg g)]

/-- A difference to the `j`-th tail entry is no larger than its lift weight, provided the
half-gap bounds the nonnegative part of the stem. -/
theorem targetParameter_sub_le_liftWeight {a κ g i j : ℕ}
    (hg : (a + 1) / 2 ≤ g + 1) :
    targetParameter (a + 1) κ g i - targetParameter (a + 1) κ g (a + j) ≤
      (κ + (2 * (j + 1) + 1) * g : ℕ) := by
  have hrow := targetParameter_sub_one_add (k := a + 1) (by omega) κ g j
  simp only [Nat.add_sub_cancel] at hrow
  rw [hrow]
  suffices targetParameter (a + 1) κ g i ≤ g by
    push_cast
    linarith only [this]
  by_cases hs : i < a
  · rw [targetParameter_of_succ_lt _ _ (by omega)]
    omega
  · rw [targetParameter_of_le_succ _ _ (by omega)]
    have h : (0 : ℤ) ≤ ((i : ℤ) + 2 - (↑(a + 1) : ℤ)) * (2 * g) :=
      mul_nonneg (by omega) (by positivity)
    exact (neg_nonpos.mpr (add_nonneg (Nat.cast_nonneg κ) h)).trans (Nat.cast_nonneg g)

/-- Two ordered row entries are separated by the full gap if the later one lies in the tail
and the first tail entry is at least a full gap below the stem. -/
theorem gap_le_targetParameter_sub {k κ g i j : ℕ} (hκ : k ≤ k / 2 + κ + 1)
    (hij : i < j) (hj : k ≤ j + 1) :
    2 * (g : ℤ) ≤ targetParameter k κ g i - targetParameter k κ g j := by
  rw [targetParameter_of_le_succ _ _ hj]
  by_cases hi : i + 1 < k
  · rw [targetParameter_of_succ_lt _ _ hi]
    have hstem : -(κ : ℤ) ≤ (↑(k / 2) : ℤ) - 1 - (i : ℤ) := by omega
    have htail : 0 ≤ ((j : ℤ) + 1 - k) * (2 * (g : ℤ)) := mul_nonneg (by omega) (by positivity)
    nlinarith only [hstem, htail]
  · rw [targetParameter_of_le_succ _ _ (by omega)]
    have htail : 0 ≤ ((j : ℤ) - i - 1) * (2 * (g : ℤ)) := mul_nonneg (by omega) (by positivity)
    nlinarith only [htail]

/-- If the weight separates the stem from the tail, any later entry in the tail is at least
one tail step below an earlier entry of the target row. -/
theorem two_mul_le_targetParameter_sub {k κ g i j : ℕ}
    (hκ : k ≤ k / 2 + κ + 1) (hij : i < j) (hj : k ≤ j + 1) :
    (2 : ℤ) * g ≤ targetParameter k κ g i - targetParameter k κ g j := by
  rw [targetParameter_of_le_succ _ _ hj]
  have hg : (0 : ℤ) ≤ 2 * g := by positivity
  by_cases hi : i + 1 < k
  · rw [targetParameter_of_succ_lt _ _ hi]
    have hstep := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (j : ℤ) + 2 - k) hg
    omega
  · rw [targetParameter_of_le_succ _ _ (by omega : k ≤ i + 1)]
    have hstep := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (j : ℤ) - i) hg
    calc
      (2 : ℤ) * g ≤ ((j : ℤ) - i) * (2 * g) := by simpa only [one_mul] using hstep
      _ = _ := by ring

/-- On the tail, the offset from a negative lift centre is an odd multiple of the half-gap. -/
@[simp↓]
theorem targetParameter_add_liftWeight_of_le_succ {k i : ℕ} (κ g j : ℕ)
    (hi : k ≤ i + 1) :
    targetParameter k κ g i + (κ + (2 * (j : ℤ) + 1) * g) =
      (2 * ((j : ℤ) - ((i : ℤ) + 2 - k)) + 1) * g := by
  rw [targetParameter_of_le_succ _ _ hi]
  ring

/-- Every tail entry is at least a half-gap from each negative lift centre. -/
theorem le_abs_targetParameter_add_liftWeight_of_le_succ {k i : ℕ} (κ g j : ℕ)
    (hi : k ≤ i + 1) :
    (g : ℤ) ≤ |targetParameter k κ g i + (κ + (2 * (j : ℤ) + 1) * g)| := by
  rw [targetParameter_add_liftWeight_of_le_succ _ _ _ hi, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℤ) g)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (Int.one_le_abs (by omega : 2 * ((j : ℤ) - ((i : ℤ) + 2 - k)) + 1 ≠ 0))
    (Nat.cast_nonneg (α := ℤ) g)

/-- Every doubled row entry is at distance at least `2g` from the doubled negative lift centre
`-2(κ + (2j + 1)g)` when `κ + 2jg` is at least `⌈k/2⌉ - 1`. -/
theorem le_abs_two_mul_targetParameter_add {k κ g i j : ℕ}
    (hk : k ≤ k / 2 + κ + 2 * j * g + 1) :
    (2 : ℤ) * g ≤ |2 * targetParameter k κ g i + 2 * (κ + (2 * (j : ℤ) + 1) * g)| := by
  by_cases hi : i + 1 < k
  · rw [targetParameter_of_succ_lt _ _ hi]
    have hbound : (k : ℤ) ≤ ↑(k / 2) + κ + 2 * (j : ℤ) * g + 1 := by exact_mod_cast hk
    refine le_trans ?_ (le_abs_self _)
    have hstem : (↑(k / 2) : ℤ) + 1 - k ≤ (↑(k / 2) : ℤ) - 1 - i := by omega
    nlinarith only [hstem, hbound]
  · have h := le_abs_targetParameter_add_liftWeight_of_le_succ κ g j (by omega : k ≤ i + 1)
    rw [← mul_add, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    omega

/-- Every doubled row entry is at distance at least `2g` from the doubled positive lift centre
`2(κ + (2j + 1)g)` when `κ + 2jg` is at least `⌊k/2⌋ - 1`. -/
theorem le_abs_two_mul_targetParameter_sub {k κ g i j : ℕ}
    (hk : k / 2 ≤ κ + 2 * j * g + 1) :
    (2 : ℤ) * g ≤ |2 * targetParameter k κ g i - 2 * (κ + (2 * (j : ℤ) + 1) * g)| := by
  refine le_trans ?_ (neg_le_abs _)
  by_cases hi : i + 1 < k
  · rw [targetParameter_of_succ_lt _ _ hi]
    have hbound : (↑(k / 2) : ℤ) ≤ κ + 2 * (j : ℤ) * g + 1 := by exact_mod_cast hk
    have hstem : (↑(k / 2) : ℤ) - 1 - i ≤ (↑(k / 2) : ℤ) - 1 := by omega
    nlinarith only [hstem, hbound]
  · rw [targetParameter_of_le_succ _ _ (by omega)]
    have hz : 0 ≤ ((i : ℤ) + 2 - k) * ((2 : ℤ) * g) :=
      mul_nonneg (by omega) (by positivity)
    have hjg : 0 ≤ (j : ℤ) * g := by positivity
    nlinarith only [hz, hjg, Nat.cast_nonneg (α := ℤ) κ]

end TauCeti.OneSidedBound
