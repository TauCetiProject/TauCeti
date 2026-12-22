/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Floors and absolute values

In an ordered ring with a floor, the integer part `⌊a⌋` has absolute value at most `⌈|a|⌉₊`, and
so does the next integer `⌊a⌋ + 1` when `a` is not an integer. These bound the two integers
between which a non-integer `a` lies by the natural ceiling of `|a|`, for instance when an
estimate known at integer orders is interpolated to the real order `a`.

## Main results

* `Int.natAbs_floor_le_natCeil_abs`: `|⌊a⌋| ≤ ⌈|a|⌉₊`.
* `Int.natAbs_floor_add_one_le_natCeil_abs`: `|⌊a⌋ + 1| ≤ ⌈|a|⌉₊` when `Int.fract a ≠ 0`.
* `Int.abs_floor_sub_floor_sub_lt`: `|(⌊b⌋ - ⌊a⌋) - (b - a)| < 1`, for any `a` and `b`.
* `Int.abs_floor_sub_floor_le_one`: `|⌊b⌋ - ⌊a⌋| ≤ 1` when `|b - a| ≤ 1`.
* `Int.abs_le_abs_floor_add_ite`: the endpoint of the unit cell `[⌊a⌋, ⌊a⌋ + 1]` farther from
  zero dominates `a` in absolute value.
* `Int.abs_floor_mul_natCast_le`: for `w ∈ [-1, 1]` and a natural number `n`,
  `|⌊w * n⌋| ≤ n`.
* `Int.abs_floor_mul_natCast_div_natCast_sub_le`: for `0 < n`, `⌊w * n⌋ / n` is within `1 / n`
  of `w`.
-/

public section

namespace Int

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]

/-- In an ordered ring with a floor, the integer part `⌊a⌋` has absolute value at most
`⌈|a|⌉₊`. -/
theorem natAbs_floor_le_natCeil_abs (a : R) : ⌊a⌋.natAbs ≤ ⌈|a|⌉₊ := by
  have h := Nat.le_ceil |a|
  have h₁ : -(⌈|a|⌉₊ : ℤ) ≤ ⌊a⌋ :=
    le_floor.2 (by push_cast; exact (neg_le_neg h).trans (neg_abs_le a))
  have h₂ : ⌊a⌋ ≤ (⌈|a|⌉₊ : ℤ) := by
    exact_mod_cast (floor_le a).trans ((le_abs_self a).trans h)
  omega

/-- In an ordered ring with a floor, if `a` is not an integer then the integer `⌊a⌋ + 1` just
above it has absolute value at most `⌈|a|⌉₊`. -/
theorem natAbs_floor_add_one_le_natCeil_abs {a : R} (ha : fract a ≠ 0) :
    (⌊a⌋ + 1).natAbs ≤ ⌈|a|⌉₊ := by
  have h := Nat.le_ceil |a|
  have h₁ : -(⌈|a|⌉₊ : ℤ) ≤ ⌊a⌋ :=
    le_floor.2 (by push_cast; exact (neg_le_neg h).trans (neg_abs_le a))
  have h₂ : (⌊a⌋ : R) < a := (floor_le a).lt_of_ne fun h ↦ ha (by rw [fract, h, sub_self])
  have h₃ : ⌊a⌋ < (⌈|a|⌉₊ : ℤ) := by exact_mod_cast h₂.trans_le ((le_abs_self a).trans h)
  omega

/-- The difference of two floors differs from the difference of the arguments by less than one:
`|(⌊b⌋ - ⌊a⌋) - (b - a)| < 1`, for any `a` and `b`. -/
theorem abs_floor_sub_floor_sub_lt (a b : R) : |((⌊b⌋ - ⌊a⌋ : ℤ) : R) - (b - a)| < 1 := by
  have h : ((⌊b⌋ - ⌊a⌋ : ℤ) : R) - (b - a) = fract a - fract b := by
    rw [fract, fract]
    push_cast
    abel
  rw [h]
  exact abs_sub_lt_of_nonneg_of_lt (fract_nonneg a) (fract_lt_one a) (fract_nonneg b)
    (fract_lt_one b)

/-- Points at distance at most one have floors at distance at most one. -/
theorem abs_floor_sub_floor_le_one {a b : R} (h : |b - a| ≤ 1) : |⌊b⌋ - ⌊a⌋| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.1 h
  have hlo : ⌊a⌋ - 1 ≤ ⌊b⌋ := by
    rw [← floor_sub_one]
    exact floor_mono (sub_le_comm.1 h₂)
  have hhi : ⌊b⌋ ≤ ⌊a⌋ + 1 := by
    rw [← floor_add_one]
    exact floor_mono (sub_le_iff_le_add'.1 h₁)
  exact abs_le.2 ⟨by omega, by omega⟩

/-- The endpoint of the unit cell `[⌊a⌋, ⌊a⌋ + 1]` farther from zero, `⌊a⌋ + 1` when
`0 ≤ ⌊a⌋` and `⌊a⌋` otherwise, dominates `a` in absolute value. -/
theorem abs_le_abs_floor_add_ite (a : R) :
    |a| ≤ |((⌊a⌋ + if 0 ≤ ⌊a⌋ then 1 else 0 : ℤ) : R)| := by
  split_ifs with h
  · have h0 : (0 : R) ≤ ⌊a⌋ := by exact_mod_cast h
    push_cast
    rw [abs_of_nonneg (h0.trans (floor_le a)), abs_of_nonneg (add_nonneg h0 zero_le_one)]
    exact (lt_floor_add_one a).le
  · have h0 : (⌊a⌋ : R) + 1 ≤ 0 := by exact_mod_cast (show ⌊a⌋ + 1 ≤ 0 by omega)
    have h0' : (⌊a⌋ : R) < 0 := by exact_mod_cast (show ⌊a⌋ < 0 by omega)
    rw [add_zero, abs_of_neg ((lt_floor_add_one a).trans_le h0), abs_of_neg h0']
    exact neg_le_neg (floor_le a)

/-- In an ordered ring with a floor, for `w ∈ [-1, 1]` and a natural number `n`, the integer
`⌊w * n⌋` lies in `[-n, n]`. -/
theorem abs_floor_mul_natCast_le {w : R} (hw : w ∈ Set.Icc (-1 : R) 1) (n : ℕ) :
    |⌊w * n⌋| ≤ n := by
  have hn : (0 : R) ≤ n := n.cast_nonneg
  have hlow : -(n : R) ≤ w * n := by
    simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right hw.1 hn
  have hup : w * n ≤ n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw.2 hn
  have hflow : -(n : ℤ) ≤ ⌊w * n⌋ := le_floor.2 (by push_cast; exact hlow)
  have hfup : ⌊w * n⌋ ≤ n := by exact_mod_cast (floor_le (w * n)).trans hup
  exact abs_le.2 ⟨hflow, hfup⟩

/-- In an ordered field with a floor, for a positive natural number `n`, the fraction
`⌊w * n⌋ / n` is within `1 / n` of `w`. -/
theorem abs_floor_mul_natCast_div_natCast_sub_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K] (w : K) {n : ℕ} (hn : 0 < n) :
    |(⌊w * n⌋ : K) / n - w| ≤ 1 / n := by
  have hP : (0 : K) < n := by exact_mod_cast hn
  have hfl := floor_le (w * n)
  have hlt := lt_floor_add_one (w * n)
  have heq : (⌊w * n⌋ : K) / n - w = ((⌊w * n⌋ : K) - w * n) / n := by
    rw [sub_div, mul_div_cancel_right₀ _ hP.ne']
  rw [heq, abs_div, abs_of_pos hP, div_le_div_iff_of_pos_right hP, abs_le]
  constructor <;> linarith

end Int
