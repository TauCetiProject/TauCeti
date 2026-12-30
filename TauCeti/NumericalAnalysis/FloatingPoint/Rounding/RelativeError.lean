/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Basic
public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Error
public import TauCeti.NumericalAnalysis.FloatingPoint.Spacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Relative error of rounding

Let `F` be a floating-point format of radix `β` and precision `p`, with least positive number
`α = F.spacing`, least positive normal number `β ^ emin = F.minNormal` and largest number
`Ω = F.maxFinite`, and let `u = F.unitRoundoff mode` be the unit roundoff, `β ^ (1 - p) / 2` for
rounding to nearest and `β ^ (1 - p)` for the directed roundings. This file bounds the error of
a rounding function `rnd` of `F`, in any of the four modes.

A real `x` with `|x| ≤ Ω` that is not a number of the format lies strictly between two adjacent
numbers `l < x < r`, and `rnd x` is one of them, a nearest one for rounding to nearest. On the
normal range the gap `r - l` is at most `β ^ (1 - p)` times the smaller of `|l|` and `|r|`, and
below the normal range it is at most `α`. The error bounds follow from these two gap estimates.

## Main results

* `TauCeti.FloatingPointFormat.IsRounding.relativeError`: on the normal range the rounded value
  `y` of `x` is finite, `y = x (1 + δ)` with `|δ| < u`, `x = y (1 + ε)` with `|ε| ≤ u`, and
  `y = x (1 + δ)` with `|δ| ≤ u / (1 + u)` for rounding to nearest.
* `TauCeti.FloatingPointFormat.IsRoundToNearest.hasRelativeError_div_one_add`: a real
  round-to-nearest function has relative error at most `u / (1 + u)` on the format and on the
  normal range.
* `TauCeti.FloatingPointFormat.IsRoundToNearest.relativeError_one_add`: if `emin < p` and
  `0 ≤ emax`, every round-to-nearest function has relative error exactly `u / (1 + u)` at
  `1 + u`; for `emin ≤ 0` this is the midpoint of the adjacent numbers `1` and `1 + 2 u`.
* `TauCeti.FloatingPointFormat.IsRounding.abs_sub_of_abs_lt_minNormal`: for `|x| < β ^ emin` the
  absolute error is at most `α / 2` for rounding to nearest and less than `α` for a directed
  rounding.
* `TauCeti.FloatingPointFormat.IsRounding.exists_relative_add_absolute`: for `|x| ≤ Ω`,
  `rnd x = x (1 + ε) + η` with `|ε| ≤ u`, `|η| ≤ β ^ emin u` and `ε η = 0`.
* `TauCeti.FloatingPointFormat.IsRounding.up_sub_down_le`: on the normal range and on the format,
  the directed roundings are finite and `RU z - RD z ≤ 2 u |z|` with `u = β ^ (1 - p) / 2`.

## References

* J.-M. Muller, N. Brunie, F. de Dinechin, C.-P. Jeannerod, M. Joldes, V. Lefèvre, G. Melquiond,
  N. Revol and S. Torres, *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Theorems 2.2 and 2.3, pp. 26–27, and (2.4), (2.5) and (2.7), pp. 28–29; §12.4.1, p. 469 (the
  gap between the directed roundings).
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, Theorems 2.2 and
  2.3, pp. 42–43.
* S. M. Rump, Verification methods: rigorous results using floating-point arithmetic,
  *Acta Numerica* 19 (2010), 287–449, (2.3), p. 302.

The bounds on the normal range, with the sharp bound for rounding to nearest, are adapted from
`abs_sub_div_le_of_le_bracket_midpoint`, `relative_rounding_bounds` and
`IsRounding.exists_eq_mul_one_add` of B. Braams, `lean-NASC`, file
`NASC/FloatingPoint/Basic.lean` (<https://github.com/bjbraams/lean-NASC>).
-/

public section

namespace TauCeti

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {mode : RoundingMode} {rnd : ℝ → EReal} {x : ℝ}

/-- Nearest rounding within the finite range incurs at most one top-binade spacing
of absolute error. -/
theorem IsRoundToNearest.abs_sub_le_value_one_emax {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd)
    (hx : |x| ≤ F.maxFinite) : |rnd x - x| ≤ F.value 1 F.emax := by
  obtain rfl | hx0 := eq_or_ne x 0
  · rw [h.eq_of_mem F.zero_mem_numbers, sub_self, abs_zero, value_def]
    rw [Int.cast_one, one_mul]
    exact (zpow_pos F.radix_pos _).le
  obtain ⟨y, -, hy, hq, -⟩ := (F.isRounding_nearest_coe h).exists_eq_coe_abs_sub_lt_quantum hx
  rw [EReal.coe_eq_coe_iff.mp hy, abs_sub_comm]
  refine hq.le.trans ?_
  rw [quantum_def, value_def, Int.cast_one, one_mul]
  have := exponent_le_emax_of_abs_le_maxFinite hx0 hx
  exact zpow_le_zpow_right₀ F.one_le_radix (by omega)

/-- The error of a value `y ∈ {l, r}` assigned to a point `l < x < r`, a nearest one for
rounding to nearest, when `r - l ≤ β ^ (1 - p) m`: it is at most `u m`, strictly less for a
directed rounding, and for rounding to nearest `(1 + u) |y - x| ≤ u (m + min (x - l) (r - x))`. -/
private theorem abs_sub_le_unitRoundoff_mul {l r y m : ℝ} (hlx : l < x) (hxr : x < r)
    (hy : y = l ∨ y = r) (hN : mode = .nearest → |y - x| ≤ x - l ∧ |y - x| ≤ r - x)
    (hgap : r - l ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * m) :
    |y - x| ≤ F.unitRoundoff mode * m ∧ (mode ≠ .nearest → |y - x| < F.unitRoundoff mode * m) ∧
      (mode = .nearest → (1 + F.unitRoundoff mode) * |y - x| ≤
        F.unitRoundoff mode * (m + min (x - l) (r - x))) := by
  by_cases hmode : mode = .nearest
  · obtain ⟨h1, h2⟩ := hN hmode
    subst hmode
    have hle : |y - x| ≤ F.unitRoundoff .nearest * m := by
      rw [unitRoundoff_nearest]
      linarith
    refine ⟨hle, fun h => absurd rfl h, fun _ => ?_⟩
    have := mul_le_mul_of_nonneg_left (le_min h1 h2) (F.unitRoundoff_pos .nearest).le
    linarith
  · have hlt : |y - x| < F.unitRoundoff mode * m := by
      rw [F.unitRoundoff_of_ne_nearest hmode]
      rcases hy with rfl | rfl
      · rw [abs_of_neg (sub_neg.2 hlx)]
        linarith
      · rw [abs_of_pos (sub_pos.2 hxr)]
        linarith
    exact ⟨hlt.le, fun _ => hlt, fun h => absurd h hmode⟩

/-- **Relative error of rounding on the normal range.** For `x` in the normal range the rounded
value `y` is finite, `y = x (1 + δ)` with `|δ| < u`, `x = y (1 + ε)` with `|ε| ≤ u`, and for
rounding to nearest, with any tie rule, `y = x (1 + δ)` with `|δ| ≤ u / (1 + u)`. -/
theorem IsRounding.relativeError (h : F.IsRounding mode rnd) (hx : x ∈ F.normalRange) :
    ∃ y : ℝ, rnd x = y ∧
      (∃ δ : ℝ, |δ| < F.unitRoundoff mode ∧ y = x * (1 + δ)) ∧
      HasRelativeError (F.unitRoundoff mode) y x ∧
      (mode = .nearest →
        HasRelativeError (F.unitRoundoff mode / (1 + F.unitRoundoff mode)) x y) := by
  have hu := F.unitRoundoff_pos mode
  by_cases hxn : x ∈ F.numbers
  · exact ⟨x, h.eq_coe_of_mem hxn, ⟨0, by rwa [abs_zero], by rw [add_zero, mul_one]⟩,
      hasRelativeError_self hu.le, fun _ => hasRelativeError_self (div_pos hu (by linarith)).le⟩
  obtain ⟨hxm, hxΩ⟩ := F.mem_normalRange_iff.1 hx
  obtain ⟨l, hl, r, hr, y, hlx, hxr, hadj, hy, hylr, hN⟩ := h.exists_adjacent hxΩ hxn
  obtain ⟨hm, hmx, hgap⟩ := sub_le_mul_min_abs_of_adjacent hl hr hlx hxr hxm hadj
  obtain ⟨hle, -, hsharp⟩ := abs_sub_le_unitRoundoff_mul hlx hxr hylr hN hgap
  have hm0 : 0 < min |l| |r| := F.minNormal_pos.trans_le hm
  have hmy : min |l| |r| ≤ |y| := by
    rcases hylr with rfl | rfl
    exacts [min_le_left _ _, min_le_right _ _]
  have hmx' : min |l| |r| < |x| := by
    linarith [lt_min (sub_pos.2 hlx) (sub_pos.2 hxr)]
  have hx0 : x ≠ 0 := abs_pos.1 (hm0.trans hmx')
  have hy0 : y ≠ 0 := abs_pos.1 (hm0.trans_le hmy)
  refine ⟨y, hy, ⟨(y - x) / x, ?_, by field_simp; ring⟩, ?_, fun hmode => ?_⟩
  · rw [abs_div, div_lt_iff₀ (abs_pos.2 hx0)]
    exact hle.trans_lt (mul_lt_mul_of_pos_left hmx' hu)
  · rw [hasRelativeError_iff_abs_sub_le hy0, abs_sub_comm]
    exact hle.trans (mul_le_mul_of_nonneg_left hmy hu.le)
  · rw [hasRelativeError_iff_abs_sub_le hx0, div_mul_eq_mul_div, le_div_iff₀ (by linarith),
      mul_comm]
    exact (hsharp hmode).trans (mul_le_mul_of_nonneg_left hmx hu.le)

/-- **Relative error `u / (1 + u)` of rounding to nearest.** A real round-to-nearest function,
with any tie rule, returns `z (1 + δ)` with `|δ| ≤ u / (1 + u)` at every number `z` of the format,
where it is exact, and at every `z` of the normal range; `u` is the unit roundoff of rounding to
nearest. -/
theorem IsRoundToNearest.hasRelativeError_div_one_add {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd)
    (hx : x ∈ F.numbers ∨ x ∈ F.normalRange) :
    HasRelativeError (F.unitRoundoff .nearest / (1 + F.unitRoundoff .nearest)) x (rnd x) := by
  rcases hx with hx | hx
  · have hu := F.unitRoundoff_pos .nearest
    rw [h.eq_of_mem hx]
    exact hasRelativeError_self (div_pos hu (by linarith)).le
  · obtain ⟨y, hy, -, -, hsharp⟩ := (F.isRounding_nearest_coe h).relativeError hx
    obtain rfl : rnd x = y := EReal.coe_eq_coe_iff.1 hy
    exact hsharp rfl

/-- **The bound `u / (1 + u)` is attained at `1 + u`.** If `emin < p` and `0 ≤ emax`, so that
`1` is a number of the format, every round-to-nearest function has relative error exactly
`u / (1 + u)` at `1 + u`, where `u` is the unit roundoff of rounding to nearest. For `emin ≤ 0`
the point `1 + u` is the midpoint of the adjacent numbers `1` and `1 + 2 u`. -/
theorem IsRoundToNearest.relativeError_one_add {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd)
    (h₀ : F.emin < F.precision) (h₁ : 0 ≤ F.emax) :
    |rnd (1 + F.unitRoundoff .nearest) - (1 + F.unitRoundoff .nearest)| /
        (1 + F.unitRoundoff .nearest) =
      F.unitRoundoff .nearest / (1 + F.unitRoundoff .nearest) := by
  have hu := F.unitRoundoff_pos .nearest
  have hone := F.one_mem_numbers h₀ h₁
  -- every number above `1` is at least `1 + quantum 1 ≥ 1 + 2 u`
  have hq : 2 * F.unitRoundoff .nearest ≤ F.quantum 1 := by
    rw [unitRoundoff_nearest, mul_div_cancel₀ _ two_ne_zero, quantum_one]
    exact zpow_le_zpow_right₀ F.one_le_radix (by linarith [le_max_right F.emin 0])
  have hsucc := (succ_eq_add_quantum hone zero_lt_one (F.one_lt_maxFinite h₁)).2
  have hle := abs_le.1 (h.abs_sub_le (1 + F.unitRoundoff .nearest) hone)
  rw [abs_of_nonpos (by linarith)] at hle
  congr 1
  have hrnd : 1 ≤ rnd (1 + F.unitRoundoff .nearest) := by linarith [hle.1]
  rcases eq_or_lt_of_le hrnd with e | e
  · rw [← e, abs_of_nonpos (by linarith)]
    ring
  · have := hsucc _ (h.mem_numbers _) e
    rw [abs_of_nonneg (by linarith)]
    linarith [hle.2]

/-- **Absolute error below the normal range.** For `|x| < β ^ emin` the rounded value `y` is
finite, `|y - x| ≤ α / 2` for rounding to nearest and `|y - x| < α` for a directed rounding. -/
theorem IsRounding.abs_sub_of_abs_lt_minNormal (h : F.IsRounding mode rnd)
    (hx : |x| < F.minNormal) :
    ∃ y : ℝ, rnd x = y ∧ (mode = .nearest → |y - x| ≤ F.spacing / 2) ∧
      (mode ≠ .nearest → |y - x| < F.spacing) := by
  by_cases hxn : x ∈ F.numbers
  · refine ⟨x, h.eq_coe_of_mem hxn, fun _ => ?_, fun _ => ?_⟩
    · rw [sub_self, abs_zero]
      exact (half_pos F.spacing_pos).le
    · rw [sub_self, abs_zero]
      exact F.spacing_pos
  have hxΩ : |x| ≤ F.maxFinite :=
    hx.le.trans ((le_abs_self _).trans (F.abs_le_maxFinite F.minNormal_mem_numbers))
  obtain ⟨l, -, r, -, y, hlx, hxr, hadj, hy, hylr, hN⟩ := h.exists_adjacent hxΩ hxn
  have hgap := sub_le_spacing_of_adjacent hlx.le hxr.le hx hadj
  rw [← F.minNormal_mul_radix_zpow, mul_comm] at hgap
  obtain ⟨hle, hlt, -⟩ := abs_sub_le_unitRoundoff_mul hlx hxr hylr hN hgap
  refine ⟨y, hy, fun hmode => ?_, fun hmode => ?_⟩
  · simpa only [hmode, mul_comm _ F.minNormal, F.minNormal_mul_unitRoundoff_nearest] using hle
  · simpa only [mul_comm _ F.minNormal, F.minNormal_mul_unitRoundoff_of_ne_nearest hmode]
      using hlt hmode

/-- **Relative-plus-absolute model.** For `|x| ≤ Ω` the rounded value `y` is finite and
`y = x (1 + ε) + η` with `|ε| ≤ u`, `|η| ≤ β ^ emin u` and `ε η = 0`: the error is relative on
the normal range and absolute below it. -/
theorem IsRounding.exists_relative_add_absolute (h : F.IsRounding mode rnd)
    (hx : |x| ≤ F.maxFinite) :
    ∃ y ε η : ℝ, rnd x = y ∧ y = x * (1 + ε) + η ∧ |ε| ≤ F.unitRoundoff mode ∧
      |η| ≤ F.minNormal * F.unitRoundoff mode ∧ ε * η = 0 := by
  have hu := F.unitRoundoff_pos mode
  rcases le_or_gt F.minNormal |x| with hn | hn
  · obtain ⟨y, hy, ⟨δ, hδ, hyδ⟩, -, -⟩ := h.relativeError (F.mem_normalRange_iff.2 ⟨hn, hx⟩)
    refine ⟨y, δ, 0, hy, by rw [add_zero, hyδ], hδ.le, ?_, mul_zero δ⟩
    rw [abs_zero]
    exact mul_nonneg F.minNormal_pos.le hu.le
  · obtain ⟨y, hy, h1, h2⟩ := h.abs_sub_of_abs_lt_minNormal hn
    refine ⟨y, 0, y - x, hy, by ring, by rw [abs_zero]; exact hu.le, ?_, zero_mul _⟩
    by_cases hmode : mode = .nearest
    · rw [hmode, F.minNormal_mul_unitRoundoff_nearest]
      exact h1 hmode
    · rw [F.minNormal_mul_unitRoundoff_of_ne_nearest hmode]
      exact (h2 hmode).le

/-- **The gap between the directed roundings.** For `z` in the normal range or in the format,
`RD z` and `RU z` are finite and `RU z - RD z ≤ 2 u |z|`, where `u = β ^ (1 - p) / 2` is the unit
roundoff of rounding to nearest. Below the normal range no such relative bound holds: there the
numbers of the format are evenly spaced by `α`, so the gap does not shrink with `|z|`. -/
theorem IsRounding.up_sub_down_le {rd ru : ℝ → EReal} (hd : F.IsRounding .down rd)
    (hu : F.IsRounding .up ru) {z : ℝ} (hz : z ∈ F.normalRange ∪ F.numbers) :
    ∃ a b : ℝ, rd z = a ∧ ru z = b ∧ b - a ≤ 2 * F.unitRoundoff .nearest * |z| := by
  by_cases hzn : z ∈ F.numbers
  · refine ⟨z, z, hd.eq_coe_of_mem hzn, hu.eq_coe_of_mem hzn, ?_⟩
    rw [sub_self]
    exact mul_nonneg (mul_nonneg zero_le_two (F.unitRoundoff_pos _).le) (abs_nonneg z)
  obtain ⟨hzm, hzΩ⟩ := F.mem_normalRange_iff.1 (hz.resolve_right hzn)
  obtain ⟨l, hl, r, hr, y, hlz, hzr, hadj, hy, hylr, -⟩ := hd.exists_adjacent hzΩ hzn
  -- `RD z` is the neighbour `l`, since `RD z ≤ z < r`
  have hyl : y = l := hylr.resolve_right fun h ↦
    hzr.not_ge (EReal.coe_le_coe_iff.1 (h ▸ hy ▸ hd.down_le z))
  -- `RU z` is a number in `[z, r]`, and no number lies strictly between `l` and `r`
  obtain ⟨w, hw, hwu⟩ := hu.exists_up_eq_coe (abs_le.1 hzΩ).2
  have hzw : z ≤ w := EReal.coe_le_coe_iff.1 (hwu ▸ hu.le_up z)
  have hwr : w = r := (EReal.coe_le_coe_iff.1 (hwu ▸ hu.up_le_of_mem hr hzr.le)).eq_or_lt
    |>.resolve_right fun h ↦ hadj w hw ⟨hlz.trans_le hzw, h⟩
  obtain ⟨-, hmz, hgap⟩ := sub_le_mul_min_abs_of_adjacent hl hr hlz hzr hzm hadj
  refine ⟨l, r, hyl ▸ hy, hwr ▸ hwu.symm, ?_⟩
  rw [unitRoundoff_nearest, mul_div_cancel₀ _ two_ne_zero]
  have hpos : 0 < min (z - l) (r - z) := lt_min (sub_pos.2 hlz) (sub_pos.2 hzr)
  exact hgap.trans (mul_le_mul_of_nonneg_left (by linarith) (zpow_nonneg F.radix_pos.le _))

end FloatingPointFormat

end TauCeti
