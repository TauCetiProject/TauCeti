/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Numerics.Interval.OutwardRounding
public import Mathlib.Algebra.Order.Interval.Basic
import TauCeti.NumericalAnalysis.FloatingPoint.Spacing

/-!
# Width bounds for outward rounding

Let `u = β ^ (1 - p) / 2` be the unit roundoff of rounding to nearest of a floating-point format.
At a point `z` of normal magnitude, or at a number of the format, the directed roundings `RD z`
and `RU z` are finite and `RU z - RD z ≤ 2u|z|`: they are equal on the format, and otherwise
adjacent normal numbers, whose gap is at most `β ^ (1 - p)` times the smaller magnitude. Applied at
both endpoints of an interval `[a, b]`, this bounds the width of its outward rounding
`[RD a, RU b]` by `(b - a) + 2u (|a| + |b|)`; for a sum `X + Y` of intervals in `[0, ∞)` this is
`w(X + Y) + 4u mid(X + Y)`.

The hypothesis on the points cannot be dropped: at a subnormal point the gap is the subnormal
spacing, which is not bounded by a multiple of `|z|`.

## Main results

* `TauCeti.FloatingPointFormat.IsRounding.up_sub_down_le`: `RU z - RD z ≤ 2u|z|` for `z` in the
  normal range or in the format.
* `TauCeti.FloatingPointFormat.outward_length_le`: the outward rounding of an interval with
  endpoints in the normal range or in the format is an interval of width at most
  `w(I) + 2u (|I.fst| + |I.snd|)`.
* `TauCeti.FloatingPointFormat.outward_add_length_le`: for intervals `X`, `Y` with
  `0 ≤ X.fst + Y.fst`, the outward rounding of `X + Y` has width at most
  `w(X + Y) + 4u mid(X + Y)`.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed. (2018), §12.4.1, p. 469.
-/

public section

namespace TauCeti

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {rd ru : ℝ → EReal}

/-- **Width of the rounding of a point.** For `z` in the normal range or in the format, the
directed roundings `RD z` and `RU z` are real numbers `a` and `b`, and
`b - a ≤ 2u|z|` with `u = β ^ (1 - p) / 2` the unit roundoff of rounding to nearest. -/
theorem IsRounding.up_sub_down_le (hd : F.IsRounding .down rd) (hu : F.IsRounding .up ru)
    {z : ℝ} (hz : z ∈ F.normalRange ∪ F.numbers) :
    ∃ a b : ℝ, rd z = a ∧ ru z = b ∧ b - a ≤ 2 * F.unitRoundoff .nearest * |z| := by
  by_cases hzn : z ∈ F.numbers
  · refine ⟨z, z, hd.eq_coe_of_mem hzn, hu.eq_coe_of_mem hzn, ?_⟩
    rw [sub_self]
    exact mul_nonneg (mul_nonneg zero_le_two (F.unitRoundoff_pos _).le) (abs_nonneg z)
  obtain ⟨hzm, hzΩ⟩ := F.mem_normalRange_iff.1 (hz.resolve_right hzn)
  -- `RD z < z < RU z` are numbers of the format with no number strictly between them.
  obtain ⟨l, hl, hld⟩ := hd.exists_down_eq_coe (abs_le.1 hzΩ).1
  obtain ⟨r, hr, hru⟩ := hu.exists_up_eq_coe (abs_le.1 hzΩ).2
  have hlz : l < z := lt_of_le_of_ne (EReal.coe_le_coe_iff.1 (hld.trans_le (hd.down_le z)))
    fun e ↦ hzn (e ▸ hl)
  have hzr : z < r := lt_of_le_of_ne (EReal.coe_le_coe_iff.1 ((hu.le_up z).trans_eq hru.symm))
    fun e ↦ hzn (e ▸ hr)
  have hadj : ∀ w ∈ F.numbers, ¬ (l < w ∧ w < r) := fun w hw hwb ↦ by
    rcases le_total w z with hwz | hwz
    · exact hwb.1.not_ge (EReal.coe_le_coe_iff.1 ((hd.le_down_of_mem hw hwz).trans_eq hld.symm))
    · exact hwb.2.not_ge (EReal.coe_le_coe_iff.1 (hru.trans_le (hu.up_le_of_mem hw hwz)))
  obtain ⟨-, hmz, hgap⟩ := sub_le_mul_min_abs_of_adjacent hl hr hlz hzr hzm hadj
  refine ⟨l, r, hld.symm, hru.symm, hgap.trans ?_⟩
  rw [unitRoundoff_nearest, mul_div_cancel₀ _ two_ne_zero]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (Nat.cast_nonneg _) _)
  linarith [lt_min (sub_pos.2 hlz) (sub_pos.2 hzr)]

/-- **Width of an outward-rounded interval.** If both endpoints of `I` lie in the normal range or
in the format, the outward rounding of `I` is an interval `Z` of width at most
`w(I) + 2u (|I.fst| + |I.snd|)`, with `u` the unit roundoff of rounding to nearest. -/
theorem outward_length_le (hd : F.IsRounding .down rd) (hu : F.IsRounding .up ru)
    (I : NonemptyInterval ℝ) (hlo : I.fst ∈ F.normalRange ∪ F.numbers)
    (hhi : I.snd ∈ F.normalRange ∪ F.numbers) :
    ∃ Z : NonemptyInterval ℝ, (Z : Set ℝ) = outward rd ru I ∧
      Z.length ≤ I.length + 2 * F.unitRoundoff .nearest * (|I.fst| + |I.snd|) := by
  have hΩ (z : ℝ) (hz : z ∈ F.normalRange ∪ F.numbers) : |z| ≤ F.maxFinite :=
    hz.elim (fun h ↦ (F.mem_normalRange_iff.1 h).2) F.abs_le_maxFinite
  obtain ⟨Z, hZ, hZl, hZr, -⟩ :=
    F.outward_isLeast hd hu I ⟨(abs_le.1 (hΩ _ hlo)).1, (abs_le.1 (hΩ _ hhi)).2⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hd.up_sub_down_le hu hlo
  obtain ⟨a', b', ha', hb', hab'⟩ := hd.up_sub_down_le hu hhi
  -- `RD I.fst ≥ RU I.fst - 2u|I.fst| ≥ I.fst - 2u|I.fst|`, and symmetrically at `I.snd`.
  have h1 : I.fst ≤ b := EReal.coe_le_coe_iff.1 (hb ▸ hu.le_up I.fst)
  have h2 : a' ≤ I.snd := EReal.coe_le_coe_iff.1 (ha' ▸ hd.down_le I.snd)
  have h3 : Z.fst = a := EReal.coe_eq_coe_iff.1 (hZl.trans ha)
  have h4 : Z.snd = b' := EReal.coe_eq_coe_iff.1 (hZr.trans hb')
  refine ⟨Z, hZ, ?_⟩
  rw [NonemptyInterval.length, NonemptyInterval.length, h3, h4]
  linarith

/-- **Width of a rounded sum.** For intervals `X`, `Y` with `0 ≤ X.fst + Y.fst` whose endpoint
sums lie in the normal range or in the format, the outward rounding of `X + Y` is an interval of
width at most `w(X + Y) + 4u mid(X + Y)`, with `u` the unit roundoff of rounding to nearest and
`mid(X + Y)` the midpoint of `X + Y`. -/
theorem outward_add_length_le (hd : F.IsRounding .down rd) (hu : F.IsRounding .up ru)
    (X Y : NonemptyInterval ℝ) (h : 0 ≤ (X + Y).fst)
    (hlo : (X + Y).fst ∈ F.normalRange ∪ F.numbers)
    (hhi : (X + Y).snd ∈ F.normalRange ∪ F.numbers) :
    ∃ Z : NonemptyInterval ℝ, (Z : Set ℝ) = outward rd ru ((X + Y : NonemptyInterval ℝ) : Set ℝ) ∧
      Z.length ≤ (X + Y).length +
        4 * F.unitRoundoff .nearest * (((X + Y).fst + (X + Y).snd) / 2) := by
  obtain ⟨Z, hZ, hlen⟩ := outward_length_le hd hu (X + Y) hlo hhi
  refine ⟨Z, hZ, hlen.trans_eq ?_⟩
  rw [abs_of_nonneg h, abs_of_nonneg (h.trans (X + Y).fst_le_snd)]
  ring

end FloatingPointFormat

end TauCeti
