/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.PriestSum.Basic
import Mathlib.Algebra.Group.Subgroup.Order
import TauCeti.Algebra.Order.BigOperators.Group.Multiset
import TauCeti.Algebra.Order.Group.ZMultiples
import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.StandardModel

/-!
# The error of Priest's doubly compensated summation

Let `rnd` round to nearest in a floating-point format of radix two, with unit roundoff `u`, any tie
rule and gradual underflow. This file proves that Priest's doubly compensated sum of `n` numbers
of the format, sorted by decreasing magnitude, has relative error at most `2u` when
`n ≤ 2 ^ (p - 3)` and no operation overflows. Unlike the bounds for recursive, Kahan's and
cascaded summation, which involve `∑ |xᵢ|`, this one is relative to the sum itself, so it holds
however much the terms cancel.

The proof rests on two facts. First, let `e` be the exponent of the current term `x`. As the
terms decrease in magnitude, the running sum `s`, the correction `c` and all the intermediate
results of a step are integer multiples of the unit in the last place at `e`. This makes the first
subtraction of each of the three Fast2Sums of the step exact, although `x` may be much larger than
`c`, so the only rounding error that a step makes in the corrected sum `s + c` is that of
`z = ∘(w + v)`. Second, `w + v` is itself a number, and that error is `0`, unless
`|x| ≤ 2u |s + c|`. From the first inexact step on, the corrected sum thus dominates all the terms
that remain, and the sum of the errors, each at most `2u²` times the corrected sum before the step,
is small compared with the final sum.

The radix two is needed: in radix ten with `p = 4`, the algorithm returns `1642` for the sorted
terms `9998, 9998, -9939, -8417`, whose sum is `1640`, and `2 > 2u · 1640 = 1.64`.

## Main results

* `TauCeti.FloatingPointFormat.abs_priestSum_sub_sum_le`: the error is at most `2u |∑ xᵢ|`.

## References

* D. M. Priest, *On Properties of Floating Point Arithmetics: Numerical Stability and the Cost of
  Accurate Computations*, PhD thesis, University of California at Berkeley, 1992.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, p. 97.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Theorem 5.6, p. 181.
-/

public section

namespace TauCeti

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {rnd : ℝ → ℝ}

/-! ### One step

The grid of the exponent `e` is `AddSubgroup.zmultiples (F.value 1 e)`, the group of integer
multiples of the unit in the last place at `e`. -/

/-- In radix two the unit in the last place at `e` is `u 2 ^ (e + 1)`. -/
private theorem value_one_eq (hβ : F.radix = 2) (e : ℤ) :
    F.value 1 e = F.unitRoundoff .nearest * (F.radix : ℝ) ^ (e + 1) := by
  rw [← F.two_mul_unitRoundoff_nearest_mul_radix_zpow, zpow_add_one₀ F.radix_pos.ne', hβ,
    Nat.cast_ofNat]
  ring

/-- The state `p = (s, c)` between two steps: `s` and `c` are numbers on the grid of the exponent
`e`, and `c` is at most a rounding error of `s`. -/
private structure PriestState (F : FloatingPointFormat) (e : ℤ) (p : ℝ × ℝ) : Prop where
  fst_mem : p.1 ∈ F.numbers
  snd_mem : p.2 ∈ F.numbers
  fst_grid : p.1 ∈ AddSubgroup.zmultiples (F.value 1 e)
  snd_grid : p.2 ∈ AddSubgroup.zmultiples (F.value 1 e)
  abs_snd_le : |p.2| ≤ F.unitRoundoff .nearest * |p.1|

/-- The error of an addition of two numbers, relative to the rounded and to the exact sum. -/
private theorem abs_add_sub_round_le (h : F.IsRoundToNearest rnd) {a b : ℝ} (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) (hΩ : |a + b| ≤ F.maxFinite) :
    |a + b - rnd (a + b)| ≤ F.unitRoundoff .nearest * |rnd (a + b)| ∧
      |a + b - rnd (a + b)| ≤ F.unitRoundoff .nearest * |a + b| :=
  have ⟨h₁, h₂⟩ := h.hasRelativeError_add ha hb hΩ
  ⟨h₂.abs_sub_le, abs_sub_comm (rnd (a + b)) _ ▸ h₁.abs_sub_le⟩

/-- The first Fast2Sum of a step returns a sum that does not exceed the running sum, unless the
correction is `0`. -/
private theorem PriestState.snd_eq_zero_or (h : F.IsRoundToNearest rnd) (hβ : F.radix = 2) {e : ℤ}
    {p : ℝ × ℝ} (hp : PriestState F e p) {x : ℝ}
    (hxe : x ∈ AddSubgroup.zmultiples (F.value 1 e)) (hlt : |x| < (F.radix : ℝ) ^ (e + 1)) :
    p.2 = 0 ∨ |rnd (p.2 + x)| ≤ |p.1| := by
  refine or_iff_not_imp_left.2 fun h0 ↦ h.abs_round_le (F.abs_mem_numbers_iff.2 hp.fst_mem) ?_
  have hu := F.unitRoundoff_pos .nearest
  have hu₄ := F.unitRoundoff_nearest_le_one_div_four
  have hc := (le_of_mem_zmultiples (F.value_pos.2 one_pos) (abs_mem_iff.2 hp.snd_grid)
    (abs_pos.2 h0)).trans hp.abs_snd_le
  have hx := abs_add_value_one_le_of_mem_zmultiples hxe hlt
  rw [value_one_eq hβ] at hc hx
  have hs : (F.radix : ℝ) ^ (e + 1) ≤ |p.1| := le_of_mul_le_mul_left hc hu
  have := abs_add_le p.2 x
  nlinarith [hp.abs_snd_le]

/-- The third Fast2Sum of a step has a first operand at least as large as the second, or `0`. -/
private theorem eq_zero_or_abs_round_add_le (h : F.IsRoundToNearest rnd) (hβ : F.radix = 2)
    {s y w v : ℝ} (hs : s ∈ F.numbers) (hy : y ∈ F.numbers)
    (hw : |w| ≤ F.unitRoundoff .nearest * |y|) (hv : v = s + y - rnd (s + y))
    (hv' : |v| ≤ F.unitRoundoff .nearest * |rnd (s + y)|) (hsy : w = 0 ∨ |y| ≤ |s|) :
    rnd (s + y) = 0 ∨ |rnd (w + v)| ≤ |rnd (s + y)| := by
  refine or_iff_not_imp_left.2 fun h0 ↦
    h.abs_round_le (F.abs_mem_numbers_iff.2 (h.mem_numbers _)) ?_
  have hu := F.unitRoundoff_pos .nearest
  have hu₄ := F.unitRoundoff_nearest_le_one_div_four
  have ht := abs_nonneg (rnd (s + y))
  have hwv := abs_add_le w v
  rcases hsy with rfl | hsy
  · rw [zero_add]
    nlinarith
  rcases le_or_gt |y| |rnd (s + y)| with hyt | hyt
  · nlinarith
  -- massive cancellation: `s + y` is a number, a nonzero multiple of the quantum of `y`
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact (abs_nonneg _).not_gt (by simpa using hyt)
  have hgrid : s + y ∈ AddSubgroup.zmultiples (F.value 1 (F.exponent y)) :=
    add_mem (mem_zmultiples_value_one_of_le_exponent hs fun _ ↦ exponent_mono hy0 hsy)
      (mem_zmultiples_value_one_of_le_exponent hy fun _ ↦ le_rfl)
  have hle : |s + y| ≤ |y| := by
    by_contra! hlt
    exact (h.le_abs_round (F.abs_mem_numbers_iff.2 hy) hlt.le).not_gt hyt
  have hylt := F.abs_lt_radix_zpow_exponent_add_one y
  have hsum : rnd (s + y) = s + y := h.eq_of_mem <| by
    simpa using sub_mem_numbers_of_abs_sub_le_min hs (F.neg_mem_numbers_iff.2 hy)
      (by simpa using ⟨hle.trans hsy, hle⟩)
  rw [hsum] at hv h0 ⊢
  rw [hv, sub_self, add_zero]
  have hunit := le_of_mem_zmultiples (F.value_pos.2 one_pos) (abs_mem_iff.2 hgrid) (abs_pos.2 h0)
  rw [value_one_eq hβ] at hunit
  exact hw.trans ((mul_le_mul_of_nonneg_left hylt.le hu.le).trans hunit)

/-- The size of the only rounding error of a step, in terms of the corrected sum `s + c` before
it, when that error is large enough to compare with the term `x`. -/
private theorem abs_add_le_of_abs_le {u s c x w v : ℝ} (hu : 0 ≤ u) (hu₈ : u ≤ 1 / 8)
    (hc : |c| ≤ u * |s|) (hw : |w| ≤ u * |c + x|) (hv : |v| ≤ u * |s + (c + x - w)|)
    (hx : |x| ≤ |w + v|) : |w + v| ≤ 2 * u * |s + c| := by
  have h₁ : |s| ≤ |s + c| + |c| := by simpa using abs_sub (s + c) c
  have h₂ := abs_add_le c x
  have h₃ : |s + (c + x - w)| ≤ |s + c| + |x| + |w| := by
    rw [show s + (c + x - w) = s + c + x - w by ring]
    exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
  have h₄ := abs_add_le w v
  have hC : |c| ≤ 8 / 7 * (u * |s + c|) := by
    have := mul_le_mul_of_nonneg_left h₁ hu
    have := mul_le_mul_of_nonneg_right hu₈ (abs_nonneg c)
    linarith
  have h₅ := mul_le_mul_of_nonneg_left h₂ hu
  have h₆ := mul_le_mul_of_nonneg_left h₃ hu
  have h₇ := mul_le_mul_of_nonneg_right hu₈ (abs_nonneg c)
  have h₈ := mul_le_mul_of_nonneg_right hu₈ (abs_nonneg x)
  have h₉ := mul_le_mul_of_nonneg_right hu₈ (abs_nonneg w)
  have h₀ := mul_nonneg hu (abs_nonneg (s + c))
  linarith

/-- The first two Fast2Sums `(y, w)` and `(t, v)` of a step: their first subtractions are exact,
`w`, `v` and `t` lie on the grid of the state, `w` and `v` are at most rounding errors, and
`∘(w + v)` does not exceed `t` in magnitude unless `t = 0`. -/
private theorem PriestState.fastTwoSum_bounds (h : F.IsRoundToNearest rnd) (hβ : F.radix = 2)
    {e : ℤ} (hlo : F.emin ≤ e) (hhi : e ≤ F.emax) {p : ℝ × ℝ} (hp : PriestState F e p) {x : ℝ}
    (hx : x ∈ F.numbers) (hxe : x ∈ AddSubgroup.zmultiples (F.value 1 e))
    (hlt : |x| < (F.radix : ℝ) ^ (e + 1)) (hΩ : ∀ z ∈ priestStepArgs rnd p x, |z| ≤ F.maxFinite)
    {y w t v : ℝ} (hyw : fastTwoSum rnd p.2 x = (y, w)) (htv : fastTwoSum rnd p.1 y = (t, v)) :
    (y - p.2 ∈ F.numbers ∧ t - p.1 ∈ F.numbers) ∧
      (w ∈ AddSubgroup.zmultiples (F.value 1 e) ∧ v ∈ AddSubgroup.zmultiples (F.value 1 e) ∧
        t ∈ AddSubgroup.zmultiples (F.value 1 e)) ∧
      (|w + v| ≤ F.maxFinite ∧ |t + rnd (w + v)| ≤ F.maxFinite) ∧
      |w| ≤ F.unitRoundoff .nearest * |p.2 + x| ∧
      |v| ≤ F.unitRoundoff .nearest * |p.1 + (p.2 + x - w)| ∧ (t = 0 ∨ |rnd (w + v)| ≤ |t|) := by
  have hβ₃ : F.radix ≤ 3 := by omega
  have hcy := hp.snd_eq_zero_or h hβ hxe hlt
  have hyx : p.2 = 0 → rnd (p.2 + x) = x := fun h0 ↦ by rw [h0, zero_add, h.eq_of_mem hx]
  obtain rfl : rnd (p.2 + x) = y := by simpa using congrArg Prod.fst hyw
  obtain rfl : rnd (p.1 + rnd (p.2 + x)) = t := by simpa using congrArg Prod.fst htv
  have hy := h.mem_numbers (p.2 + x)
  have hye := h.round_mem_zmultiples_value_one hhi (add_mem hp.snd_grid hxe)
  have hte := h.round_mem_zmultiples_value_one hhi (add_mem hp.fst_grid hye)
  -- the first subtraction of each of the two Fast2Sums is exact
  have hsub₁ := h.round_add_sub_mem_numbers_of_eq_mul_quantum hβ₃ hp.snd_mem hx fun h0 ↦
    exists_int_mul_quantum_of_mem_zmultiples_value_one hlo hp.snd_grid h0 hlt
  have hsub₂ : rnd (p.1 + rnd (p.2 + x)) - p.1 ∈ F.numbers := by
    rcases hcy with h0 | hle
    · refine h.round_add_sub_mem_numbers_of_eq_mul_quantum hβ₃ hp.fst_mem hy fun hy0 ↦
        exists_int_mul_quantum_of_mem_zmultiples_value_one hlo hp.fst_grid hy0 ?_
      rwa [hyx h0]
    · exact h.round_add_sub_mem_numbers hβ₃ hp.fst_mem hy
        (.inr (or_iff_not_imp_left.2 fun h0 ↦ exponent_mono h0 hle))
  simp only [mem_priestStepArgs_iff, forall_eq_or_imp, forall_eq] at hΩ
  obtain ⟨hΩ₁, -, -, hΩ₂, -, -, hΩ₃, hΩ₄, -, -⟩ := hΩ
  rw [← fastTwoSum_snd rnd p.2 x, add_comm _ p.1, ← fastTwoSum_snd rnd p.1, hyw, htv] at hΩ₃ hΩ₄
  rw [add_comm _ p.1] at hΩ₂
  obtain rfl := (congrArg Prod.snd hyw).symm.trans
    (fastTwoSum_snd_of_sub_mem_numbers h hp.snd_mem hx hsub₁)
  obtain rfl := (congrArg Prod.snd htv).symm.trans
    (fastTwoSum_snd_of_sub_mem_numbers h hp.fst_mem hy hsub₂)
  have hw := abs_add_sub_round_le h hp.snd_mem hx hΩ₁
  have hv := abs_add_sub_round_le h hp.fst_mem hy hΩ₂
  exact ⟨⟨hsub₁, hsub₂⟩, ⟨sub_mem (add_mem hp.snd_grid hxe) hye,
    sub_mem (add_mem hp.fst_grid hye) hte, hte⟩, ⟨hΩ₃, hΩ₄⟩, hw.2, by simpa using hv.2,
    eq_zero_or_abs_round_add_le h hβ hp.fst_mem hy hw.1 rfl hv.1
      (hcy.imp_left fun h0 ↦ by rw [hyx h0, h0, zero_add, sub_self])⟩

/-- **One step of Priest's summation.** The corrected sum `s + c` is updated by the term `x` with an
error of at most `2u² |s + c|`, and exactly unless `|x| ≤ 2u |s + c|`. -/
private theorem PriestState.step (h : F.IsRoundToNearest rnd) (hβ : F.radix = 2)
    (hu₈ : F.unitRoundoff .nearest ≤ 1 / 8) {e : ℤ} (hlo : F.emin ≤ e) (hhi : e ≤ F.emax)
    {p : ℝ × ℝ} (hp : PriestState F e p) {x : ℝ} (hx : x ∈ F.numbers)
    (hxe : x ∈ AddSubgroup.zmultiples (F.value 1 e)) (hlt : |x| < (F.radix : ℝ) ^ (e + 1))
    (hΩ : ∀ z ∈ priestStepArgs rnd p x, |z| ≤ F.maxFinite) :
    PriestState F e (priestStep rnd p x) ∧
      |(priestStep rnd p x).1 + (priestStep rnd p x).2 - (p.1 + p.2 + x)| ≤
        2 * F.unitRoundoff .nearest ^ 2 * |p.1 + p.2| ∧
      ((priestStep rnd p x).1 + (priestStep rnd p x).2 = p.1 + p.2 + x ∨
        |x| ≤ 2 * F.unitRoundoff .nearest * |p.1 + p.2|) := by
  have hu := (F.unitRoundoff_pos .nearest).le
  obtain ⟨y, w, hyw⟩ : ∃ y w, fastTwoSum rnd p.2 x = (y, w) := ⟨_, _, rfl⟩
  obtain ⟨t, v, htv⟩ : ∃ t v, fastTwoSum rnd p.1 y = (t, v) := ⟨_, _, rfl⟩
  obtain ⟨⟨hsub₁, hsub₂⟩, ⟨hwe, hve, hte⟩, ⟨hΩ₁, hΩ₂⟩, hwle, hvle, htz⟩ :=
    hp.fastTwoSum_bounds h hβ hlo hhi hx hxe hlt hΩ hyw htv
  have ht : t ∈ F.numbers := by
    simpa only [← fastTwoSum_fst, htv] using h.mem_numbers (p.1 + y)
  have hz := h.mem_numbers (w + v)
  have hze := h.round_mem_zmultiples_value_one hhi (add_mem hwe hve)
  have hse := h.round_mem_zmultiples_value_one hhi (add_mem hte hze)
  -- the third Fast2Sum
  have hsub : rnd (t + rnd (w + v)) - t ∈ F.numbers :=
    h.round_add_sub_mem_numbers (by omega) ht hz
      (htz.imp_right fun hle ↦ or_iff_not_imp_left.2 fun h0 ↦ exponent_mono h0 hle)
  have hstep : priestStep rnd p x =
      (rnd (t + rnd (w + v)), t + rnd (w + v) - rnd (t + rnd (w + v))) := by
    simp only [priestStep_eq_fastTwoSum, hyw, htv]
    exact Prod.ext (fastTwoSum_fst _ _ _) (fastTwoSum_snd_of_sub_mem_numbers h ht hz hsub)
  have hsub₃ : (priestStep rnd p x).1 - t ∈ F.numbers := by rwa [hstep]
  refine ⟨hstep ▸ ⟨h.mem_numbers _, h.add_sub_mem_numbers ht hz, hse,
    sub_mem (add_mem hte hze) hse, (abs_add_sub_round_le h ht hz hΩ₂).1⟩, ?_⟩
  have hsum := priestStep_add_of_sub_mem_numbers h hp.fst_mem hp.snd_mem hx hyw htv hsub₁ hsub₂
    hsub₃
  rcases eq_or_ne (rnd (w + v)) (w + v) with heq | hne
  · rw [heq, sub_self, add_zero] at hsum
    exact ⟨by rw [hsum, sub_self, abs_zero]; positivity, .inl hsum⟩
  -- the step is inexact, so `w + v` is not a number and dominates `x`
  have hxle : |x| ≤ |w + v| := by
    by_contra! hlt'
    exact hne (h.eq_of_mem (mem_numbers_of_mem_zmultiples_value_one hlo hhi (add_mem hwe hve)
      (hlt'.trans hlt)))
  have hwv := abs_add_le_of_abs_le hu hu₈ hp.abs_snd_le hwle hvle hxle
  refine ⟨?_, .inr (hxle.trans hwv)⟩
  linarith [abs_priestStep_add_sub_le h hp.fst_mem hp.snd_mem hx hyw htv hsub₁ hsub₂ hsub₃ hΩ₁,
    mul_le_mul_of_nonneg_left hwv hu]

/-! ### All steps -/

private theorem PriestState.mono {d e : ℤ} (hde : d ≤ e) {p : ℝ × ℝ} (hp : PriestState F e p) :
    PriestState F d p where
  __ := hp
  fst_grid := zmultiples_value_one_anti hde hp.fst_grid
  snd_grid := zmultiples_value_one_anti hde hp.snd_grid

/-- The accumulated rounding error of `m + 1` steps while the corrected sum stays below `2 M`: `E`
is the corrected sum before the first step, `E'` the one after it, `E''` the last one, `x` the
first term and `R` the sum of the `m` others. -/
private theorem abs_sub_le_of_step {u m x X M E E' E'' R : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hx : |x| ≤ X) (hEM : |E| + (m + 1) * (X + 4 * u ^ 2 * M) ≤ 2 * M)
    (hstep : |E' - (E + x)| ≤ 2 * u ^ 2 * |E|)
    (h : |E'| + m * (X + 4 * u ^ 2 * M) ≤ 2 * M → |E'' - (E' + R)| ≤ m * (4 * u ^ 2 * M)) :
    |E'' - (E + (x + R))| ≤ (m + 1) * (4 * u ^ 2 * M) := by
  have hX := (abs_nonneg x).trans hx
  have hE : |E| ≤ 2 * M := le_trans (le_add_of_nonneg_right (by positivity)) hEM
  have hstep' : |E' - (E + x)| ≤ 4 * u ^ 2 * M := by
    linarith [mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * u ^ 2)]
  have hE' : |E'| ≤ |E| + |x| + |E' - (E + x)| := by
    simpa using abs_add_three E x (E' - (E + x))
  have := h (by linarith)
  calc |E'' - (E + (x + R))| = |E'' - (E' + R) + (E' - (E + x))| := by ring_nf
    _ ≤ (m + 1) * (4 * u ^ 2 * M) := (abs_add_le _ _).trans (by linarith)

/-- When the corrected sum `E` dominates the sum `R` of the `m` remaining terms, the bound of the
accumulated rounding errors in terms of `E` is one in terms of the total `E + R`. -/
private theorem abs_sub_le_of_dominant {u m E E' R : ℝ} (hu : 0 ≤ u) (hu₈ : u ≤ 1 / 8)
    (hmu : m * u ≤ 1 / 8) (hR : |R| ≤ m * (2 * u * |E|))
    (h : |E| + m * (2 * u * |E| + 4 * u ^ 2 * |E|) ≤ 2 * |E| →
      |E' - (E + R)| ≤ m * (4 * u ^ 2 * |E|)) :
    |E' - (E + R)| ≤ 2 / 3 * u * |E + R| := by
  have hE := abs_nonneg E
  have h₁ : m * u * |E| ≤ 1 / 8 * |E| := by gcongr
  have h₂ : m * u * |E| * u ≤ 1 / 8 * |E| * u := by gcongr
  have h₃ : |E| * u ≤ |E| * (1 / 8) := by gcongr
  have h₄ : |E| ≤ |E + R| + |R| := by simpa using abs_sub (E + R) R
  have h₅ : 3 / 4 * |E| * u ≤ |E + R| * u := by gcongr; linarith
  linarith [h (by linarith)]

/-- The state `q` after all terms of `xs`, from a state `p` on the grid of the terms: the last
correction is at most a rounding error, the accumulated errors are small while the corrected sum
stays below `2 M`, and they are always small compared with the exact sum. -/
private theorem PriestState.foldl (h : F.IsRoundToNearest rnd) (hβ : F.radix = 2)
    (hu₈ : F.unitRoundoff .nearest ≤ 1 / 8) (xs : List ℝ) {e : ℤ} (hlo : F.emin ≤ e)
    (hhi : e ≤ F.emax) {p : ℝ × ℝ} (hp : PriestState F e p) (hxs : ∀ x ∈ xs, x ∈ F.numbers)
    (hlt : ∀ x ∈ xs, |x| < (F.radix : ℝ) ^ (e + 1)) (hsorted : xs.Pairwise fun a b ↦ |b| ≤ |a|)
    (hn : (xs.length : ℝ) * F.unitRoundoff .nearest ≤ 1 / 8)
    (hΩ : ∀ (i : ℕ) (hi : i < xs.length),
      ∀ z ∈ priestStepArgs rnd ((xs.take i).foldl (priestStep rnd) p) xs[i], |z| ≤ F.maxFinite) :
    let q := xs.foldl (priestStep rnd) p
    let u := F.unitRoundoff .nearest
    |q.2| ≤ u * |q.1| ∧
      (∀ X M : ℝ, 0 ≤ M → (∀ x ∈ xs, |x| ≤ X) →
        |p.1 + p.2| + xs.length * (X + 4 * u ^ 2 * M) ≤ 2 * M →
        |q.1 + q.2 - (p.1 + p.2 + xs.sum)| ≤ xs.length * (4 * u ^ 2 * M)) ∧
      |q.1 + q.2 - (p.1 + p.2 + xs.sum)| ≤ 2 / 3 * u * |p.1 + p.2 + xs.sum| := by
  have hu := (F.unitRoundoff_pos .nearest).le
  induction xs generalizing e p with
  | nil =>
    refine ⟨hp.abs_snd_le, fun X M _ _ _ ↦ by simp, ?_⟩
    simp only [List.foldl_nil, List.sum_nil, add_zero, sub_self, abs_zero]
    positivity
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsorted
    simp only [List.forall_mem_cons] at hxs hlt
    rw [List.length_cons, Nat.cast_add_one] at hn
    -- pass to the grid of `x`
    have hx0 : x ∈ AddSubgroup.zmultiples (F.value 1 (min e (F.exponent x))) :=
      mem_zmultiples_value_one_of_le_exponent hxs.1 fun _ ↦ min_le_right _ _
    have hxlt : |x| < (F.radix : ℝ) ^ (min e (F.exponent x) + 1) := by
      rcases min_choice e (F.exponent x) with he | he <;> rw [he]
      · exact hlt.1
      · exact F.abs_lt_radix_zpow_exponent_add_one x
    replace hlo : F.emin ≤ min e (F.exponent x) := le_min hlo (F.emin_le_exponent x)
    replace hhi : min e (F.exponent x) ≤ F.emax := (min_le_left _ _).trans hhi
    -- the overflow hypotheses of the first step and of the remaining ones
    have hΩ₀ := hΩ 0 (by simp)
    have hΩ' (i : ℕ) (hi : i < xs.length) := hΩ (i + 1) (by simpa using hi)
    simp only [List.take_zero, List.foldl_nil, List.getElem_cons_zero] at hΩ₀
    simp only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ] at hΩ'
    obtain ⟨hstate, hδ, herr⟩ := (hp.mono (min_le_left e (F.exponent x))).step h hβ hu₈ hlo hhi
      hxs.1 hx0 hxlt hΩ₀
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih hlo hhi hstate hxs.2
      (fun y hy ↦ (hsorted.1 y hy).trans_lt hxlt) hsorted.2 (by linarith) hΩ'
    dsimp only
    rw [List.foldl_cons, List.length_cons, List.sum_cons, Nat.cast_add_one]
    generalize xs.foldl (priestStep rnd) (priestStep rnd p x) = q at *
    generalize (priestStep rnd p x).1 + (priestStep rnd p x).2 = E' at *
    generalize p.1 + p.2 = E at *
    generalize q.1 + q.2 = E'' at *
    generalize F.unitRoundoff .nearest = u at *
    have hdom (X M : ℝ) (hM : 0 ≤ M) (hX : ∀ y ∈ x :: xs, |y| ≤ X)
        (hEM : |E| + (xs.length + 1) * (X + 4 * u ^ 2 * M) ≤ 2 * M) :=
      abs_sub_le_of_step (Nat.cast_nonneg _) hM (hX x List.mem_cons_self) hEM hδ
        (ih₂ X M hM fun y hy ↦ hX y (List.mem_cons_of_mem _ hy))
    refine ⟨ih₁, hdom, ?_⟩
    rcases herr with herr | hxE
    · rwa [← add_assoc, ← herr]
    have hX : ∀ y ∈ x :: xs, |y| ≤ 2 * u * |E| :=
      List.forall_mem_cons.2 ⟨hxE, fun y hy ↦ (hsorted.1 y hy).trans hxE⟩
    have hsum : |x + xs.sum| ≤ (xs.length + 1) * (2 * u * |E|) := by
      simpa using Multiset.abs_sum_le_card_nsmul ((x :: xs : List ℝ) : Multiset ℝ)
        (by simpa using hX)
    exact abs_sub_le_of_dominant hu hu₈ hn hsum
      (hdom (2 * u * |E|) |E| (abs_nonneg E) hX)

/-- **The error of Priest's doubly compensated summation.** In radix two, let `rnd` round to
nearest with any tie rule, and let `x₀ :: xs` be numbers of the format sorted by decreasing
magnitude, at most `2 ^ (p - 3)` many. If no operation overflows, the computed sum has relative
error at most `2u`. -/
theorem abs_priestSum_sub_sum_le (h : F.IsRoundToNearest rnd) (hβ : F.radix = 2) {x₀ : ℝ}
    {xs : List ℝ} (hx₀ : x₀ ∈ F.numbers) (hxs : ∀ x ∈ xs, x ∈ F.numbers)
    (hsorted : (x₀ :: xs).Pairwise fun a b ↦ |b| ≤ |a|)
    (hn : ((xs.length + 1 : ℕ) : ℝ) ≤ (F.radix : ℝ) ^ ((F.precision : ℤ) - 3))
    (hΩ : ∀ (i : ℕ) (hi : i < xs.length),
      ∀ z ∈ priestStepArgs rnd ((xs.take i).foldl (priestStep rnd) (x₀, 0)) xs[i],
        |z| ≤ F.maxFinite) :
    |priestSum rnd x₀ xs - (x₀ + xs.sum)| ≤ 2 * F.unitRoundoff .nearest * |x₀ + xs.sum| := by
  have hu := F.unitRoundoff_pos .nearest
  have hR := F.radix_pos
  -- `2 ^ (p - 3) u = 1 / 8`
  have hnu : ((xs.length + 1 : ℕ) : ℝ) * F.unitRoundoff .nearest ≤ 1 / 8 := by
    refine (mul_le_mul_of_nonneg_right hn hu.le).trans_eq ?_
    rw [unitRoundoff_nearest, ← mul_div_assoc, ← zpow_add₀ hR.ne',
      show (F.precision : ℤ) - 3 + (1 - F.precision) = -2 by ring, hβ]
    norm_num
  rw [Nat.cast_add_one] at hnu
  have hlen : 0 ≤ (xs.length : ℝ) * F.unitRoundoff .nearest := by positivity
  have hu₈ : F.unitRoundoff .nearest ≤ 1 / 8 := by linarith
  rw [List.pairwise_cons] at hsorted
  -- the grid of `x₀`
  have hlo : F.emin ≤ min (F.exponent x₀) F.emax :=
    le_min (F.emin_le_exponent x₀) F.emin_lt_emax.le
  have hx₀lt : |x₀| < (F.radix : ℝ) ^ (min (F.exponent x₀) F.emax + 1) := by
    rcases eq_or_ne x₀ 0 with rfl | h0
    · exact abs_zero.trans_lt (zpow_pos hR _)
    · rw [min_eq_left (exponent_le_emax_of_abs_le_maxFinite h0 (F.abs_le_maxFinite hx₀))]
      exact F.abs_lt_radix_zpow_exponent_add_one x₀
  have hstate : PriestState F (min (F.exponent x₀) F.emax) (x₀, 0) :=
    ⟨hx₀, F.zero_mem_numbers, mem_zmultiples_value_one_of_le_exponent hx₀ fun _ ↦ min_le_left _ _,
      zero_mem _, by rw [abs_zero]; positivity⟩
  obtain ⟨hc, -, hE⟩ := hstate.foldl h hβ hu₈ xs hlo (min_le_right _ _) hxs
    (fun x hx ↦ (hsorted.1 x hx).trans_lt hx₀lt) hsorted.2 (by linarith) hΩ
  rw [priestSum_def]
  simp only [add_zero] at hE
  generalize xs.foldl (priestStep rnd) (x₀, 0) = q at *
  generalize F.unitRoundoff .nearest = u at *
  generalize x₀ + xs.sum = S at *
  -- the last correction is at most `(8 / 7) (13 / 12) u |S|`
  have h₁ : |q.1| ≤ |q.1 + q.2| + |q.2| := by simpa using abs_sub (q.1 + q.2) q.2
  have h₂ : |q.1 + q.2| ≤ |q.1 + q.2 - S| + |S| := by simpa using abs_add_le (q.1 + q.2 - S) S
  have h₃ : |q.1 - S| ≤ |q.1 + q.2 - S| + |q.2| := by
    simpa [add_sub_right_comm] using abs_sub (q.1 + q.2 - S) q.2
  have h₄ := mul_le_mul_of_nonneg_left h₁ hu.le
  have h₅ := mul_le_mul_of_nonneg_left h₂ hu.le
  have h₆ := mul_le_mul_of_nonneg_left hE hu.le
  have h₇ := mul_le_mul_of_nonneg_right hu₈ (abs_nonneg q.2)
  have h₈ : 0 ≤ u * |S| := by positivity
  have h₉ := mul_le_mul_of_nonneg_right hu₈ h₈
  linarith

end FloatingPointFormat

end TauCeti
