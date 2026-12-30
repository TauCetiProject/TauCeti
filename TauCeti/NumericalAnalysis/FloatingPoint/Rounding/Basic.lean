/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations
public import TauCeti.NumericalAnalysis.FloatingPoint.Spacing
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Rounding functions of a floating-point format

The four rounding directions of a format `F` are defined by their order or nearest-point
property, not by a digit algorithm. Rounding down returns the greatest element of
`F.extendedNumbers = 𝔽 ∪ {-∞, +∞}` (inside `EReal`) not above the input, rounding up the least
element not below it, and rounding toward zero rounds down on `x ≥ 0` and up on `x ≤ 0`. The
directed roundings therefore overflow to `⊥` or `⊤`. A round-to-nearest function is a real map
onto a nearest point of the finite set `F.numbers`, with an arbitrary tie rule; it saturates at
`±Ω` instead of overflowing.

## Main definitions

* `TauCeti.RoundingMode`: the four rounding directions.
* `TauCeti.FloatingPointFormat.extendedNumbers`: the numbers of the format with `⊥` and `⊤`.
* `TauCeti.FloatingPointFormat.IsRoundToNearest`: a nearest-point map onto the numbers.
* `TauCeti.FloatingPointFormat.IsRounding`: a rounding function for a given mode.
* `TauCeti.FloatingPointFormat.unitRoundoff`: `β ^ (1 - p) / 2` for rounding to nearest and
  `β ^ (1 - p)` for the directed modes.

## Main results

* `IsRounding.monotone_and_eq`: every rounding function is monotone and fixes the numbers.
* `exists_isRoundToNearest_of_tie_rule`: rounding to nearest with ties broken down on a prescribed
  set and up elsewhere.
* `IsRoundToNearest.eq_of_tie_up`, `IsRoundToNearest.eq_of_tie_down`: the value at the midpoint of
  two adjacent numbers when the tie is broken up or down.
* `exists_isRounding`: every mode has a rounding function, and the directed ones are unique.
* `IsRounding.mem_extendedNumbers`: every rounding function takes values in
  `F.extendedNumbers`.
* `IsRounding.down_neg`, `IsRounding.up_neg`: `RD (-x) = -RU x` and `RU (-x) = -RD x`.
* `IsRounding.faithful`: `RD x ≤ x ≤ RU x`, and every rounding function takes the value
  `RD x` or `RU x`.
* `IsRounding.exists_eq_coe_abs_sub_lt_quantum`: in every mode the
  rounding of `x` with `|x| ≤ Ω` is a number `r` with `|x - r| < quantum x` and
  `exponent x ≤ exponent r`.
* `IsRounding.le_down_of_mem`, `IsRounding.up_le_of_mem`: the maximality of `RD x` and the
  minimality of `RU x` among the numbers of the format.
* `IsRounding.exists_down_eq_coe`, `IsRounding.exists_up_eq_coe`: within `[-Ω, Ω]` the directed
  roundings take values in the numbers of the format.
* `IsRounding.down_eq_up_iff`: `RD x = RU x` exactly when `x` is a number of the format.
* `IsRoundToNearest.round_mem_zmultiples_value_one`: rounding to nearest preserves the multiples
  of the unit in the last place at each exponent `e ≤ emax`.
* `IsRoundToNearest.exists_round_value_eq`, `IsRoundToNearest.round_value_eq`: rounding to nearest
  of an integer `m ≥ β ^ p`, in units of the last place at `e`, to a multiple of the radix.
* `IsRounding.exists_adjacent`: the two neighbours of a real that is not a number, with the
  rounded value among them.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., §2.2.1, pp. 22–23,
  §2.2.2, pp. 24–25, Property 2.1, p. 25.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1996, §2.1, p. 42.
* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*, Acta
  Numerica 19 (2010), (4.2), p. 308.

The definitions of `extendedNumbers` and `IsRounding` and the monotonicity and exactness proofs
are adapted from `NASC/FloatingPoint/Basic.lean` of
[lean-NASC](https://github.com/bjbraams/lean-NASC).
-/

public section

namespace TauCeti

/-- The four rounding directions. -/
inductive RoundingMode
  /-- Rounding to a nearest number, with an arbitrary choice at ties. -/
  | nearest
  /-- Rounding downward, toward `-∞`. -/
  | down
  /-- Rounding upward, toward `+∞`. -/
  | up
  /-- Rounding toward zero. -/
  | towardZero
  deriving DecidableEq

namespace FloatingPointFormat

variable (F : FloatingPointFormat)

/-- The numbers of the format together with `-∞` and `+∞`, as a subset of `EReal`. -/
noncomputable def extendedNumbers : Set EReal := ((↑) : ℝ → EReal) '' F.numbers ∪ {⊥, ⊤}

/-- A round-to-nearest function: its values are numbers of the format, each at least as close
to the input as every number of the format. The tie rule is arbitrary, and the values never leave
`[-Ω, Ω]`. -/
def IsRoundToNearest (rnd : ℝ → ℝ) : Prop :=
  ∀ x, rnd x ∈ F.numbers ∧ ∀ t ∈ F.numbers, |rnd x - x| ≤ |t - x|

/-- `rnd` is a rounding function for `mode`: for `nearest`, the coercion of a real
round-to-nearest function; for `down`, the greatest extended number not above the input; for
`up`, the least extended number not below it; for `towardZero`, rounding down on `x ≥ 0` and up
on `x ≤ 0`. -/
def IsRounding : RoundingMode → (ℝ → EReal) → Prop
  | .nearest, rnd => ∃ r : ℝ → ℝ, F.IsRoundToNearest r ∧ ∀ x, rnd x = (r x : EReal)
  | .down, rnd => ∀ x : ℝ, IsGreatest {y ∈ F.extendedNumbers | y ≤ (x : EReal)} (rnd x)
  | .up, rnd => ∀ x : ℝ, IsLeast {y ∈ F.extendedNumbers | (x : EReal) ≤ y} (rnd x)
  | .towardZero, rnd =>
    (∀ x : ℝ, 0 ≤ x → IsGreatest {y ∈ F.extendedNumbers | y ≤ (x : EReal)} (rnd x)) ∧
      (∀ x : ℝ, x ≤ 0 → IsLeast {y ∈ F.extendedNumbers | (x : EReal) ≤ y} (rnd x))

/-- The unit roundoff: `β ^ (1 - p) / 2` for rounding to nearest, `β ^ (1 - p)` for a directed
rounding. -/
noncomputable def unitRoundoff (mode : RoundingMode) : ℝ :=
  (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) / (if mode = .nearest then 2 else 1)

/-- An extended number is the coercion of a number of the format, `⊥`, or `⊤`. -/
theorem mem_extendedNumbers_iff {y : EReal} :
    y ∈ F.extendedNumbers ↔ (∃ x ∈ F.numbers, (x : EReal) = y) ∨ y = ⊥ ∨ y = ⊤ :=
  Iff.rfl

/-- A real number is an extended number exactly when it is a number of the format. -/
@[simp] theorem coe_mem_extendedNumbers_iff {x : ℝ} :
    (x : EReal) ∈ F.extendedNumbers ↔ x ∈ F.numbers := by
  simp [mem_extendedNumbers_iff]

/-- `-∞` is an extended number. -/
@[simp] theorem bot_mem_extendedNumbers : (⊥ : EReal) ∈ F.extendedNumbers := by
  simp [mem_extendedNumbers_iff]

/-- `+∞` is an extended number. -/
@[simp] theorem top_mem_extendedNumbers : (⊤ : EReal) ∈ F.extendedNumbers := by
  simp [mem_extendedNumbers_iff]

/-- `0` is an extended number. -/
@[simp] theorem zero_mem_extendedNumbers : (0 : EReal) ∈ F.extendedNumbers :=
  (F.coe_mem_extendedNumbers_iff).2 F.zero_mem_numbers

/-- The extended numbers are symmetric under negation. -/
@[simp] theorem neg_mem_extendedNumbers_iff {y : EReal} :
    -y ∈ F.extendedNumbers ↔ y ∈ F.extendedNumbers := by
  induction y using EReal.rec with
  | bot => simp [EReal.neg_bot]
  | top => simp [EReal.neg_top]
  | coe x => rw [← EReal.coe_neg, coe_mem_extendedNumbers_iff, coe_mem_extendedNumbers_iff,
      neg_mem_numbers_iff]

/-- The extended numbers form a finite set. -/
theorem finite_extendedNumbers : F.extendedNumbers.Finite :=
  (F.finite_numbers.image _).union (Set.toFinite _)

/-- An extended number bounded below and above by reals is a number of the format. -/
theorem exists_mem_numbers_of_mem_extendedNumbers {y : EReal} (hy : y ∈ F.extendedNumbers)
    {a b : ℝ} (ha : (a : EReal) ≤ y) (hb : y ≤ (b : EReal)) :
    ∃ x ∈ F.numbers, (x : EReal) = y := by
  rcases (F.mem_extendedNumbers_iff).1 hy with h | rfl | rfl
  · exact h
  · exact ((EReal.bot_lt_coe a).not_ge ha).elim
  · exact ((EReal.coe_lt_top b).not_ge hb).elim

/-- The defining property of a round-to-nearest function. -/
theorem isRoundToNearest_iff {rnd : ℝ → ℝ} :
    F.IsRoundToNearest rnd ↔ ∀ x, rnd x ∈ F.numbers ∧ ∀ t ∈ F.numbers, |rnd x - x| ≤ |t - x| :=
  Iff.rfl

/-- A rounding function for `nearest` is the coercion of a real round-to-nearest function. -/
theorem isRounding_nearest_iff {rnd : ℝ → EReal} :
    F.IsRounding .nearest rnd ↔
      ∃ r : ℝ → ℝ, F.IsRoundToNearest r ∧ ∀ x, rnd x = (r x : EReal) :=
  Iff.rfl

/-- Rounding down returns the greatest extended number not above the input. -/
theorem isRounding_down_iff {rnd : ℝ → EReal} :
    F.IsRounding .down rnd ↔
      ∀ x : ℝ, IsGreatest {y ∈ F.extendedNumbers | y ≤ (x : EReal)} (rnd x) :=
  Iff.rfl

/-- Rounding up returns the least extended number not below the input. -/
theorem isRounding_up_iff {rnd : ℝ → EReal} :
    F.IsRounding .up rnd ↔ ∀ x : ℝ, IsLeast {y ∈ F.extendedNumbers | (x : EReal) ≤ y} (rnd x) :=
  Iff.rfl

/-- Rounding toward zero rounds down on nonnegative and up on nonpositive inputs. -/
theorem isRounding_towardZero_iff {rnd : ℝ → EReal} :
    F.IsRounding .towardZero rnd ↔
      (∀ x : ℝ, 0 ≤ x → IsGreatest {y ∈ F.extendedNumbers | y ≤ (x : EReal)} (rnd x)) ∧
        (∀ x : ℝ, x ≤ 0 → IsLeast {y ∈ F.extendedNumbers | (x : EReal) ≤ y} (rnd x)) :=
  Iff.rfl

/-- The unit roundoff as a radix power divided by `2` for rounding to nearest and by `1`
otherwise. -/
theorem unitRoundoff_def (mode : RoundingMode) :
    F.unitRoundoff mode =
      (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) / (if mode = .nearest then 2 else 1) :=
  (rfl)

/-- The unit roundoff of rounding to nearest is `β ^ (1 - p) / 2`. -/
@[simp] theorem unitRoundoff_nearest :
    F.unitRoundoff .nearest = (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) / 2 := by
  simp [unitRoundoff_def]

variable {F} in
/-- If the operation count times the nearest unit roundoff is below one, the count
fits in a significand. -/
theorem natCast_lt_radix_pow_of_mul_unitRoundoff_lt_one {m : ℕ}
    (hm : (m : ℝ) * F.unitRoundoff .nearest < 1) :
    (m : ℤ) < (F.radix : ℤ) ^ F.precision := by
  have hβ := F.radix_pos
  have h2 : (2 : ℝ) ≤ F.radix := by exact_mod_cast F.two_le_radix
  have hmul : (m : ℝ) * F.radix < 2 * (F.radix : ℝ) ^ F.precision := by
    rw [unitRoundoff_nearest, zpow_sub₀ hβ.ne', zpow_one, zpow_natCast] at hm
    field_simp at hm
    linarith
  have : (m : ℝ) < (F.radix : ℝ) ^ F.precision := by
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)]
  exact_mod_cast this

/-- With at least two digits and radix at least two, the nearest unit roundoff is
at most one quarter. -/
theorem unitRoundoff_nearest_le_one_div_four :
    F.unitRoundoff .nearest ≤ 1 / 4 := by
  have hpow := zpow_le_zpow_right₀ F.one_le_radix
    (by have := F.two_le_precision; omega : 1 - (F.precision : ℤ) ≤ -1)
  rw [zpow_neg_one] at hpow
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    (by exact_mod_cast F.two_le_radix : (2 : ℝ) ≤ F.radix)
  rw [one_div] at hinv
  rw [unitRoundoff_nearest]
  linarith

/-- The unit roundoff of a directed rounding is `β ^ (1 - p)`. -/
theorem unitRoundoff_of_ne_nearest {mode : RoundingMode} (h : mode ≠ .nearest) :
    F.unitRoundoff mode = (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) := by
  simp [unitRoundoff_def, h]

/-- The unit roundoff of rounding down is `β ^ (1 - p)`. -/
@[simp] theorem unitRoundoff_down :
    F.unitRoundoff .down = (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) :=
  F.unitRoundoff_of_ne_nearest (by decide)

/-- The unit roundoff of rounding up is `β ^ (1 - p)`. -/
@[simp] theorem unitRoundoff_up :
    F.unitRoundoff .up = (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) :=
  F.unitRoundoff_of_ne_nearest (by decide)

/-- The unit roundoff of rounding toward zero is `β ^ (1 - p)`. -/
@[simp] theorem unitRoundoff_towardZero :
    F.unitRoundoff .towardZero = (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) :=
  F.unitRoundoff_of_ne_nearest (by decide)

/-- The unit roundoff is positive. -/
theorem unitRoundoff_pos (mode : RoundingMode) : 0 < F.unitRoundoff mode := by
  rw [unitRoundoff_def]
  exact div_pos (zpow_pos F.radix_pos _) (by split_ifs <;> norm_num)

/-- The least normal number times the nearest unit roundoff is half the subnormal spacing. -/
theorem minNormal_mul_unitRoundoff_nearest :
    F.minNormal * F.unitRoundoff .nearest = F.spacing / 2 := by
  rw [unitRoundoff_nearest, ← mul_div_assoc, F.minNormal_mul_radix_zpow]

/-- Twice the nearest unit roundoff times `β ^ e` is the unit in the last place at `e`. -/
theorem two_mul_unitRoundoff_nearest_mul_radix_zpow (e : ℤ) :
    2 * F.unitRoundoff .nearest * (F.radix : ℝ) ^ e = F.value 1 e := by
  rw [unitRoundoff_nearest, mul_div_cancel₀ _ two_ne_zero, ← zpow_add₀ F.radix_pos.ne', value_def,
    Int.cast_one, one_mul]
  congr 1
  ring

/-- The least normal number times a directed unit roundoff is the subnormal spacing. -/
theorem minNormal_mul_unitRoundoff_of_ne_nearest {mode : RoundingMode} (h : mode ≠ .nearest) :
    F.minNormal * F.unitRoundoff mode = F.spacing := by
  rw [F.unitRoundoff_of_ne_nearest h, F.minNormal_mul_radix_zpow]

/-- The unit roundoff of binary64 for rounding to nearest is `2 ^ (-53)`. -/
theorem binary64_unitRoundoff : binary64.unitRoundoff .nearest = 2 ^ (-53 : ℤ) := by
  rw [unitRoundoff_nearest]
  norm_num [zpow_sub₀]

/-- The unit roundoff of binary32 for rounding to nearest is `2 ^ (-24)`. -/
theorem binary32_unitRoundoff : binary32.unitRoundoff .nearest = 2 ^ (-24 : ℤ) := by
  rw [unitRoundoff_nearest]
  norm_num [zpow_sub₀]

/-- A real-valued round-to-nearest function is a rounding function for `.nearest`. -/
theorem isRounding_nearest_coe {r : ℝ → ℝ} (h : F.IsRoundToNearest r) :
    F.IsRounding .nearest (fun x ↦ (r x : EReal)) :=
  ⟨r, h, fun _ ↦ rfl⟩

variable {F}

/-! ### Round-to-nearest functions -/

namespace IsRoundToNearest

variable {rnd : ℝ → ℝ}

/-- A round-to-nearest function takes values in the format. -/
theorem mem_numbers (h : F.IsRoundToNearest rnd) (x : ℝ) : rnd x ∈ F.numbers :=
  (h x).1

/-- A round-to-nearest value is at least as close to the input as every number. -/
theorem abs_sub_le (h : F.IsRoundToNearest rnd) (x : ℝ) {t : ℝ} (ht : t ∈ F.numbers) :
    |rnd x - x| ≤ |t - x| :=
  (h x).2 t ht

/-- Rounding one endpoint at most doubles the distance to a representable point. -/
theorem abs_sub_le_two_mul (h : F.IsRoundToNearest rnd) {a : ℝ} (ha : a ∈ F.numbers) (z : ℝ) :
    |a - rnd z| ≤ 2 * |a - z| := by
  refine (_root_.abs_sub_le a z (rnd z)).trans ?_
  rw [abs_sub_comm z, two_mul]
  exact add_le_add le_rfl (h.abs_sub_le z ha)

/-- A round-to-nearest function fixes every number of the format. -/
theorem eq_of_mem (h : F.IsRoundToNearest rnd) {x : ℝ} (hx : x ∈ F.numbers) : rnd x = x := by
  have h0 : |rnd x - x| ≤ 0 := by simpa only [sub_self, abs_zero] using h.abs_sub_le x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- A round-to-nearest function is monotone. -/
theorem monotone (h : F.IsRoundToNearest rnd) : Monotone rnd := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · rfl
  by_contra! hab
  have hx := sq_le_sq.mpr (h.abs_sub_le x (h.mem_numbers y))
  have hy := sq_le_sq.mpr (h.abs_sub_le y (h.mem_numbers x))
  nlinarith only [hx, hy, mul_pos (sub_pos.mpr hab) (sub_pos.mpr hxy)]

/-- Nearest-point rounding saturates at the upper endpoint. -/
theorem eq_maxFinite_of_le (h : F.IsRoundToNearest rnd) {x : ℝ} (hx : F.maxFinite ≤ x) :
    rnd x = F.maxFinite := by
  have hr := h.monotone hx
  rw [h.eq_of_mem F.maxFinite_mem_numbers] at hr
  exact le_antisymm (F.isGreatest_numbers.2 (h.mem_numbers x)) hr

/-- Rounding to nearest preserves an upper bound on the magnitude that is a number of the
format. -/
theorem abs_round_le (h : F.IsRoundToNearest rnd) {x t : ℝ} (ht : t ∈ F.numbers)
    (hx : |x| ≤ t) : |rnd x| ≤ t := by
  have hneg := h.monotone (neg_le_of_abs_le hx)
  have hpos := h.monotone (le_of_abs_le hx)
  rw [h.eq_of_mem (F.neg_mem_numbers_iff.2 ht)] at hneg
  rw [h.eq_of_mem ht] at hpos
  exact abs_le.2 ⟨hneg, hpos⟩

/-- Rounding to nearest preserves a lower bound on the magnitude that is a number of the
format. -/
theorem le_abs_round (h : F.IsRoundToNearest rnd) {x t : ℝ} (ht : t ∈ F.numbers)
    (hx : t ≤ |x|) : t ≤ |rnd x| := by
  rcases le_abs.1 hx with hx | hx
  · have := h.monotone hx
    rw [h.eq_of_mem ht] at this
    exact this.trans (le_abs_self _)
  · have := h.monotone (le_neg.1 hx)
    rw [h.eq_of_mem (F.neg_mem_numbers_iff.2 ht)] at this
    exact (le_neg.1 this).trans (neg_le_abs _)

/-- Nearest-point rounding saturates at the lower endpoint. -/
theorem eq_neg_maxFinite_of_le (h : F.IsRoundToNearest rnd) {x : ℝ} (hx : x ≤ -F.maxFinite) :
    rnd x = -F.maxFinite := by
  have hr := h.monotone hx
  rw [h.eq_of_mem (F.neg_mem_numbers_iff.2 F.maxFinite_mem_numbers)] at hr
  exact le_antisymm hr (F.isLeast_numbers.2 (h.mem_numbers x))

/-- A round-to-nearest value not above the input is the greatest extended number not above
the input. -/
theorem isGreatest_of_le (h : F.IsRoundToNearest rnd) {x : ℝ} (hx : rnd x ≤ x) :
    IsGreatest {y ∈ F.extendedNumbers | y ≤ (x : EReal)} (rnd x : EReal) := by
  refine ⟨⟨(F.coe_mem_extendedNumbers_iff).2 (h.mem_numbers x), EReal.coe_le_coe hx⟩, ?_⟩
  rintro y ⟨hy, hyx⟩
  rcases (F.mem_extendedNumbers_iff).1 hy with ⟨t, ht, rfl⟩ | rfl | rfl
  · have hd := h.abs_sub_le x ht
    rw [abs_of_nonpos (sub_nonpos.2 hx), abs_of_nonpos (sub_nonpos.2 (EReal.coe_le_coe_iff.1 hyx))]
      at hd
    exact EReal.coe_le_coe (by linarith)
  · exact bot_le
  · exact absurd hyx (by simp)

/-- A round-to-nearest value not below the input is the least extended number not below the
input. -/
theorem isLeast_of_ge (h : F.IsRoundToNearest rnd) {x : ℝ} (hx : x ≤ rnd x) :
    IsLeast {y ∈ F.extendedNumbers | (x : EReal) ≤ y} (rnd x : EReal) := by
  refine ⟨⟨(F.coe_mem_extendedNumbers_iff).2 (h.mem_numbers x), EReal.coe_le_coe hx⟩, ?_⟩
  rintro y ⟨hy, hxy⟩
  rcases (F.mem_extendedNumbers_iff).1 hy with ⟨t, ht, rfl⟩ | rfl | rfl
  · have hd := h.abs_sub_le x ht
    rw [abs_of_nonneg (sub_nonneg.2 hx), abs_of_nonneg (sub_nonneg.2 (EReal.coe_le_coe_iff.1 hxy))]
      at hd
    exact EReal.coe_le_coe (by linarith)
  · exact absurd hxy (by simp)
  · exact le_top

/-- Rounding to nearest at the midpoint `x` of two adjacent numbers `a ≤ b` returns the larger one
when the tie at `x` is broken upwards. -/
theorem eq_of_tie_up (h : F.IsRoundToNearest rnd) {x a b : ℝ} (hb : b ∈ F.numbers) (hab : a ≤ b)
    (hx : x = (a + b) / 2) (hnear : ∀ t ∈ F.numbers, (b - a) / 2 ≤ |t - x|)
    (hup : ∀ t ∈ F.numbers, |t - x| ≤ |rnd x - x| → t ≤ rnd x) : rnd x = b := by
  have hbx : |b - x| = (b - a) / 2 := by rw [hx, abs_of_nonneg] <;> linarith
  have h₁ := hup b hb (hbx.trans_le (hnear _ (h.mem_numbers x)))
  have h₂ := (le_abs_self _).trans ((h.abs_sub_le x hb).trans_eq hbx)
  linarith

/-- Rounding to nearest at the midpoint `x` of two adjacent numbers `a ≤ b` returns the smaller one
when the tie at `x` is broken downwards. -/
theorem eq_of_tie_down (h : F.IsRoundToNearest rnd) {x a b : ℝ} (ha : a ∈ F.numbers) (hab : a ≤ b)
    (hx : x = (a + b) / 2) (hnear : ∀ t ∈ F.numbers, (b - a) / 2 ≤ |t - x|)
    (hdown : ∀ t ∈ F.numbers, |t - x| ≤ |rnd x - x| → rnd x ≤ t) : rnd x = a := by
  have hax : |a - x| = (b - a) / 2 := by rw [hx, abs_of_nonpos] <;> linarith
  have h₁ := hdown a ha (hax.trans_le (hnear _ (h.mem_numbers x)))
  have h₂ := (neg_abs_le _).trans' (neg_le_neg ((h.abs_sub_le x ha).trans_eq hax))
  linarith

end IsRoundToNearest

/-! ### Monotonicity and exactness -/

/-- Rounded-down values are ordered like their inputs. -/
theorem isGreatest_rounding_mono {a b : EReal} {x y : ℝ} (hxy : x ≤ y)
    (ha : IsGreatest {z ∈ F.extendedNumbers | z ≤ (x : EReal)} a)
    (hb : IsGreatest {z ∈ F.extendedNumbers | z ≤ (y : EReal)} b) : a ≤ b :=
  hb.2 ⟨ha.1.1, ha.1.2.trans (EReal.coe_le_coe hxy)⟩

/-- Rounded-up values are ordered like their inputs. -/
theorem isLeast_rounding_mono {a b : EReal} {x y : ℝ} (hxy : x ≤ y)
    (ha : IsLeast {z ∈ F.extendedNumbers | (x : EReal) ≤ z} a)
    (hb : IsLeast {z ∈ F.extendedNumbers | (y : EReal) ≤ z} b) : a ≤ b :=
  ha.2 ⟨hb.1.1, (EReal.coe_le_coe hxy).trans hb.1.2⟩

/-- The rounding down of a number of the format is the number itself. -/
theorem isGreatest_iff_eq_of_mem {a : EReal} {x : ℝ} (hx : x ∈ F.numbers) :
    IsGreatest {z ∈ F.extendedNumbers | z ≤ (x : EReal)} a ↔ a = x := by
  have hmem : IsGreatest {z ∈ F.extendedNumbers | z ≤ (x : EReal)} (x : EReal) :=
    ⟨⟨(F.coe_mem_extendedNumbers_iff).2 hx, le_rfl⟩, fun _ hz ↦ hz.2⟩
  exact hmem.isGreatest_iff_eq.trans eq_comm

/-- The rounding up of a number of the format is the number itself. -/
theorem isLeast_iff_eq_of_mem {a : EReal} {x : ℝ} (hx : x ∈ F.numbers) :
    IsLeast {z ∈ F.extendedNumbers | (x : EReal) ≤ z} a ↔ a = x := by
  have hmem : IsLeast {z ∈ F.extendedNumbers | (x : EReal) ≤ z} (x : EReal) :=
    ⟨⟨(F.coe_mem_extendedNumbers_iff).2 hx, le_rfl⟩, fun _ hz ↦ hz.2⟩
  exact hmem.isLeast_iff_eq.trans eq_comm

namespace IsRounding

variable {mode : RoundingMode} {rnd : ℝ → EReal}

/-- Every rounding function is monotone. -/
theorem monotone (h : F.IsRounding mode rnd) : Monotone rnd := by
  cases mode with
  | nearest =>
      obtain ⟨r, hr, hrnd⟩ := h
      intro x y hxy
      simpa only [hrnd, EReal.coe_le_coe_iff] using hr.monotone hxy
  | down => exact fun _ _ hxy ↦ isGreatest_rounding_mono hxy (h _) (h _)
  | up => exact fun _ _ hxy ↦ isLeast_rounding_mono hxy (h _) (h _)
  | towardZero =>
      intro x y hxy
      rcases le_total 0 x with hx | hx
      · exact isGreatest_rounding_mono hxy (h.1 x hx) (h.1 y (hx.trans hxy))
      rcases le_total y 0 with hy | hy
      · exact isLeast_rounding_mono hxy (h.2 x hx) (h.2 y hy)
      exact (isLeast_rounding_mono hx (h.2 x hx) (h.2 0 le_rfl)).trans
        (isGreatest_rounding_mono hy (h.1 0 le_rfl) (h.1 y hy))

/-- Every rounding function takes values in the extended numbers of the format. -/
theorem mem_extendedNumbers (h : F.IsRounding mode rnd) (x : ℝ) : rnd x ∈ F.extendedNumbers := by
  cases mode with
  | nearest =>
      obtain ⟨r, hr, hrnd⟩ := h
      rw [hrnd, coe_mem_extendedNumbers_iff]
      exact hr.mem_numbers x
  | down => exact (h x).1.1
  | up => exact (h x).1.1
  | towardZero =>
      rcases le_total 0 x with hx | hx
      · exact (h.1 x hx).1.1
      · exact (h.2 x hx).1.1

/-- Rounding down does not increase the input: `RD x ≤ x`. -/
theorem down_le {rd : ℝ → EReal} (hd : F.IsRounding .down rd) (x : ℝ) : rd x ≤ (x : EReal) :=
  (hd x).1.2

/-- Rounding up does not decrease the input: `x ≤ RU x`. -/
theorem le_up {ru : ℝ → EReal} (hu : F.IsRounding .up ru) (x : ℝ) : (x : EReal) ≤ ru x :=
  (hu x).1.2

/-- Rounding down is at least every number of the format not above the input. -/
theorem le_down_of_mem {rd : ℝ → EReal} (hd : F.IsRounding .down rd) {x y : ℝ}
    (hy : y ∈ F.numbers) (hyx : y ≤ x) : (y : EReal) ≤ rd x :=
  (hd x).2 ⟨(F.coe_mem_extendedNumbers_iff).2 hy, EReal.coe_le_coe_iff.2 hyx⟩

/-- Rounding up is at most every number of the format not below the input. -/
theorem up_le_of_mem {ru : ℝ → EReal} (hu : F.IsRounding .up ru) {x y : ℝ}
    (hy : y ∈ F.numbers) (hxy : x ≤ y) : ru x ≤ (y : EReal) :=
  (hu x).2 ⟨(F.coe_mem_extendedNumbers_iff).2 hy, EReal.coe_le_coe_iff.2 hxy⟩

/-- Rounding down an input `x ≥ -Ω` gives a number of the format (no overflow to `⊥`). -/
theorem exists_down_eq_coe {rd : ℝ → EReal} (hd : F.IsRounding .down rd) {x : ℝ}
    (hx : -F.maxFinite ≤ x) : ∃ l ∈ F.numbers, (l : EReal) = rd x :=
  F.exists_mem_numbers_of_mem_extendedNumbers (hd.mem_extendedNumbers x)
    (hd.le_down_of_mem F.isLeast_numbers.1 hx) (hd.down_le x)

/-- Rounding up an input `x ≤ Ω` gives a number of the format (no overflow to `⊤`). -/
theorem exists_up_eq_coe {ru : ℝ → EReal} (hu : F.IsRounding .up ru) {x : ℝ}
    (hx : x ≤ F.maxFinite) : ∃ r ∈ F.numbers, (r : EReal) = ru x :=
  F.exists_mem_numbers_of_mem_extendedNumbers (hu.mem_extendedNumbers x) (hu.le_up x)
    (hu.up_le_of_mem F.maxFinite_mem_numbers hx)

/-- Every rounding function fixes every number of the format. -/
theorem eq_coe_of_mem (h : F.IsRounding mode rnd) {x : ℝ} (hx : x ∈ F.numbers) :
    rnd x = (x : EReal) := by
  cases mode with
  | nearest =>
      obtain ⟨r, hr, hrnd⟩ := h
      rw [hrnd, hr.eq_of_mem hx]
  | down => exact (isGreatest_iff_eq_of_mem hx).1 (h x)
  | up => exact (isLeast_iff_eq_of_mem hx).1 (h x)
  | towardZero =>
      rcases le_total 0 x with h₀ | h₀
      · exact (isGreatest_iff_eq_of_mem hx).1 (h.1 x h₀)
      · exact (isLeast_iff_eq_of_mem hx).1 (h.2 x h₀)

/-- **Monotonicity and exactness.** Every rounding function is monotone and fixes every number
of the format. -/
theorem monotone_and_eq (h : F.IsRounding mode rnd) :
    Monotone rnd ∧ ∀ x ∈ F.numbers, rnd x = (x : EReal) :=
  ⟨h.monotone, fun _ hx ↦ h.eq_coe_of_mem hx⟩

/-- Rounding down is unique. -/
theorem down_unique {r₁ r₂ : ℝ → EReal} (h₁ : F.IsRounding .down r₁)
    (h₂ : F.IsRounding .down r₂) : r₁ = r₂ :=
  funext fun x ↦ (h₁ x).unique (h₂ x)

/-- Rounding up is unique. -/
theorem up_unique {r₁ r₂ : ℝ → EReal} (h₁ : F.IsRounding .up r₁) (h₂ : F.IsRounding .up r₂) :
    r₁ = r₂ :=
  funext fun x ↦ (h₁ x).unique (h₂ x)

/-- Rounding toward zero is unique. -/
theorem towardZero_unique {r₁ r₂ : ℝ → EReal} (h₁ : F.IsRounding .towardZero r₁)
    (h₂ : F.IsRounding .towardZero r₂) : r₁ = r₂ := by
  funext x
  rcases le_total 0 x with hx | hx
  · exact (h₁.1 x hx).unique (h₂.1 x hx)
  · exact (h₁.2 x hx).unique (h₂.2 x hx)

/-- Rounding toward zero is rounding down on nonnegative inputs. -/
theorem towardZero_eq_down {rz rd : ℝ → EReal} (hz : F.IsRounding .towardZero rz)
    (hd : F.IsRounding .down rd) {x : ℝ} (hx : 0 ≤ x) : rz x = rd x :=
  (hz.1 x hx).unique (hd x)

/-- Rounding toward zero is rounding up on nonpositive inputs. -/
theorem towardZero_eq_up {rz ru : ℝ → EReal} (hz : F.IsRounding .towardZero rz)
    (hu : F.IsRounding .up ru) {x : ℝ} (hx : x ≤ 0) : rz x = ru x :=
  (hz.2 x hx).unique (hu x)

/-- **Symmetry of the directed roundings**: `RD (-x) = -RU x`. -/
theorem down_neg {rd ru : ℝ → EReal} (hd : F.IsRounding .down rd) (hu : F.IsRounding .up ru)
    (x : ℝ) : rd (-x) = -ru x := by
  refine (hd (-x)).unique ⟨⟨(F.neg_mem_extendedNumbers_iff).2 (hu x).1.1, ?_⟩, ?_⟩
  · rw [EReal.coe_neg, EReal.neg_le_neg_iff]
    exact (hu x).1.2
  · rintro y ⟨hy, hyx⟩
    rw [EReal.le_neg]
    refine (hu x).2 ⟨(F.neg_mem_extendedNumbers_iff).2 hy, ?_⟩
    rwa [EReal.le_neg, ← EReal.coe_neg]

/-- **Symmetry of the directed roundings**: `RU (-x) = -RD x`. -/
theorem up_neg {rd ru : ℝ → EReal} (hd : F.IsRounding .down rd) (hu : F.IsRounding .up ru)
    (x : ℝ) : ru (-x) = -rd x := by
  have := down_neg hd hu (-x)
  rw [neg_neg] at this
  rw [this, neg_neg]

/-- **Faithfulness.** `RD x ≤ x ≤ RU x`, and every rounding function takes the value `RD x` or
`RU x`. -/
theorem faithful (h : F.IsRounding mode rnd) {rd ru : ℝ → EReal} (hd : F.IsRounding .down rd)
    (hu : F.IsRounding .up ru) (x : ℝ) :
    rd x ≤ (x : EReal) ∧ (x : EReal) ≤ ru x ∧ (rnd x = rd x ∨ rnd x = ru x) := by
  refine ⟨hd.down_le x, hu.le_up x, ?_⟩
  cases mode with
  | nearest =>
      obtain ⟨r, hr, hrnd⟩ := h
      rw [hrnd]
      rcases le_total (r x) x with hx | hx
      · exact Or.inl ((hr.isGreatest_of_le hx).unique (hd x))
      · exact Or.inr ((hr.isLeast_of_ge hx).unique (hu x))
  | down => exact Or.inl ((h x).unique (hd x))
  | up => exact Or.inr ((h x).unique (hu x))
  | towardZero =>
      rcases le_total 0 x with hx | hx
      · exact Or.inl (h.towardZero_eq_down hd hx)
      · exact Or.inr (h.towardZero_eq_up hu hx)

/-- **Exactness of the directed roundings.** For every real `z`, `RD z = RU z` exactly when `z`
is a number of the format (Rump 2010, (4.2), p. 308). -/
theorem down_eq_up_iff {rd ru : ℝ → EReal} (hd : F.IsRounding .down rd)
    (hu : F.IsRounding .up ru) (z : ℝ) : rd z = ru z ↔ z ∈ F.numbers := by
  refine ⟨fun h ↦ ?_, fun hz ↦ by rw [hd.eq_coe_of_mem hz, hu.eq_coe_of_mem hz]⟩
  -- `RD z ≤ z ≤ RU z = RD z` forces `RD z = z`, an extended number
  have hz : rd z = (z : EReal) := (hd.down_le z).antisymm (h ▸ hu.le_up z)
  simpa only [hz, coe_mem_extendedNumbers_iff] using hd.mem_extendedNumbers z

end IsRounding

/-! ### Existence -/

variable (F)

/-- A round-to-nearest function exists. -/
theorem exists_isRoundToNearest : ∃ rnd : ℝ → ℝ, F.IsRoundToNearest rnd := by
  have h x := Set.exists_min_image F.numbers (fun t ↦ |t - x|) F.finite_numbers
    ⟨0, F.zero_mem_numbers⟩
  choose rnd hrnd using h
  exact ⟨rnd, hrnd⟩

/-- **Rounding to nearest with a prescribed tie rule.** For every set `D` of reals there is a
round-to-nearest function that returns the least nearest number at the points of `D` and the
greatest nearest number elsewhere. -/
theorem exists_isRoundToNearest_of_tie_rule (D : Set ℝ) : ∃ rnd : ℝ → ℝ, F.IsRoundToNearest rnd ∧
    (∀ x ∈ D, ∀ t ∈ F.numbers, |t - x| ≤ |rnd x - x| → rnd x ≤ t) ∧
      ∀ x ∉ D, ∀ t ∈ F.numbers, |t - x| ≤ |rnd x - x| → t ≤ rnd x := by
  classical
  obtain ⟨r, hr⟩ := F.exists_isRoundToNearest
  -- the nearest numbers to `x`
  let N (x : ℝ) : Set ℝ := {t ∈ F.numbers | |t - x| ≤ |r x - x|}
  have hfin (x : ℝ) : (N x).Finite := F.finite_numbers.subset fun _ ht ↦ ht.1
  have hne (x : ℝ) : (N x).Nonempty := ⟨r x, (hr x).1, le_rfl⟩
  have hN {x y : ℝ} (hy : y ∈ N x) : ∀ t ∈ F.numbers, |t - x| ≤ |y - x| → t ∈ N x :=
    fun t ht htx ↦ ⟨ht, htx.trans hy.2⟩
  choose lo hlo hlo' using fun x ↦ Set.exists_min_image (N x) id (hfin x) (hne x)
  choose hi hhi hhi' using fun x ↦ Set.exists_max_image (N x) id (hfin x) (hne x)
  refine ⟨fun x ↦ if x ∈ D then lo x else hi x, fun x ↦ ?_, fun x hx t ht htx ↦ ?_,
    fun x hx t ht htx ↦ ?_⟩
  · have hmem : (if x ∈ D then lo x else hi x) ∈ N x := by
      split_ifs
      exacts [hlo x, hhi x]
    exact ⟨hmem.1, fun t ht ↦ hmem.2.trans ((hr x).2 t ht)⟩
  · simp only [hx, ite_true] at htx ⊢
    exact hlo' x t (hN (hlo x) t ht htx)
  · simp only [hx, ite_false] at htx ⊢
    exact hhi' x t (hN (hhi x) t ht htx)

/-- The greatest extended number not above `x` exists. -/
theorem exists_isGreatest_extendedNumbers (x : ℝ) :
    ∃ a, IsGreatest {y ∈ F.extendedNumbers | y ≤ (x : EReal)} a := by
  have hs : {y ∈ F.extendedNumbers | y ≤ (x : EReal)}.Nonempty :=
    ⟨⊥, F.bot_mem_extendedNumbers, bot_le⟩
  exact ⟨_, hs.isGreatest_csSup (F.finite_extendedNumbers.subset fun _ hy ↦ hy.1)⟩

/-- The least extended number not below `x` exists. -/
theorem exists_isLeast_extendedNumbers (x : ℝ) :
    ∃ a, IsLeast {y ∈ F.extendedNumbers | (x : EReal) ≤ y} a := by
  have hs : {y ∈ F.extendedNumbers | (x : EReal) ≤ y}.Nonempty :=
    ⟨⊤, F.top_mem_extendedNumbers, le_top⟩
  exact ⟨_, hs.isLeast_csInf (F.finite_extendedNumbers.subset fun _ hy ↦ hy.1)⟩

/-- Every mode has a rounding function. -/
theorem exists_isRounding_of_mode (mode : RoundingMode) : ∃ rnd, F.IsRounding mode rnd := by
  choose rd hd using F.exists_isGreatest_extendedNumbers
  choose ru hu using F.exists_isLeast_extendedNumbers
  cases mode with
  | nearest =>
      obtain ⟨r, hr⟩ := F.exists_isRoundToNearest
      exact ⟨_, F.isRounding_nearest_coe hr⟩
  | down => exact ⟨rd, hd⟩
  | up => exact ⟨ru, hu⟩
  | towardZero =>
      refine ⟨fun x ↦ if 0 ≤ x then rd x else ru x, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · simpa only [hx, ite_true] using hd x
      · rcases hx.lt_or_eq with hx | rfl
        · simpa only [hx.not_ge, ite_false] using hu x
        · simp only [le_refl, ite_true, (isGreatest_iff_eq_of_mem F.zero_mem_numbers).1 (hd 0)]
          exact (isLeast_iff_eq_of_mem F.zero_mem_numbers).2 rfl

/-- **The neighbours of a real that is not a number.** If `|x| ≤ Ω` and `x` is not a number of
the format, there are adjacent numbers `l < x < r` such that the rounded value of `x` is the
real `l` or `r`; for rounding to nearest its distance to `x` is at most `x - l` and `r - x`. -/
theorem IsRounding.exists_adjacent {F : FloatingPointFormat} {mode : RoundingMode}
    {rnd : ℝ → EReal} {x : ℝ} (h : F.IsRounding mode rnd) (hx : |x| ≤ F.maxFinite)
    (hxn : x ∉ F.numbers) :
    ∃ l ∈ F.numbers, ∃ r ∈ F.numbers, ∃ y : ℝ, l < x ∧ x < r ∧
      (∀ z ∈ F.numbers, ¬ (l < z ∧ z < r)) ∧ rnd x = y ∧ (y = l ∨ y = r) ∧
      (mode = .nearest → |y - x| ≤ x - l ∧ |y - x| ≤ r - x) := by
  obtain ⟨rd, hd⟩ := F.exists_isRounding_of_mode .down
  obtain ⟨ru, hu⟩ := F.exists_isRounding_of_mode .up
  obtain ⟨l, hl, hld⟩ := hd.exists_down_eq_coe (abs_le.1 hx).1
  obtain ⟨r, hr, hru⟩ := hu.exists_up_eq_coe (abs_le.1 hx).2
  have hlx : l < x :=
    lt_of_le_of_ne (EReal.coe_le_coe_iff.1 (hld.trans_le (hd.down_le x))) fun e => hxn (e ▸ hl)
  have hxr : x < r :=
    lt_of_le_of_ne (EReal.coe_le_coe_iff.1 ((hu.le_up x).trans_eq hru.symm)) fun e => hxn (e ▸ hr)
  obtain ⟨y, hy, hylr⟩ : ∃ y : ℝ, rnd x = y ∧ (y = l ∨ y = r) := by
    rcases (h.faithful hd hu x).2.2 with h' | h'
    · exact ⟨l, h'.trans hld.symm, Or.inl rfl⟩
    · exact ⟨r, h'.trans hru.symm, Or.inr rfl⟩
  refine ⟨l, hl, r, hr, y, hlx, hxr, fun z hz hzb => ?_, hy, hylr, ?_⟩
  · rcases le_total z x with hzx | hzx
    · exact hzb.1.not_ge (EReal.coe_le_coe_iff.1 ((hd.le_down_of_mem hz hzx).trans_eq hld.symm))
    · exact hzb.2.not_ge (EReal.coe_le_coe_iff.1 (hru.trans_le (hu.up_le_of_mem hz hzx)))
  · rintro rfl
    obtain ⟨f, hf, hfr⟩ := F.isRounding_nearest_iff.1 h
    obtain rfl : y = f x := EReal.coe_eq_coe_iff.1 (hy.symm.trans (hfr x))
    have h1 := hf.abs_sub_le x hl
    have h2 := hf.abs_sub_le x hr
    rw [abs_of_neg (sub_neg.2 hlx)] at h1
    rw [abs_of_pos (sub_pos.2 hxr)] at h2
    exact ⟨by linarith, h2⟩

/-- **Existence and uniqueness.** Every mode has a rounding function, and the directed ones are
unique. -/
theorem exists_isRounding (mode : RoundingMode) :
    (∃ rnd, F.IsRounding mode rnd) ∧
      (mode ≠ .nearest → ∀ r₁ r₂, F.IsRounding mode r₁ → F.IsRounding mode r₂ → r₁ = r₂) := by
  refine ⟨F.exists_isRounding_of_mode mode, fun hmode r₁ r₂ h₁ h₂ ↦ ?_⟩
  cases mode with
  | nearest => exact absurd rfl hmode
  | down => exact IsRounding.down_unique h₁ h₂
  | up => exact IsRounding.up_unique h₁ h₂
  | towardZero => exact IsRounding.towardZero_unique h₁ h₂

/-! ### Rounding within a quantum -/

variable {F}

/-- A real `y` that is the greatest number not above, or the least number not below, a nonzero
`x` with `|x| ≤ Ω` has exponent at least that of `x`. -/
theorem exponent_le_exponent_of_isGreatest_or_isLeast {x y : ℝ} (hx0 : x ≠ 0)
    (hx : |x| ≤ F.maxFinite)
    (hxy : IsGreatest {z ∈ F.numbers | z ≤ x} y ∨ IsLeast {z ∈ F.numbers | x ≤ z} y) :
    F.exponent x ≤ F.exponent y := by
  rcases (F.emin_le_exponent x).eq_or_lt with hE | hE
  · exact hE ▸ F.emin_le_exponent y
  -- above the subnormal range, `β ^ (exponent x) ≤ |x|` is a number
  have hlog : F.exponent x = Int.log F.radix |x| := by
    rw [exponent_def] at hE ⊢
    exact max_eq_right (lt_max_iff.1 hE |>.resolve_left (lt_irrefl _)).le
  have hβE : (F.radix : ℝ) ^ F.exponent x ≤ |x| :=
    hlog ▸ Int.zpow_log_le_self F.one_lt_radix_nat (abs_pos.2 hx0)
  have hmem := F.radix_zpow_mem_numbers_of_spacing_exponent_le
    (by have := F.two_le_precision; omega) (exponent_le_emax_of_abs_le_maxFinite hx0 hx)
  suffices h : (F.radix : ℝ) ^ F.exponent x ≤ |y| by
    have hy0 : 0 < |y| := (zpow_pos F.radix_pos _).trans_le h
    exact ((Int.zpow_le_iff_le_log F.one_lt_radix_nat hy0).1 h).trans (F.log_le_exponent y)
  rcases hxy with ⟨⟨-, hyx⟩, hmax⟩ | ⟨⟨-, hxy⟩, hmin⟩ <;> rcases hx0.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg] at hβE
    rw [abs_of_neg (hyx.trans_lt hneg)]
    linarith
  · rw [abs_of_pos hpos] at hβE
    exact (hmax ⟨hmem, hβE⟩).trans (le_abs_self y)
  · rw [abs_of_neg hneg] at hβE
    have := hmin ⟨F.neg_mem_numbers_iff.2 hmem, by linarith⟩
    linarith [neg_le_abs y]
  · rw [abs_of_pos hpos] at hβE
    exact hβE.trans (hxy.trans (le_abs_self y))

namespace IsRounding

/-- **Rounding down is within a quantum.** For `|x| ≤ Ω`, rounding down gives a number `l` with
`x - l < quantum x`. -/
theorem exists_down_eq_coe_sub_lt_quantum {rd : ℝ → EReal} (hd : F.IsRounding .down rd) {x : ℝ}
    (hx : |x| ≤ F.maxFinite) : ∃ l ∈ F.numbers, rd x = l ∧ x - l < F.quantum x := by
  obtain ⟨l, hl, hlx⟩ := hd.exists_down_eq_coe (abs_le.1 hx).1
  refine ⟨l, hl, hlx.symm, ?_⟩
  by_contra! hq
  have hq0 := F.quantum_pos x
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [hd.eq_coe_of_mem F.zero_mem_numbers, EReal.coe_eq_coe_iff] at hlx
    linarith
  -- the multiple `a = ⌊x / q⌋ q` of the quantum lies in `(x - q, x]`
  set n := ⌊x / F.quantum x⌋
  have hnx : (n : ℝ) * F.quantum x ≤ x := (le_div_iff₀ hq0).1 (Int.floor_le _)
  have hxn : x < ((n : ℝ) + 1) * F.quantum x := (div_lt_iff₀ hq0).1 (Int.lt_floor_add_one _)
  have hlt := abs_lt.1 (F.abs_lt_radix_pow_mul_quantum x)
  have hn : |n| ≤ (F.radix : ℤ) ^ F.precision := by
    have hxq : x / F.quantum x < (F.radix : ℝ) ^ F.precision := (div_lt_iff₀ hq0).2 hlt.2
    refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩
    · rw [le_div_iff₀ hq0]
      push_cast
      linarith
    · push_cast
      linarith
  rcases intCast_mul_quantum_mem_numbers_or_maxFinite_lt
    (exponent_le_emax_of_abs_le_maxFinite hx0 hx) hn with ha | ha
  · -- `a` is a number not above `x`, so `a ≤ l ≤ x - q < a`
    have := hd.le_down_of_mem ha hnx
    rw [← hlx, EReal.coe_le_coe_iff] at this
    linarith
  · -- `a` overflows, so `l < a < -Ω`
    have := abs_le.1 (F.abs_le_maxFinite hl)
    rcases lt_abs.1 ha with h | h <;> linarith [(abs_le.1 hx).2]

/-- **Rounding up is within a quantum.** For `|x| ≤ Ω`, rounding up gives a number `u` with
`u - x < quantum x`. -/
theorem exists_up_eq_coe_sub_lt_quantum {ru : ℝ → EReal} (hu : F.IsRounding .up ru) {x : ℝ}
    (hx : |x| ≤ F.maxFinite) : ∃ u ∈ F.numbers, ru x = u ∧ u - x < F.quantum x := by
  obtain ⟨rd, hd⟩ := F.exists_isRounding_of_mode .down
  obtain ⟨l, hl, hlx, hq⟩ := hd.exists_down_eq_coe_sub_lt_quantum (x := -x) (by rwa [abs_neg])
  refine ⟨-l, F.neg_mem_numbers_iff.2 hl, ?_, ?_⟩
  · rw [← neg_neg x, up_neg hd hu, hlx, EReal.coe_neg]
  · rw [quantum_neg] at hq
    linarith

variable {mode : RoundingMode} {rnd : ℝ → EReal}

/-- **Faithful rounding is within a quantum.** In every mode, the rounding of `x` with
`|x| ≤ Ω` is a number `r` with `|x - r| < quantum x` and `exponent x ≤ exponent r`. -/
theorem exists_eq_coe_abs_sub_lt_quantum (h : F.IsRounding mode rnd) {x : ℝ}
    (hx : |x| ≤ F.maxFinite) :
    ∃ r ∈ F.numbers, rnd x = r ∧ |x - r| < F.quantum x ∧ F.exponent x ≤ F.exponent r := by
  obtain rfl | hx0 := eq_or_ne x 0
  · exact ⟨0, F.zero_mem_numbers, h.eq_coe_of_mem F.zero_mem_numbers, by
      simpa using F.quantum_pos 0, le_rfl⟩
  obtain ⟨rd, hd⟩ := F.exists_isRounding_of_mode .down
  obtain ⟨ru, hu⟩ := F.exists_isRounding_of_mode .up
  obtain ⟨l, hl, hlx, hql⟩ := hd.exists_down_eq_coe_sub_lt_quantum hx
  obtain ⟨u, hu', hux, hqu⟩ := hu.exists_up_eq_coe_sub_lt_quantum hx
  have hlx' : l ≤ x := by simpa [hlx] using hd.down_le x
  have hxu' : x ≤ u := by simpa [hux] using hu.le_up x
  rcases (h.faithful hd hu x).2.2 with h' | h'
  · refine ⟨l, hl, h'.trans hlx, by rwa [abs_of_nonneg (sub_nonneg.2 hlx')], ?_⟩
    refine exponent_le_exponent_of_isGreatest_or_isLeast hx0 hx
      (.inl ⟨⟨hl, hlx'⟩, fun z ⟨hz, hzx⟩ ↦ ?_⟩)
    simpa [hlx] using hd.le_down_of_mem hz hzx
  · refine ⟨u, hu', h'.trans hux, by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxu')], ?_⟩
    refine exponent_le_exponent_of_isGreatest_or_isLeast hx0 hx
      (.inr ⟨⟨hu', hxu'⟩, fun z ⟨hz, hxz⟩ ↦ ?_⟩)
    simpa [hux] using hu.up_le_of_mem hz hxz

end IsRounding

/-- Rounding to nearest preserves a lower bound on the exponent up to the largest
format exponent. -/
theorem IsRoundToNearest.min_exponent_emax_le {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd) (x : ℝ) :
    min (F.exponent x) F.emax ≤ F.exponent (rnd x) := by
  rcases le_total |x| F.maxFinite with hx | hx
  · obtain ⟨y, -, hy, -, he⟩ := (F.isRounding_nearest_coe h).exists_eq_coe_abs_sub_lt_quantum hx
    rw [EReal.coe_eq_coe_iff.mp hy]
    exact min_le_of_left_le he
  have hm := F.radix_zpow_mem_numbers_of_spacing_exponent_le (e := F.emax)
    (by have := F.two_le_precision; have := F.emin_lt_emax; omega) le_rfl
  refine min_le_of_right_le ((F.log_le_exponent _).trans' ?_)
  have hr := h.le_abs_round F.maxFinite_mem_numbers hx
  exact (Int.zpow_le_iff_le_log F.one_lt_radix_nat (F.maxFinite_pos.trans_le hr)).1
    ((F.isGreatest_numbers.2 hm).trans hr)

/-- Rounding to nearest maps an integer multiple of the unit in the last place `β ^ (e - p + 1)` at
an exponent `e ≤ emax` to an integer multiple of the same unit, even when it saturates. -/
theorem IsRoundToNearest.round_mem_zmultiples_value_one {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd)
    {e : ℤ} (he : e ≤ F.emax) {x : ℝ} (hx : x ∈ AddSubgroup.zmultiples (F.value 1 e)) :
    rnd x ∈ AddSubgroup.zmultiples (F.value 1 e) := by
  rcases lt_or_ge e F.emin with hlo | hlo
  · exact mem_zmultiples_value_one_of_le_exponent (h.mem_numbers x) fun _ ↦
      hlo.le.trans (F.emin_le_exponent _)
  rcases lt_or_ge |x| ((F.radix : ℝ) ^ (e + 1)) with hlt | hge
  · rwa [h.eq_of_mem (mem_numbers_of_mem_zmultiples_value_one hlo he hx hlt)]
  refine mem_zmultiples_value_one_of_le_exponent (h.mem_numbers x) fun _ ↦ ?_
  have hexp := (zpow_lt_zpow_iff_right₀ F.one_lt_radix).1
    (hge.trans_lt (F.abs_lt_radix_zpow_exponent_add_one x))
  have hmin := h.min_exponent_emax_le x
  omega

/-- Let `emin ≤ e + 1 ≤ emax`. Rounding to nearest maps an integer `m ≥ β ^ p`, in units of the last
place at `e`, to a multiple `j β` of the radix that is as close to `m` as every multiple `k β` with
`|k| < β ^ p`. -/
theorem IsRoundToNearest.exists_round_value_eq {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd) {e : ℤ}
    (he : F.emin ≤ e + 1) (he' : e < F.emax) {m : ℤ} (hm : (F.radix : ℤ) ^ F.precision ≤ m) :
    ∃ j : ℤ, rnd (F.value m e) = F.value (j * F.radix) e ∧
      ∀ k : ℤ, |k| < (F.radix : ℤ) ^ F.precision → |j * F.radix - m| ≤ |k * F.radix - m| := by
  have hpow : (F.radix : ℝ) ^ (e + 1) ∈ F.numbers :=
    F.radix_zpow_mem_numbers_of_spacing_exponent_le (by have := F.two_le_precision; omega) he'
  have hle : (F.radix : ℝ) ^ (e + 1) ≤ rnd (F.value m e) := by
    rw [← h.eq_of_mem hpow, ← value_radix_pow_precision]
    exact h.monotone (F.value_le_value.2 hm)
  have hexp : e + 1 ≤ F.exponent (rnd (F.value m e)) := by
    have := hle.trans_lt ((le_abs_self _).trans_lt (F.abs_lt_radix_zpow_exponent_add_one _))
    have := (zpow_lt_zpow_iff_right₀ F.one_lt_radix).1 this
    omega
  obtain ⟨j, hj⟩ := mem_zmultiples_value_one_iff.1
    (mem_zmultiples_value_one_of_le_exponent (h.mem_numbers (F.value m e)) fun _ ↦ hexp)
  refine ⟨j, by rw [value_mul_radix, hj], fun k hk ↦ ?_⟩
  have hnear := h.abs_sub_le (F.value m e) (F.value_mem_numbers (M := k) (e := e + 1)
    (F.valid_iff.2 ⟨hk, he, by omega⟩))
  rwa [← hj, ← value_mul_radix, ← value_mul_radix, ← value_sub, ← value_sub,
    abs_value, abs_value, F.value_le_value] at hnear

/-- Let `emin ≤ e + 1 ≤ emax`. Rounding to nearest maps an integer `m ≥ β ^ p`, in units of the last
place at `e`, to the multiple `k β` of the radix with `|k β - m| < β / 2`, if `|k| < β ^ p`. -/
theorem IsRoundToNearest.round_value_eq {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd) {e : ℤ}
    (he : F.emin ≤ e + 1) (he' : e < F.emax) {m k : ℤ} (hm : (F.radix : ℤ) ^ F.precision ≤ m)
    (hk : |k| < (F.radix : ℤ) ^ F.precision) (hkm : 2 * |k * F.radix - m| < F.radix) :
    rnd (F.value m e) = F.value (k * F.radix) e := by
  obtain ⟨j, hj, hnear⟩ := h.exists_round_value_eq he he' hm
  have hjk : |(j - k) * (F.radix : ℤ)| < 1 * F.radix := by
    have := _root_.abs_sub_le (j * (F.radix : ℤ)) m (k * F.radix)
    rw [abs_sub_comm m] at this
    rw [sub_mul, one_mul]
    linarith [hnear k hk]
  rw [abs_mul, Nat.abs_cast, mul_lt_mul_iff_left₀ (by exact_mod_cast F.radix_pos),
    Int.abs_lt_one_iff, sub_eq_zero] at hjk
  rw [hj, hjk]

end FloatingPointFormat

end TauCeti
