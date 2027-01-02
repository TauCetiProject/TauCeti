/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Dynamics.Ergodic.AddCircle
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Canonical base-`b` digit expansions and normal numbers

This file develops the canonical base-`b` digit cylinder API for Mathlib's floor-based expansion
`Real.digits`, connects overlapping digit-block counts to Birkhoff sums for both the interval map
`x ↦ Int.fract (b * x)` and the expanding circle map `z ↦ b • z` on `UnitAddCircle`, defines
normality in a base `b ≥ 2` (`TauCeti.IsNormalBase`), and proves Borel's normal number theorems.

For any base `b ≥ 1`, length `k`, and word `w : Fin k → Fin b`, the half-open base-`b` cylinder
`TauCeti.digitCylinder b w` is `[a(w), a(w) + b ^ (-k))`, where
`a(w) = ∑ i : Fin k, (w i : ℝ) * ((b : ℝ) ^ (i + 1))⁻¹ = digitBlockNat b w / b ^ k`.
Because `Real.digits` selects canonical non-terminating-in-`(b - 1)` expansions via `Nat.floor`,
the identification between prefix digit blocks and half-open cylinders holds everywhere on `[0, 1)`,
including at `b`-adic rational endpoints: for every `x ∈ [0, 1)` and `j : ℕ`, the length-`k` block
of `Real.digits x b` starting at `j` equals `w` if and only if the `j`-th iterate of
`y ↦ Int.fract (b * y)` lands in `digitCylinder b w`, and for every `0 ≤ x` equivalently if and
only if the `j`-th iterate of `z ↦ b • z` on `UnitAddCircle` lands in `digitCircleCylinder b w`.

Applying Birkhoff's pointwise ergodic theorem to the ergodic circle map `AddCircle.ergodic_nsmul`
and transporting back to `[0, 1)` via the measure-preserving quotient map yields Borel's theorem
for each fixed base `b ≥ 2` (`TauCeti.borel_normal`) and, by countable intersection over `b ≥ 2`,
simultaneous normality in all integer bases `b ≥ 2` (`TauCeti.borel_normal_all_bases`).

## Main definitions

* `TauCeti.digitBlockNat`: the natural number encoded in base `b` by a finite digit block `w`.
* `TauCeti.digitCylinderLeft`: the left endpoint `∑ i, (w i) * b ^ (-(i + 1))` of a cylinder.
* `TauCeti.digitCylinder`: the half-open base-`b` cylinder `[a(w), a(w) + b ^ (-k))` in `ℝ`.
* `TauCeti.digitCircleCylinder`: the image of `digitCylinder b w` in `UnitAddCircle`.
* `TauCeti.IsNormalBase`: normality of `x ∈ [0, 1)` in base `b ≥ 2` by overlapping block
  frequencies.

## Main statements

* `TauCeti.volume_real_digitCylinder` and `TauCeti.volume_real_digitCircleCylinder`: every
  length-`k` base-`b` cylinder has Lebesgue and Haar measure `((b : ℝ) ^ k)⁻¹`.
* `TauCeti.mem_digitCylinder_iff` and `TauCeti.forall_digits_add_eq_iff_iterate_fract_mul_mem`:
  exact characterization of canonical digit blocks via half-open cylinders and `y ↦ fract (b * y)`.
* `TauCeti.card_filter_digits_eq_birkhoffSum` and
  `TauCeti.card_filter_digits_div_eq_birkhoffAverage_circle`: overlapping block counts and
  frequencies equal the corresponding Birkhoff indicator sums and averages on `[0, 1)` and on
  `UnitAddCircle`.
* `TauCeti.IsNormalBase.block`, `TauCeti.IsNormalBase.digit`, `TauCeti.IsNormalBase.empty_block`:
  basic API for overlapping blocks, single digits, and the empty block.
* `TauCeti.not_isNormalBase_natCast_div_pow`, `TauCeti.not_isNormalBase_zero`,
  `TauCeti.not_isNormalBase_one`: terminating `b`-adic expansions, zero, and base `1` fail
  normality.
* `TauCeti.borel_normal` and `TauCeti.borel_normal_all_bases`: almost every `x ∈ [0, 1)` is normal
  in a fixed base `b ≥ 2` and simultaneously in every base `b ≥ 2`.
* `TauCeti.exists_isNormalBase` and `TauCeti.exists_isNormalBase_all_bases`: existence of normal
  and absolutely normal numbers in `[0, 1)`.

## References

* Daniel Glasscock, Claire Merriman, Donald Robertson and Clifford Smyth, *Ergodic Theory with
  Applications to Continued Fractions*, UNCG summer school, 18-22 May 2020, final author notes,
  Lesson 1 (pp. 5-7) and Lesson 5 (pp. 28-29).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TauCeti

/-! ### Base-`b` digit blocks and half-open cylinders -/

/-- The natural number represented in base `b` by the finite block `w : Fin k → Fin b`, read from
most significant digit `w 0` to least significant digit `w (Fin.last _)`. -/
def digitBlockNat (b : ℕ) {k : ℕ} (w : Fin k → Fin b) : ℕ :=
  ∑ i : Fin k, (w i : ℕ) * b ^ (k - 1 - (i : ℕ))

/-- The empty digit block encodes `0`. -/
@[simp]
theorem digitBlockNat_zero (b : ℕ) (w : Fin 0 → Fin b) : digitBlockNat b w = 0 := by
  simp [digitBlockNat]

/-- Appending a least significant digit multiplies the block integer by `b` and adds that digit. -/
theorem digitBlockNat_succ (b : ℕ) {k : ℕ} (w : Fin (k + 1) → Fin b) :
    digitBlockNat b w = b * digitBlockNat b (w ∘ Fin.castSucc) + (w (Fin.last k) : ℕ) := by
  unfold digitBlockNat
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < k := i.isLt
    have hexp : k + 1 - 1 - (i : ℕ) = (k - 1 - (i : ℕ)) + 1 := by omega
    simp only [Fin.val_castSucc, Function.comp_apply, hexp, pow_succ']
    ring
  · simp

/-- Every length-`k` base-`b` digit block encodes a natural number strictly less than `b ^ k`. -/
theorem digitBlockNat_lt (b : ℕ) {k : ℕ} (w : Fin k → Fin b) : digitBlockNat b w < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [digitBlockNat_succ, pow_succ']
    have hprev : digitBlockNat b (w ∘ Fin.castSucc) + 1 ≤ b ^ k := ih (w ∘ Fin.castSucc)
    have hlast : (w (Fin.last k) : ℕ) < b := (w (Fin.last k)).isLt
    calc
      b * digitBlockNat b (w ∘ Fin.castSucc) + (w (Fin.last k) : ℕ)
          < b * digitBlockNat b (w ∘ Fin.castSucc) + b := Nat.add_lt_add_left hlast _
      _ = b * (digitBlockNat b (w ∘ Fin.castSucc) + 1) := by ring
      _ ≤ b * b ^ k := Nat.mul_le_mul_left b hprev

/-- The left endpoint `∑ i : Fin k, (w i : ℝ) * ((b : ℝ) ^ (i + 1))⁻¹` of the base-`b` digit
cylinder determined by `w`. -/
def digitCylinderLeft (b : ℕ) {k : ℕ} (w : Fin k → Fin b) : ℝ :=
  ∑ i : Fin k, (w i : ℝ) * ((b : ℝ) ^ ((i : ℕ) + 1))⁻¹

/-- The empty word has left cylinder endpoint `0`. -/
@[simp]
theorem digitCylinderLeft_zero (b : ℕ) (w : Fin 0 → Fin b) : digitCylinderLeft b w = 0 := by
  simp [digitCylinderLeft]

/-- The positional sum `digitCylinderLeft b w` equals `digitBlockNat b w / b ^ k`. -/
theorem digitCylinderLeft_eq_div (b : ℕ) {k : ℕ} (w : Fin k → Fin b) :
    digitCylinderLeft b w = (digitBlockNat b w : ℝ) / (b : ℝ) ^ k := by
  rcases eq_or_ne b 0 with rfl | hb0
  · cases k with
    | zero => simp
    | succ k => exact Fin.elim0 (w 0)
  · have hbr : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    unfold digitCylinderLeft digitBlockNat
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk : k = (k - 1 - (i : ℕ)) + ((i : ℕ) + 1) := by omega
    have hpow : (b : ℝ) ^ k = (b : ℝ) ^ (k - 1 - (i : ℕ)) * (b : ℝ) ^ ((i : ℕ) + 1) := by
      rw [← pow_add, ← hk]
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_assoc]
    congr 1
    rw [hpow]
    field_simp [hbr]

/-- Every base-`b` cylinder left endpoint is nonnegative. -/
theorem digitCylinderLeft_nonneg (b : ℕ) {k : ℕ} (w : Fin k → Fin b) :
    0 ≤ digitCylinderLeft b w := by
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Every base-`b` cylinder right endpoint `digitCylinderLeft b w + ((b : ℝ) ^ k)⁻¹` is at most
`1`. -/
theorem digitCylinderLeft_add_inv_pow_le_one (b : ℕ) {k : ℕ} (w : Fin k → Fin b) :
    digitCylinderLeft b w + ((b : ℝ) ^ k)⁻¹ ≤ 1 := by
  rcases eq_or_ne b 0 with rfl | hb0
  · cases k with
    | zero => simp
    | succ k => exact Fin.elim0 (w 0)
  · have hpos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)) k
    rw [digitCylinderLeft_eq_div, inv_eq_one_div, ← add_div, div_le_one hpos]
    have hle : digitBlockNat b w + 1 ≤ b ^ k := digitBlockNat_lt b w
    exact_mod_cast hle

/-- The half-open base-`b` cylinder `[a(w), a(w) + b ^ (-k))` in `ℝ` corresponding to the finite
digit block `w : Fin k → Fin b`. -/
def digitCylinder (b : ℕ) {k : ℕ} (w : Fin k → Fin b) : Set ℝ :=
  Set.Ico (digitCylinderLeft b w) (digitCylinderLeft b w + ((b : ℝ) ^ k)⁻¹)

/-- The cylinder of the empty digit block is `[0, 1)`. -/
@[simp]
theorem digitCylinder_zero (b : ℕ) (w : Fin 0 → Fin b) :
    digitCylinder b w = Set.Ico (0 : ℝ) 1 := by
  simp [digitCylinder]

/-- Every base-`b` digit cylinder is contained in `[0, 1)`. -/
theorem digitCylinder_subset_Ico (b : ℕ) {k : ℕ} (w : Fin k → Fin b) :
    digitCylinder b w ⊆ Set.Ico (0 : ℝ) 1 := by
  intro y hy
  exact ⟨(digitCylinderLeft_nonneg b w).trans hy.left,
    hy.right.trans_le (digitCylinderLeft_add_inv_pow_le_one b w)⟩

/-- Every base-`b` digit cylinder is Borel measurable. -/
theorem measurableSet_digitCylinder (b : ℕ) {k : ℕ} (w : Fin k → Fin b) :
    MeasurableSet (digitCylinder b w) :=
  measurableSet_Ico

/-- The Lebesgue measure of a length-`k` base-`b` digit cylinder is `ENNReal.ofReal ((b ^ k)⁻¹)`. -/
theorem volume_digitCylinder (b : ℕ) {k : ℕ} (w : Fin k → Fin b) :
    volume (digitCylinder b w) = ENNReal.ofReal (((b : ℝ) ^ k)⁻¹) := by
  simp [digitCylinder, Real.volume_Ico]

/-- The real-valued Lebesgue measure of a length-`k` base-`b` digit cylinder is
`((b : ℝ) ^ k)⁻¹`. -/
theorem volume_real_digitCylinder (b : ℕ) {k : ℕ} (w : Fin k → Fin b) :
    volume.real (digitCylinder b w) = ((b : ℝ) ^ k)⁻¹ := by
  rw [measureReal_def, volume_digitCylinder, ENNReal.toReal_ofReal (by positivity)]

/-- Membership in `digitCylinder b w` is equivalent to `0 ≤ y` and
`⌊b ^ k * y⌋₊ = digitBlockNat b w`. -/
theorem mem_digitCylinder_iff_floor {b : ℕ} {k : ℕ} (w : Fin k → Fin b) (y : ℝ) :
    y ∈ digitCylinder b w ↔ 0 ≤ y ∧ ⌊(b : ℝ) ^ k * y⌋₊ = digitBlockNat b w := by
  rcases eq_or_ne b 0 with rfl | hb0
  · cases k with
    | zero =>
      simp [Nat.floor_eq_zero]
    | succ k => exact Fin.elim0 (w 0)
  · have hpos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)) k
    constructor
    · intro hy
      have hy0 : 0 ≤ y := (digitCylinder_subset_Ico b w hy).left
      refine ⟨hy0, (Nat.floor_eq_iff (mul_nonneg hpos.le hy0)).mpr ?_⟩
      rcases hy with ⟨hlo, hhi⟩
      rw [digitCylinderLeft_eq_div] at hlo hhi
      constructor
      · rw [div_le_iff₀ hpos] at hlo
        linarith
      · rw [inv_eq_one_div, ← add_div, lt_div_iff₀ hpos] at hhi
        linarith
    · rintro ⟨hy0, hfl⟩
      obtain ⟨hlo, hhi⟩ := (Nat.floor_eq_iff (mul_nonneg hpos.le hy0)).mp hfl
      simp only [digitCylinder, Set.mem_Ico, digitCylinderLeft_eq_div, inv_eq_one_div, ← add_div]
      constructor
      · rw [div_le_iff₀ hpos]
        linarith
      · rw [lt_div_iff₀ hpos]
        linarith

/-! ### Canonical digits, cylinders, and the expanding map `y ↦ fract (b * y)` -/

private lemma nat_mul_add_eq_iff {b q₁ q₂ r₁ r₂ : ℕ} (hr₁ : r₁ < b) (hr₂ : r₂ < b) :
    b * q₁ + r₁ = b * q₂ + r₂ ↔ q₁ = q₂ ∧ r₁ = r₂ := by
  constructor
  · intro h
    have hdiv := congrArg (· / b) h
    have hmod := congrArg (· % b) h
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hr₁
    rw [Nat.mul_add_div hb, Nat.mul_add_div hb, Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂,
      Nat.add_zero, Nat.add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
    exact ⟨hdiv, hmod⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma floor_pow_mul_eq_digitBlockNat_iff {b : ℕ} [NeZero b] {y : ℝ}
    (hy : y < 1) {k : ℕ} (w : Fin k → Fin b) :
    ⌊(b : ℝ) ^ k * y⌋₊ = digitBlockNat b w ↔ ∀ i : Fin k, Real.digits y b i = w i := by
  induction k with
  | zero =>
    simp [Nat.floor_eq_zero.mpr hy]
  | succ k ih =>
    have hb0 : b ≠ 0 := NeZero.ne b
    have hdiv : ⌊(b : ℝ) ^ (k + 1) * y⌋₊ / b = ⌊(b : ℝ) ^ k * y⌋₊ := by
      have hmul : (b : ℝ) ^ (k + 1) * y = (b : ℝ) * ((b : ℝ) ^ k * y) := by
        rw [pow_succ', mul_assoc]
      rw [hmul, Nat.cast_mul_floor_div_cancel hb0]
    have hmod : ⌊(b : ℝ) ^ (k + 1) * y⌋₊ % b = (Real.digits y b k : ℕ) := by
      simp [Real.digits, mul_comm]
    have hdecomp : ⌊(b : ℝ) ^ (k + 1) * y⌋₊ =
        b * ⌊(b : ℝ) ^ k * y⌋₊ + (Real.digits y b k : ℕ) := by
      rw [← hdiv, ← hmod, Nat.div_add_mod]
    rw [hdecomp, digitBlockNat_succ,
      nat_mul_add_eq_iff (Real.digits y b k).isLt (w (Fin.last k)).isLt,
      ih (w ∘ Fin.castSucc), Fin.val_eq_val, Fin.forall_fin_succ']
    rfl

/-- A real number `y` lies in `digitCylinder b w` if and only if `y ∈ [0, 1)` and its first `k`
canonical base-`b` digits agree with `w`. -/
theorem mem_digitCylinder_iff {b : ℕ} [NeZero b] {k : ℕ} (w : Fin k → Fin b) (y : ℝ) :
    y ∈ digitCylinder b w ↔ y ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i : Fin k, Real.digits y b i = w i := by
  constructor
  · intro hy
    have hyI : y ∈ Set.Ico (0 : ℝ) 1 := digitCylinder_subset_Ico b w hy
    exact ⟨hyI, (floor_pow_mul_eq_digitBlockNat_iff hyI.right w).mp
      ((mem_digitCylinder_iff_floor w y).mp hy).right⟩
  · rintro ⟨hyI, hdig⟩
    exact (mem_digitCylinder_iff_floor w y).mpr
      ⟨hyI.left, (floor_pow_mul_eq_digitBlockNat_iff hyI.right w).mpr hdig⟩

/-- For `y ∈ [0, 1)`, the first `k` canonical base-`b` digits of `y` equal `w` if and only if
`y ∈ digitCylinder b w`. -/
theorem forall_digits_eq_iff_mem_digitCylinder {b : ℕ} [NeZero b] {y : ℝ}
    (hy : y ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (w : Fin k → Fin b) :
    (∀ i : Fin k, Real.digits y b i = w i) ↔ y ∈ digitCylinder b w := by
  rw [mem_digitCylinder_iff, and_iff_right hy]

/-- Every positive iterate of `y ↦ Int.fract (b * y)` equals `Int.fract (b ^ (j + 1) * x)`. -/
theorem iterate_fract_mul_succ (b : ℕ) (x : ℝ) (j : ℕ) :
    (fun y : ℝ ↦ Int.fract ((b : ℝ) * y))^[j + 1] x = Int.fract ((b : ℝ) ^ (j + 1) * x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    have hmul : (b : ℝ) * Int.fract ((b : ℝ) ^ (j + 1) * x) =
        (b : ℝ) ^ (j + 1 + 1) * x - ↑((b : ℤ) * ⌊(b : ℝ) ^ (j + 1) * x⌋) := by
      rw [Int.fract]
      push_cast
      rw [pow_succ']
      ring
    rw [hmul, Int.fract_sub_intCast]

/-- On `[0, 1)`, the `j`-th iterate of `y ↦ Int.fract (b * y)` equals `Int.fract (b ^ j * x)` for
every `j : ℕ`, including `j = 0`. -/
theorem iterate_fract_mul_eq_fract_pow_mul (b : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (j : ℕ) :
    (fun y : ℝ ↦ Int.fract ((b : ℝ) * y))^[j] x = Int.fract ((b : ℝ) ^ j * x) := by
  cases j with
  | zero => simpa using (Int.fract_eq_self.mpr hx).symm
  | succ j => exact iterate_fract_mul_succ b x j

/-- For `0 ≤ x`, taking `Int.fract (b ^ j * x)` shifts the canonical base-`b` digits of `x` left
by `j` positions. -/
theorem digits_fract_pow_mul {b : ℕ} [NeZero b] {x : ℝ} (hx : 0 ≤ x) (j i : ℕ) :
    Real.digits (Int.fract ((b : ℝ) ^ j * x)) b i = Real.digits x b (j + i) := by
  set y : ℝ := (b : ℝ) ^ j * x
  have hy0 : 0 ≤ y := by positivity
  set z : ℝ := Int.fract y * (b : ℝ) ^ (i + 1)
  have hz0 : 0 ≤ z := mul_nonneg (Int.fract_nonneg y) (by positivity)
  have hsum : z + ((⌊y⌋₊ * b ^ (i + 1) : ℕ) : ℝ) = x * (b : ℝ) ^ (j + i + 1) := by
    have hfl : (⌊y⌋ : ℝ) = (⌊y⌋₊ : ℝ) := by
      exact_mod_cast (Int.natCast_floor_eq_floor hy0).symm
    simp only [z, Int.fract, hfl, y]
    push_cast
    rw [pow_add, pow_add, pow_one]
    ring
  have hfloor : ⌊x * (b : ℝ) ^ (j + i + 1)⌋₊ = ⌊z⌋₊ + ⌊y⌋₊ * b ^ (i + 1) := by
    rw [← hsum, Nat.floor_add_natCast hz0]
  apply Fin.ext
  simp only [Real.digits, Fin.val_ofNat, hfloor, z]
  have hdvd : b ∣ ⌊y⌋₊ * b ^ (i + 1) := dvd_mul_of_dvd_right (dvd_pow_self b (Nat.succ_ne_zero i)) _
  rcases hdvd with ⟨m, hm⟩
  rw [hm, Nat.add_mul_mod_self_left]

/-- For `0 ≤ x`, taking the fractional part leaves all canonical base-`b` digits unchanged. -/
theorem digits_fract {b : ℕ} [NeZero b] {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    Real.digits (Int.fract x) b i = Real.digits x b i := by
  simpa using digits_fract_pow_mul (b := b) hx 0 i

/-- For `0 ≤ x`, the `j`-th iterate of `y ↦ Int.fract (b * y)` shifts the canonical base-`b`
digits of `x` left by `j` positions. -/
theorem digits_iterate_fract_mul {b : ℕ} [NeZero b] {x : ℝ} (hx : 0 ≤ x) (j i : ℕ) :
    Real.digits ((fun y : ℝ ↦ Int.fract ((b : ℝ) * y))^[j] x) b i = Real.digits x b (j + i) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [iterate_fract_mul_succ]
    exact digits_fract_pow_mul hx (j + 1) i

/-- **Interval orbit-cylinder bridge.** For `x ∈ [0, 1)`, the length-`k` canonical base-`b` digit
block beginning at index `j` equals `w` if and only if the `j`-th iterate of `y ↦ fract (b * y)`
belongs to `digitCylinder b w`. -/
theorem forall_digits_add_eq_iff_iterate_fract_mul_mem {b : ℕ} [NeZero b] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (w : Fin k → Fin b) (j : ℕ) :
    (∀ i : Fin k, Real.digits x b (j + i) = w i) ↔
      (fun y : ℝ ↦ Int.fract ((b : ℝ) * y))^[j] x ∈ digitCylinder b w := by
  have hiter : (fun y : ℝ ↦ Int.fract ((b : ℝ) * y))^[j] x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [iterate_fract_mul_eq_fract_pow_mul b hx j]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [← forall_digits_eq_iff_mem_digitCylinder hiter w]
  simp_rw [digits_iterate_fract_mul hx.left j]

/-- The count of starting positions `j < N` where the overlapping length-`k` canonical base-`b`
digit block equals `w` is the Birkhoff sum of the indicator of `digitCylinder b w`. -/
theorem card_filter_digits_eq_birkhoffSum {b : ℕ} [NeZero b] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (w : Fin k → Fin b) (N : ℕ) :
    (((Finset.range N).filter (fun j ↦ ∀ i : Fin k, Real.digits x b (j + i) = w i)).card : ℝ) =
      birkhoffSum (fun y : ℝ ↦ Int.fract ((b : ℝ) * y))
        ((digitCylinder b w).indicator (fun _ ↦ (1 : ℝ))) N x := by
  rw [birkhoffSum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : ∀ i : Fin k, Real.digits x b (j + i) = w i
  · have hm : (fun y : ℝ ↦ Int.fract ((b : ℝ) * y))^[j] x ∈ digitCylinder b w :=
      (forall_digits_add_eq_iff_iterate_fract_mul_mem hx w j).mp h
    simp [h, hm]
  · have hm : (fun y : ℝ ↦ Int.fract ((b : ℝ) * y))^[j] x ∉ digitCylinder b w :=
      mt (forall_digits_add_eq_iff_iterate_fract_mul_mem hx w j).mpr h
    simp [h, hm]

/-- The frequency of starting positions `j < N` where the overlapping length-`k` canonical base-`b`
digit block equals `w` is the Birkhoff average of the indicator of `digitCylinder b w`. -/
theorem card_filter_digits_div_eq_birkhoffAverage {b : ℕ} [NeZero b] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (w : Fin k → Fin b) (N : ℕ) :
    (((Finset.range N).filter (fun j ↦ ∀ i : Fin k, Real.digits x b (j + i) = w i)).card : ℝ) /
        (N : ℝ) =
      birkhoffAverage ℝ (fun y : ℝ ↦ Int.fract ((b : ℝ) * y))
        ((digitCylinder b w).indicator (fun _ ↦ (1 : ℝ))) N x := by
  rw [birkhoffAverage, smul_eq_mul, ← card_filter_digits_eq_birkhoffSum hx w N, div_eq_inv_mul]

/-! ### Circle cylinders and transport to `UnitAddCircle` -/

/-- The image of the base-`b` digit cylinder `digitCylinder b w` in `UnitAddCircle = ℝ ⧸ ℤ`. -/
def digitCircleCylinder (b : ℕ) {k : ℕ} (w : Fin k → Fin b) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' digitCylinder b w

private lemma coe_mem_digitCircleCylinder_iff {b : ℕ} {k : ℕ} (w : Fin k → Fin b) {y : ℝ}
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    (y : UnitAddCircle) ∈ digitCircleCylinder b w ↔ y ∈ digitCylinder b w := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hxI : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using digitCylinder_subset_Ico b w hx
    have hyI : y ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hy
    have hsub : (⟨x, hxI⟩ : Set.Ico (0 : ℝ) (0 + 1)) = ⟨y, hyI⟩ := by
      rw [← AddCircle.equivIco_coe_eq (p := (1 : ℝ)) hxI,
        ← AddCircle.equivIco_coe_eq (p := (1 : ℝ)) hyI, hxy]
    have hEq : x = y := congrArg Subtype.val hsub
    rwa [← hEq]
  · intro hyC
    exact ⟨y, hyC, rfl⟩

/-- Every base-`b` circle cylinder is Borel measurable in `UnitAddCircle`. -/
theorem measurableSet_digitCircleCylinder (b : ℕ) {k : ℕ} (w : Fin k → Fin b) :
    MeasurableSet (digitCircleCylinder b w) := by
  have heq : digitCircleCylinder b w =
      (AddCircle.measurableEquivIco (1 : ℝ) 0) ⁻¹' (Subtype.val ⁻¹' digitCylinder b w) := by
    ext z
    set y : Set.Ico (0 : ℝ) (0 + 1) := AddCircle.equivIco (1 : ℝ) 0 z
    have hz : (y.val : UnitAddCircle) = z := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z
    have hyI : y.val ∈ Set.Ico (0 : ℝ) 1 := by simpa using y.property
    change z ∈ digitCircleCylinder b w ↔ y.val ∈ digitCylinder b w
    rw [← hz, coe_mem_digitCircleCylinder_iff w hyI]
  rw [heq]
  exact (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
    (measurable_subtypeVal (measurableSet_digitCylinder b w))

/-- The quotient map `ℝ → UnitAddCircle` carries Lebesgue measure restricted to `[0, 1)` to the
Haar volume on `UnitAddCircle`. -/
theorem measurePreserving_coe_Ico_unitAddCircle :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Set.Ico (0 : ℝ) 1)) volume := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rwa [zero_add, Measure.restrict_congr_set (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm)] at h

/-- The Haar volume of a length-`k` base-`b` circle cylinder is `ENNReal.ofReal ((b ^ k)⁻¹)`. -/
theorem volume_digitCircleCylinder (b : ℕ) {k : ℕ} (w : Fin k → Fin b) :
    volume (digitCircleCylinder b w) = ENNReal.ofReal (((b : ℝ) ^ k)⁻¹) := by
  rw [← measurePreserving_coe_Ico_unitAddCircle.measure_preimage
    (measurableSet_digitCircleCylinder b w).nullMeasurableSet,
    Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_digitCircleCylinder b w))]
  have hinter : ((↑) : ℝ → UnitAddCircle) ⁻¹' digitCircleCylinder b w ∩ Set.Ico (0 : ℝ) 1 =
      digitCylinder b w := by
    ext y
    constructor
    · rintro ⟨hyU, hyI⟩
      exact (coe_mem_digitCircleCylinder_iff w hyI).mp hyU
    · intro hyC
      have hyI := digitCylinder_subset_Ico b w hyC
      exact ⟨(coe_mem_digitCircleCylinder_iff w hyI).mpr hyC, hyI⟩
  rw [hinter, volume_digitCylinder]

/-- The real-valued Haar volume of a length-`k` base-`b` circle cylinder is `((b : ℝ) ^ k)⁻¹`. -/
theorem volume_real_digitCircleCylinder (b : ℕ) {k : ℕ} (w : Fin k → Fin b) :
    volume.real (digitCircleCylinder b w) = ((b : ℝ) ^ k)⁻¹ := by
  rw [measureReal_def, volume_digitCircleCylinder, ENNReal.toReal_ofReal (by positivity)]

/-- The quotient map `ℝ → UnitAddCircle` semiconjugates `y ↦ Int.fract (b * y)` to `z ↦ b • z`. -/
theorem coe_iterate_fract_mul (b : ℕ) (x : ℝ) (j : ℕ) :
    (((fun y : ℝ ↦ Int.fract ((b : ℝ) * y))^[j] x : ℝ) : UnitAddCircle) =
      (fun z : UnitAddCircle ↦ b • z)^[j] (x : UnitAddCircle) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, Int.fract]
    set y : ℝ := (fun y : ℝ ↦ Int.fract ((b : ℝ) * y))^[j] x
    have hcoe : (((b : ℝ) * y - (⌊(b : ℝ) * y⌋ : ℝ) : ℝ) : UnitAddCircle) =
        ((b : ℝ) * y : UnitAddCircle) := by
      have hint : ((⌊(b : ℝ) * y⌋ : ℝ) : UnitAddCircle) = 0 := by
        simp [AddCircle.coe_eq_zero_iff (p := (1 : ℝ)), zsmul_eq_mul]
      rw [QuotientAddGroup.mk_sub, hint, sub_zero]
    rw [hcoe]
    simp

/-- **Circle orbit-cylinder bridge.** For `0 ≤ x`, the length-`k` canonical base-`b` digit
block beginning at `j` equals `w` if and only if the `j`-th iterate of `z ↦ b • z` on
`UnitAddCircle` applied to `(x : UnitAddCircle)` lands in `digitCircleCylinder b w`. -/
theorem forall_digits_add_eq_iff_iterate_nsmul_mem {b : ℕ} [NeZero b] {x : ℝ}
    (hx : 0 ≤ x) {k : ℕ} (w : Fin k → Fin b) (j : ℕ) :
    (∀ i : Fin k, Real.digits x b (j + i) = w i) ↔
      (fun z : UnitAddCircle ↦ b • z)^[j] (x : UnitAddCircle) ∈ digitCircleCylinder b w := by
  have hfrI : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hcoe : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [Int.fract, QuotientAddGroup.mk_sub]
    have hint : ((⌊x⌋ : ℝ) : UnitAddCircle) = 0 := by
      simp [AddCircle.coe_eq_zero_iff (p := (1 : ℝ)), zsmul_eq_mul]
    rw [hint, sub_zero]
  have hiter : (fun y : ℝ ↦ Int.fract ((b : ℝ) * y))^[j] (Int.fract x) ∈ Set.Ico (0 : ℝ) 1 := by
    rw [iterate_fract_mul_eq_fract_pow_mul b hfrI j]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hdig : (∀ i : Fin k, Real.digits x b (j + i) = w i) ↔
      (∀ i : Fin k, Real.digits (Int.fract x) b (j + i) = w i) := by
    simp_rw [digits_fract hx]
  rw [hdig, forall_digits_add_eq_iff_iterate_fract_mul_mem hfrI w j, ← hcoe,
    ← coe_iterate_fract_mul, coe_mem_digitCircleCylinder_iff w hiter]

/-- For `0 ≤ x`, the overlapping block frequency up to `N` equals the Birkhoff average of the
indicator of `digitCircleCylinder b w` under `z ↦ b • z` on `UnitAddCircle`. -/
theorem card_filter_digits_div_eq_birkhoffAverage_circle {b : ℕ} [NeZero b] {x : ℝ}
    (hx : 0 ≤ x) {k : ℕ} (w : Fin k → Fin b) (N : ℕ) :
    (((Finset.range N).filter (fun j ↦ ∀ i : Fin k, Real.digits x b (j + i) = w i)).card : ℝ) /
        (N : ℝ) =
      birkhoffAverage ℝ (fun z : UnitAddCircle ↦ b • z)
        ((digitCircleCylinder b w).indicator (fun _ ↦ (1 : ℝ))) N (x : UnitAddCircle) := by
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : ∀ i : Fin k, Real.digits x b (j + i) = w i
  · have hm := (forall_digits_add_eq_iff_iterate_nsmul_mem hx w j).mp h
    rw [Set.indicator_of_mem hm]
    simp [h]
  · have hm := mt (forall_digits_add_eq_iff_iterate_nsmul_mem hx w j).mpr h
    rw [Set.indicator_of_notMem hm]
    simp [h]

/-! ### Normality in base `b` and basic API -/

/-- A real number `x` is normal in base `b` if `2 ≤ b`, `x ∈ [0, 1)`, and every finite digit block
`w : Fin k → Fin b` occurs with limiting overlapping frequency `((b : ℝ) ^ k)⁻¹` in the canonical
expansion `Real.digits x b`. -/
def IsNormalBase (b : ℕ) [NeZero b] (x : ℝ) : Prop :=
  2 ≤ b ∧ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k : ℕ, ∀ w : Fin k → Fin b,
    Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun j ↦ ∀ i : Fin k, Real.digits x b (j + i) = w i)).card : ℝ)
        / (N : ℝ))
      atTop (𝓝 (((b : ℝ) ^ k)⁻¹))

/-- A base in which a number is normal is at least `2`. -/
theorem IsNormalBase.two_le {b : ℕ} [NeZero b] {x : ℝ} (hx : IsNormalBase b x) : 2 ≤ b := by
  rcases hx with ⟨hb, _, _⟩
  exact hb

/-- Every number normal in base `b` belongs to `[0, 1)`. -/
theorem IsNormalBase.mem_Ico {b : ℕ} [NeZero b] {x : ℝ} (hx : IsNormalBase b x) :
    x ∈ Set.Ico (0 : ℝ) 1 := by
  rcases hx with ⟨_, hxI, _⟩
  exact hxI

/-- If `x` is normal in base `b`, every finite digit block `w : Fin k → Fin b` has overlapping
limiting frequency `((b : ℝ) ^ k)⁻¹`. -/
theorem IsNormalBase.block {b : ℕ} [NeZero b] {x : ℝ} (hx : IsNormalBase b x)
    {k : ℕ} (w : Fin k → Fin b) :
    Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun j ↦ ∀ i : Fin k, Real.digits x b (j + i) = w i)).card : ℝ)
        / (N : ℝ))
      atTop (𝓝 (((b : ℝ) ^ k)⁻¹)) := by
  rcases hx with ⟨_, _, hblk⟩
  exact hblk k w

/-- If `x` is normal in base `b`, every single digit `d : Fin b` has limiting frequency `b⁻¹`. -/
theorem IsNormalBase.digit {b : ℕ} [NeZero b] {x : ℝ} (hx : IsNormalBase b x) (d : Fin b) :
    Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun j ↦ Real.digits x b j = d)).card : ℝ) / (N : ℝ))
      atTop (𝓝 ((b : ℝ)⁻¹)) := by
  have h := hx.block (fun _ : Fin 1 ↦ d)
  simpa only [pow_one, Fin.forall_fin_one, Fin.val_zero, add_zero] using h

/-- The empty block matches all `N` starting positions `0 ≤ j < N`. -/
theorem card_filter_empty_block (b : ℕ) [NeZero b] (x : ℝ) (w : Fin 0 → Fin b) (N : ℕ) :
    ((Finset.range N).filter (fun j ↦ ∀ i : Fin 0, Real.digits x b (j + i) = w i)).card = N := by
  simp

/-- The empty block always has limiting frequency `1`. -/
theorem tendsto_empty_block_freq (b : ℕ) [NeZero b] (x : ℝ) (w : Fin 0 → Fin b) :
    Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun j ↦ ∀ i : Fin 0, Real.digits x b (j + i) = w i)).card : ℝ)
        / (N : ℝ))
      atTop (𝓝 1) := by
  refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [div_self hN0]

/-- If `x` is normal in base `b`, the empty digit block has limiting frequency `1`. -/
theorem IsNormalBase.empty_block {b : ℕ} [NeZero b] {x : ℝ} (hx : IsNormalBase b x)
    (w : Fin 0 → Fin b) :
    Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun j ↦ ∀ i : Fin 0, Real.digits x b (j + i) = w i)).card : ℝ)
        / (N : ℝ))
      atTop (𝓝 1) := by
  simpa only [pow_zero, inv_one] using hx.block w

/-! ### Terminating expansions and non-examples -/

/-- Every canonical base-`b` digit of `0` is `0`. -/
@[simp]
theorem digits_zero_left (b : ℕ) [NeZero b] (j : ℕ) : Real.digits 0 b j = 0 := by
  apply Fin.ext
  simp [Real.digits]

/-- Every `b`-adic rational `m / b ^ M` has zero canonical base-`b` digits from index `M`
onward. -/
theorem digits_natCast_div_pow_eq_zero {b : ℕ} [NeZero b] (m M : ℕ) {j : ℕ} (hj : M ≤ j) :
    Real.digits ((m : ℝ) / (b : ℝ) ^ M) b j = 0 := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  have hexp : j + 1 = M + ((j - M) + 1) := by omega
  have hmul : (m : ℝ) / (b : ℝ) ^ M * (b : ℝ) ^ (j + 1) =
      ((m * b ^ (j - M) * b : ℕ) : ℝ) := by
    have hM : (b : ℝ) ^ M ≠ 0 := pow_ne_zero M hb0
    rw [hexp, pow_add, pow_succ]
    push_cast
    field_simp [hM]
  apply Fin.ext
  simp only [Real.digits, hmul, Nat.floor_natCast, Fin.val_ofNat, Nat.mul_mod_left, Fin.val_zero]

/-- If a digit `d` appears only finitely many times in `Real.digits x b`, its limiting frequency
is `0`. -/
theorem tendsto_digit_freq_zero_of_eventually_ne {b : ℕ} [NeZero b] {x : ℝ} {d : Fin b}
    (h : ∀ᶠ j in atTop, Real.digits x b j ≠ d) :
    Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun j ↦ Real.digits x b j = d)).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  have hbound (N : ℕ) :
      (((Finset.range N).filter (fun j ↦ Real.digits x b j = d)).card : ℝ) / (N : ℝ) ≤
        (M : ℝ) / (N : ℝ) := by
    have hsub : (Finset.range N).filter (fun j ↦ Real.digits x b j = d) ⊆ Finset.range M := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      by_contra hge
      exact hM j (Nat.le_of_not_lt hge) hj.right
    have hcard : ((Finset.range N).filter (fun j ↦ Real.digits x b j = d)).card ≤ M :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_range M)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg N)
  refine squeeze_zero (fun N ↦ by positivity) hbound ?_
  simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- If some digit `d : Fin b` occurs only finitely often in `Real.digits x b`, then `x` is not
normal in base `b`. -/
theorem not_isNormalBase_of_eventually_ne {b : ℕ} [NeZero b] {x : ℝ} {d : Fin b}
    (h : ∀ᶠ j in atTop, Real.digits x b j ≠ d) : ¬ IsNormalBase b x := by
  intro hx
  have hzero := tendsto_digit_freq_zero_of_eventually_ne h
  have hpos := hx.digit d
  have heq : (0 : ℝ) = ((b : ℝ)⁻¹) := tendsto_nhds_unique hzero hpos
  have hne : ((b : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne b))
  exact hne heq.symm

/-- A real number whose canonical base-`b` digits are eventually zero is not normal in base `b`. -/
theorem not_isNormalBase_of_eventually_zero {b : ℕ} [NeZero b] {x : ℝ}
    (h : ∀ᶠ j in atTop, Real.digits x b j = 0) : ¬ IsNormalBase b x := by
  intro hx
  have hb : 2 ≤ b := hx.two_le
  let d : Fin b := ⟨1, by omega⟩
  have hne : ∀ᶠ j in atTop, Real.digits x b j ≠ d := by
    refine h.mono fun j hj hd ↦ ?_
    have := congrArg Fin.val (hj.symm.trans hd)
    simp [d] at this
  exact not_isNormalBase_of_eventually_ne hne hx

/-- No `b`-adic rational `m / b ^ M` is normal in base `b`. -/
theorem not_isNormalBase_natCast_div_pow {b : ℕ} [NeZero b] (m M : ℕ) :
    ¬ IsNormalBase b ((m : ℝ) / (b : ℝ) ^ M) := by
  refine not_isNormalBase_of_eventually_zero ?_
  filter_upwards [eventually_ge_atTop M] with j hj
  exact digits_natCast_div_pow_eq_zero m M hj

/-- Zero is not normal in any positive base `b`. -/
theorem not_isNormalBase_zero {b : ℕ} [NeZero b] : ¬ IsNormalBase b 0 := by
  simpa using not_isNormalBase_natCast_div_pow (b := b) 0 0

/-- Base `1` is excluded from normality. -/
theorem not_isNormalBase_one (x : ℝ) : ¬ IsNormalBase 1 x := fun hx ↦ by
  have hb := hx.two_le
  omega

/-! ### Borel's normal number theorems -/

private lemma ae_tendsto_block_freq {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    (k : ℕ) (w : Fin k → Fin b) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      Tendsto (fun N : ℕ ↦
        (((Finset.range N).filter (fun j ↦ ∀ i : Fin k, Real.digits x b (j + i) = w i)).card : ℝ)
          / (N : ℝ))
        atTop (𝓝 (((b : ℝ) ^ k)⁻¹)) := by
  have hErg : Ergodic (fun z : UnitAddCircle ↦ b • z) volume :=
    AddCircle.ergodic_nsmul (T := 1) (by omega)
  have hmeas : MeasurableSet (digitCircleCylinder b w) := measurableSet_digitCircleCylinder b w
  have hint : Integrable ((digitCircleCylinder b w).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_const (1 : ℝ)).indicator hmeas
  have havg :
      (⨍ z, (digitCircleCylinder b w).indicator (fun _ ↦ (1 : ℝ)) z
          ∂(volume : Measure UnitAddCircle)) = ((b : ℝ) ^ k)⁻¹ := by
    rw [average_eq, integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, smul_eq_mul, mul_one,
      measureReal_def, UnitAddCircle.measure_univ, ENNReal.toReal_one, inv_one, one_mul,
      volume_real_digitCircleCylinder]
  have haeCircle := hErg.ae_tendsto_birkhoffAverage_average hint
  rw [havg] at haeCircle
  have haePull := measurePreserving_coe_Ico_unitAddCircle.quasiMeasurePreserving.ae haeCircle
  filter_upwards [haePull, ae_restrict_mem measurableSet_Ico] with x hx hxI
  refine hx.congr fun N ↦ ?_
  exact (card_filter_digits_div_eq_birkhoffAverage_circle hxI.left w N).symm

/-- **Borel's normal number theorem (fixed base).** For every integer base `b ≥ 2`, volume-almost
every `x ∈ [0, 1)` is normal in base `b`. -/
theorem borel_normal {b : ℕ} [NeZero b] (hb : 2 ≤ b) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), IsNormalBase b x := by
  have hall : ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ k : ℕ, ∀ w : Fin k → Fin b,
        Tendsto (fun N : ℕ ↦
          (((Finset.range N).filter (fun j ↦ ∀ i : Fin k, Real.digits x b (j + i) = w i)).card
            : ℝ) / (N : ℝ))
          atTop (𝓝 (((b : ℝ) ^ k)⁻¹)) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    exact fun w ↦ ae_tendsto_block_freq hb k w
  filter_upwards [ae_restrict_mem measurableSet_Ico, hall] with x hxI hblk
  exact ⟨hb, hxI, hblk⟩

/-- **Borel's normal number theorem (all bases).** Volume-almost every `x ∈ [0, 1)` is
simultaneously normal in every integer base `b ≥ 2`. -/
theorem borel_normal_all_bases :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ b : ℕ, ∀ hb : 2 ≤ b, @IsNormalBase b ⟨by omega⟩ x := by
  rw [ae_all_iff]
  intro b
  by_cases hb : 2 ≤ b
  · have : NeZero b := ⟨by omega⟩
    exact (borel_normal hb).mono fun _ hx _ ↦ hx
  · exact ae_of_all _ fun _ h ↦ (hb h).elim

private lemma ae_restrict_Ico_neBot :
    (ae (volume.restrict (Set.Ico (0 : ℝ) 1))).NeBot := by
  rw [ae_neBot]
  intro hzero
  have h1 : (volume.restrict (Set.Ico (0 : ℝ) 1)) Set.univ = 1 := by
    simp [Real.volume_Ico]
  rw [hzero] at h1
  simp at h1

/-- For every integer base `b ≥ 2`, there exists a number in `[0, 1)` normal in base `b`. -/
theorem exists_isNormalBase {b : ℕ} [NeZero b] (hb : 2 ≤ b) : ∃ x, IsNormalBase b x := by
  have : (ae (volume.restrict (Set.Ico (0 : ℝ) 1))).NeBot := ae_restrict_Ico_neBot
  exact (borel_normal hb).exists

/-- There exists a number in `[0, 1)` simultaneously normal in every integer base `b ≥ 2`. -/
theorem exists_isNormalBase_all_bases :
    ∃ x ∈ Set.Ico (0 : ℝ) 1, ∀ b : ℕ, ∀ hb : 2 ≤ b, @IsNormalBase b ⟨by omega⟩ x := by
  have : (ae (volume.restrict (Set.Ico (0 : ℝ) 1))).NeBot := ae_restrict_Ico_neBot
  exact ((ae_restrict_mem measurableSet_Ico).and borel_normal_all_bases).exists

/-! ### Concrete checks and sharpness examples -/

/-- Zero is not normal in base `2`. -/
example : ¬ IsNormalBase 2 0 :=
  not_isNormalBase_zero

/-- One half has terminating canonical binary digits and is not normal in base `2`. -/
example : ¬ IsNormalBase 2 (1 / 2 : ℝ) := by
  simpa using not_isNormalBase_natCast_div_pow (b := 2) 1 1

/-- Base `1` is excluded from `IsNormalBase`. -/
example (x : ℝ) : ¬ IsNormalBase 1 x :=
  not_isNormalBase_one x

/-- Sharpness of the `2 ≤ b` requirement in `IsNormalBase`: in base `1`, every finite block
trivially satisfies the spurious frequency-`1` formula `((1 : ℝ) ^ k)⁻¹ = 1` for every real `x`. -/
example (x : ℝ) (k : ℕ) (w : Fin k → Fin 1) :
    Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun j ↦ ∀ i : Fin k, Real.digits x 1 (j + i) = w i)).card : ℝ)
        / (N : ℝ))
      atTop (𝓝 (((1 : ℝ) ^ k)⁻¹)) := by
  have hmatch (j : ℕ) : ∀ i : Fin k, Real.digits x 1 (j + i) = w i :=
    fun i ↦ Subsingleton.elim _ _
  rw [one_pow, inv_one]
  refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [hmatch, div_self hN0]

/-- In base `2`, the initial cylinder for the word `(1, 0)` is `[1 / 2, 3 / 4)` and has Lebesgue
measure `1 / 4`. -/
example : digitCylinder 2 (![(1 : Fin 2), 0]) = Set.Ico (1 / 2 : ℝ) (3 / 4) ∧
    volume.real (digitCylinder 2 (![(1 : Fin 2), 0])) = 1 / 4 := by
  constructor
  · simp [digitCylinder, digitCylinderLeft, Fin.sum_univ_two]
    norm_num
  · rw [volume_real_digitCylinder]
    norm_num

/-- Endpoint convention for canonical binary digits: `3 / 4` lies outside the cylinder for `(1, 0)`
and inside the cylinder for `(1, 1)`. -/
example : (3 / 4 : ℝ) ∉ digitCylinder 2 (![(1 : Fin 2), 0]) ∧
    (3 / 4 : ℝ) ∈ digitCylinder 2 (![(1 : Fin 2), 1]) := by
  have h10 : digitCylinder 2 (![(1 : Fin 2), 0]) = Set.Ico (1 / 2 : ℝ) (3 / 4) := by
    simp [digitCylinder, digitCylinderLeft, Fin.sum_univ_two]
    norm_num
  have h11 : digitCylinder 2 (![(1 : Fin 2), 1]) = Set.Ico (3 / 4 : ℝ) 1 := by
    simp [digitCylinder, digitCylinderLeft, Fin.sum_univ_two]
    norm_num
  rw [h10, h11]
  exact ⟨by norm_num, by norm_num⟩

/-- Overlapping window check: for `x = 3 / 4` in base `2`, the canonical digits are
`1, 1, 0, 0, ...`, so the block `(0, 0)` matches at both `j = 2` and `j = 3` (an overlapping pair
using digit `4`, beyond `N = 4`). -/
example :
    ((Finset.range 4).filter
      (fun j ↦ ∀ i : Fin 2, Real.digits (3 / 4 : ℝ) 2 (j + i) = (![(0 : Fin 2), 0]) i)).card =
      2 := by
  have h0 : Real.digits (3 / 4 : ℝ) 2 0 = 1 := by
    apply Fin.ext
    have hfl : ⌊(3 / 4 : ℝ) * 2⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
    simp [Real.digits, hfl]
  have h1 : Real.digits (3 / 4 : ℝ) 2 1 = 1 := by
    apply Fin.ext
    have hfl : ⌊(3 / 4 : ℝ) * 2 ^ 2⌋₊ = 3 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
    simp [Real.digits, hfl]
  have hge (j : ℕ) (hj : 2 ≤ j) : Real.digits (3 / 4 : ℝ) 2 j = 0 := by
    rw [show (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) / (2 : ℝ) ^ 2 by norm_num]
    exact digits_natCast_div_pow_eq_zero (b := 2) 3 2 hj
  have hset :
      (Finset.range 4).filter
        (fun j ↦ ∀ i : Fin 2, Real.digits (3 / 4 : ℝ) 2 (j + i) = (![(0 : Fin 2), 0]) i) =
      {2, 3} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj4, hblk⟩
      have h0j := hblk 0
      simp only [Fin.val_zero, add_zero, Matrix.cons_val_zero] at h0j
      have hne0 : j ≠ 0 := by rintro rfl; simp [h0] at h0j
      have hne1 : j ≠ 1 := by rintro rfl; simp [h1] at h0j
      omega
    · rintro (rfl | rfl)
      · refine ⟨by omega, fun i ↦ ?_⟩
        fin_cases i <;> simp [hge]
      · refine ⟨by omega, fun i ↦ ?_⟩
        fin_cases i <;> simp [hge]
  rw [hset]
  decide

/-- Sharpness of `0 ≤ x` in `digits_iterate_fract_mul`: at `x = -1 / 4`, `Int.fract (2 * x) = 1 / 2`
has initial binary digit `1`, whereas `Real.digits (-1 / 4) 2 1 = 0`. -/
example :
    Real.digits ((fun y : ℝ ↦ Int.fract ((2 : ℝ) * y))^[1] (-1 / 4 : ℝ)) 2 0 ≠
      Real.digits (-1 / 4 : ℝ) 2 (1 + 0) := by
  have hfr : Int.fract ((2 : ℝ) * (-1 / 4 : ℝ)) = 1 / 2 := by
    rw [Int.fract]
    have hfl : ⌊(2 : ℝ) * (-1 / 4 : ℝ)⌋ = -1 := by
      rw [Int.floor_eq_iff]
      norm_num
    rw [hfl]
    norm_num
  have hL : Real.digits ((fun y : ℝ ↦ Int.fract ((2 : ℝ) * y))^[1] (-1 / 4 : ℝ)) 2 0 = 1 := by
    apply Fin.ext
    simp [hfr, Real.digits]
  have hR : Real.digits (-1 / 4 : ℝ) 2 (1 + 0) = 0 := by
    apply Fin.ext
    simp only [Real.digits]
    have hfl : ⌊(-1 / 4 : ℝ) * (2 : ℝ) ^ (1 + 0 + 1)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by norm_num)
    simp [hfl]
  rw [hL, hR]
  decide

/-- Sharpness of `y ∈ Set.Ico 0 1` in `forall_digits_eq_iff_mem_digitCylinder`: `y = 1` has initial
canonical binary digit `0`, yet `1 ∉ digitCylinder 2 ![0] = [0, 1 / 2)`. -/
example :
    (∀ i : Fin 1, Real.digits (1 : ℝ) 2 i = (![(0 : Fin 2)]) i) ∧
      (1 : ℝ) ∉ digitCylinder 2 (![(0 : Fin 2)]) := by
  constructor
  · intro i
    fin_cases i
    apply Fin.ext
    simp [Real.digits]
  · intro hmem
    have hlt := (digitCylinder_subset_Ico 2 (![(0 : Fin 2)]) hmem).right
    exact lt_irrefl (1 : ℝ) hlt

/-- Sharpness of `0 ≤ x` in `forall_digits_add_eq_iff_iterate_nsmul_mem`: `(-1 / 4 : UnitAddCircle)`
equals `(3 / 4 : UnitAddCircle)`, which lies in `digitCircleCylinder 2 ![1]`, yet
`Real.digits (-1 / 4) 2 0 = 0 ≠ 1`. -/
example :
    (((-1 / 4 : ℝ) : UnitAddCircle) ∈ digitCircleCylinder 2 (![(1 : Fin 2)])) ∧
      ¬ (∀ i : Fin 1, Real.digits (-1 / 4 : ℝ) 2 (0 + i) = (![(1 : Fin 2)]) i) := by
  constructor
  · have h34 : (3 / 4 : ℝ) ∈ digitCylinder 2 (![(1 : Fin 2)]) := by
      simp only [digitCylinder, digitCylinderLeft, Fin.sum_univ_one, Set.mem_Ico]
      norm_num
    have hcoe : ((3 / 4 : ℝ) : UnitAddCircle) = ((-1 / 4 : ℝ) : UnitAddCircle) := by
      rw [show (3 / 4 : ℝ) = (-1 / 4 : ℝ) + 1 by norm_num]
      simp
    exact ⟨3 / 4, h34, hcoe⟩
  · intro h
    have h0 := h 0
    have hfl : ⌊(-1 / 4 : ℝ) * 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    have hval := congrArg Fin.val h0
    simp [Real.digits, hfl] at hval

end TauCeti
