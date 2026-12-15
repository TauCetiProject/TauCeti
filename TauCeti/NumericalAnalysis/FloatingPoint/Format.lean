/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite floating-point formats

A floating-point format is a finite set of real numbers with integral significands, bounded
exponents, and gradual underflow. The representation need not be normalized: distinct pairs
can denote the same number. This file proves finiteness, symmetry, the common subnormal lattice,
and the extremal numbers. These properties supply the finite ordered set on which rounding is
defined and the lattice used to prove exactness of small sums.

The convention is that the exponent of a normal number in a binade is the exponent of its
leading digit. Thus a significand `M` at exponent `e` denotes `M * β ^ (e - p + 1)`.
Using the binade bounds for `Int.log`, `isLeast_exponent` identifies the least
valid exponent of a nonzero format number, and `abs_integralSignificand_lt_iff`
characterizes subnormal magnitudes by a bound on the canonical significand.
The quantum `quantum x = β ^ (exponent x - p + 1)` is the unit in the last place of the
canonical representation: a number is its integral significand times its quantum, and the
quantum of a nonzero `x` with `|x| < minNormal` is the subnormal spacing. On a binade
`[β ^ e, β ^ (e + 1))` with `emin ≤ e`, the quantum is `β ^ (e - p + 1)`. Negating a number
negates its integral significand, and the least positive number has integral significand `1`.
The IEEE 754 formats `binary32` and `binary64` are instances.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., §2.1.1–2.1.2,
  pp. 16–19 (formats, subnormal numbers, and extremal values).
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1996, §2.1, pp. 40–41.
  His exponent convention uses significands in `[1/β, 1)` instead.
* J.-M. Muller et al., op. cit., p. 18 and Table 3.1, p. 49 (the binary32 and binary64
  parameters).
-/

public section

namespace TauCeti

/-- A finite floating-point format with radix at least two, precision at least two, and
an exponent range. Subnormal numbers are included. -/
structure FloatingPointFormat where
  /-- The radix. -/
  radix : ℕ
  /-- The number of radix digits in a significand. -/
  precision : ℕ
  /-- The least exponent. -/
  emin : ℤ
  /-- The greatest exponent. -/
  emax : ℤ
  two_le_radix : 2 ≤ radix
  two_le_precision : 2 ≤ precision
  emin_lt_emax : emin < emax

namespace FloatingPointFormat

variable (F : FloatingPointFormat)

/-- The real value of an integral significand and exponent. -/
noncomputable def value (M e : ℤ) : ℝ :=
  (M : ℝ) * (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1)

/-- A valid representation has a significand of fewer than `β ^ p` in magnitude and an
exponent in the format's range. No normalization is required. -/
def Valid (M e : ℤ) : Prop :=
  |M| < (F.radix : ℤ) ^ F.precision ∧ F.emin ≤ e ∧ e ≤ F.emax

/-- The finite real numbers represented by the format, including subnormals and zero. -/
def numbers : Set ℝ := {x | ∃ M e : ℤ, F.Valid M e ∧ F.value M e = x}

/-- The least positive subnormal number, also the common lattice spacing. -/
noncomputable def spacing : ℝ :=
  (F.radix : ℝ) ^ (F.emin - (F.precision : ℤ) + 1)

/-- The least positive normal number. -/
noncomputable def minNormal : ℝ := (F.radix : ℝ) ^ F.emin

/-- The greatest finite number, with the largest significand at the greatest exponent. -/
noncomputable def maxFinite : ℝ :=
  F.value ((F.radix : ℤ) ^ F.precision - 1) F.emax

/-- The range in which a real number has normal magnitude and does not overflow. -/
def normalRange : Set ℝ := {x | F.minNormal ≤ |x| ∧ |x| ≤ F.maxFinite}

/-- The value of a representation as a radix power times its significand. -/
theorem value_def (M e : ℤ) :
    F.value M e = (M : ℝ) * (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) := (rfl)

/-- The subnormal spacing as a radix power. -/
theorem spacing_def : F.spacing = (F.radix : ℝ) ^ (F.emin - (F.precision : ℤ) + 1) := (rfl)

/-- The least normal magnitude as a radix power. -/
theorem minNormal_def : F.minNormal = (F.radix : ℝ) ^ F.emin := (rfl)

/-- The largest finite number uses the largest significand and greatest exponent. -/
theorem maxFinite_def : F.maxFinite = F.value ((F.radix : ℤ) ^ F.precision - 1) F.emax := (rfl)

/-- Validity is exactly the significand bound and the two exponent bounds. -/
theorem valid_iff {M e : ℤ} :
    F.Valid M e ↔ |M| < (F.radix : ℤ) ^ F.precision ∧ F.emin ≤ e ∧ e ≤ F.emax :=
  Iff.rfl

/-- Membership is the existence of a valid representation. -/
theorem mem_numbers_iff {x : ℝ} :
    x ∈ F.numbers ↔ ∃ M e : ℤ, F.Valid M e ∧ F.value M e = x :=
  Iff.rfl

/-- Membership in the normal range is a pair of magnitude bounds. -/
@[simp] theorem mem_normalRange_iff {x : ℝ} :
    x ∈ F.normalRange ↔ F.minNormal ≤ |x| ∧ |x| ≤ F.maxFinite :=
  Iff.rfl

/-- The natural-number radix is strictly greater than one. -/
theorem one_lt_radix_nat : 1 < F.radix := lt_of_lt_of_le (by decide : 1 < 2) F.two_le_radix

/-- The radix is strictly greater than one as a real number. -/
theorem one_lt_radix : 1 < (F.radix : ℝ) := by
  exact_mod_cast F.one_lt_radix_nat

/-- The radix is positive as a real number. -/
theorem radix_pos : 0 < (F.radix : ℝ) := zero_lt_one.trans F.one_lt_radix

/-- The radix is at least one as a real number. -/
theorem one_le_radix : 1 ≤ (F.radix : ℝ) := F.one_lt_radix.le

/-- The significand bound is strictly greater than one. -/
theorem one_lt_significand_bound : (1 : ℤ) < (F.radix : ℤ) ^ F.precision := by
  apply one_lt_pow₀
  · exact_mod_cast F.one_lt_radix
  · have := F.two_le_precision
    omega

@[simp] theorem value_zero (e : ℤ) : F.value 0 e = 0 := by simp [value]

@[simp] theorem value_neg (M e : ℤ) : F.value (-M) e = -F.value M e := by
  simp [value]

/-- Taking the magnitude of a representation takes the magnitude of its significand. -/
@[simp] theorem abs_value (M e : ℤ) : |F.value M e| = F.value |M| e := by
  simp [value, abs_mul, abs_of_pos (zpow_pos F.radix_pos _)]

/-- At a fixed exponent, the significand is uniquely determined by its value. -/
@[simp] theorem value_inj {M N e : ℤ} : F.value M e = F.value N e ↔ M = N := by
  simp [value, (zpow_pos F.radix_pos (e - (F.precision : ℤ) + 1)).ne']

/-- A representation is zero exactly when its significand is zero. -/
@[simp] theorem value_eq_zero {M e : ℤ} : F.value M e = 0 ↔ M = 0 := by
  simpa only [value_zero] using (F.value_inj (M := M) (N := 0) (e := e))

/-- At a fixed exponent, comparing values is equivalent to comparing significands. -/
@[simp] theorem value_le_value {M N e : ℤ} : F.value M e ≤ F.value N e ↔ M ≤ N := by
  simp only [value_def, mul_le_mul_iff_of_pos_right (zpow_pos F.radix_pos _), Int.cast_le]

/-- At a fixed exponent, strictly comparing values is equivalent to comparing significands. -/
@[simp] theorem value_lt_value {M N e : ℤ} : F.value M e < F.value N e ↔ M < N := by
  simp only [value_def, mul_lt_mul_iff_of_pos_right (zpow_pos F.radix_pos _), Int.cast_lt]

/-- A representation is positive exactly when its significand is positive. -/
@[simp] theorem value_pos {M e : ℤ} : 0 < F.value M e ↔ 0 < M := by
  simpa only [value_zero] using (F.value_lt_value (M := 0) (N := M) (e := e))

/-- A representation is nonnegative exactly when its significand is nonnegative. -/
@[simp] theorem value_nonneg {M e : ℤ} : 0 ≤ F.value M e ↔ 0 ≤ M := by
  simpa only [value_zero] using (F.value_le_value (M := 0) (N := M) (e := e))

/-- A representation is negative exactly when its significand is negative. -/
@[simp] theorem value_lt_zero {M e : ℤ} : F.value M e < 0 ↔ M < 0 := by
  simpa only [value_zero] using (F.value_lt_value (M := M) (N := 0) (e := e))

/-- A representation is nonpositive exactly when its significand is nonpositive. -/
@[simp] theorem value_le_zero {M e : ℤ} : F.value M e ≤ 0 ↔ M ≤ 0 := by
  simpa only [value_zero] using (F.value_le_value (M := M) (N := 0) (e := e))

/-- Negating a significand preserves validity. -/
@[simp] theorem valid_neg_iff {M e : ℤ} : F.Valid (-M) e ↔ F.Valid M e := by
  simp [Valid]

/-- Taking the magnitude of a significand preserves validity. -/
@[simp] theorem valid_abs_iff {M e : ℤ} : F.Valid |M| e ↔ F.Valid M e := by
  simp [Valid]

/-- A valid representation denotes a number of the format. -/
theorem value_mem_numbers {M e : ℤ} (h : F.Valid M e) : F.value M e ∈ F.numbers :=
  ⟨M, e, h, rfl⟩

/-- Zero is a number of every format. -/
@[simp] theorem zero_mem_numbers : (0 : ℝ) ∈ F.numbers := by
  refine ⟨0, F.emin, ⟨?_, le_rfl, F.emin_lt_emax.le⟩, F.value_zero _⟩
  simpa using lt_trans Int.zero_lt_one F.one_lt_significand_bound

/-- The set of numbers is symmetric about zero. -/
@[simp] theorem neg_mem_numbers_iff {x : ℝ} : -x ∈ F.numbers ↔ x ∈ F.numbers := by
  have hneg : ∀ x ∈ F.numbers, -x ∈ F.numbers := by
    rintro x ⟨M, e, h, rfl⟩
    exact ⟨-M, e, (F.valid_neg_iff).2 h, F.value_neg M e⟩
  exact ⟨fun h => by simpa using hneg (-x) h, hneg x⟩

/-- The magnitude of a number is again a number. -/
@[simp] theorem abs_mem_numbers_iff {x : ℝ} : |x| ∈ F.numbers ↔ x ∈ F.numbers := by
  rcases le_total 0 x with hx | hx
  · simp [abs_of_nonneg hx]
  · simp [abs_of_nonpos hx]

/-- There are only finitely many numbers in a format. -/
theorem finite_numbers : F.numbers.Finite := by
  let B : ℤ := (F.radix : ℤ) ^ F.precision
  have hfinite := ((Set.finite_Icc (-B) B).prod
    (Set.finite_Icc F.emin F.emax)).image (fun me : ℤ × ℤ => F.value me.1 me.2)
  apply hfinite.subset
  rintro x ⟨M, e, ⟨hM, he⟩, rfl⟩
  exact ⟨(M, e), ⟨abs_le.mp hM.le, he⟩, rfl⟩

/-- The subnormal lattice spacing is strictly positive. -/
theorem spacing_pos : 0 < F.spacing := zpow_pos F.radix_pos _

/-- The least normal magnitude is strictly positive. -/
theorem minNormal_pos : 0 < F.minNormal := zpow_pos F.radix_pos _

/-- The subnormal spacing is strictly less than the least normal magnitude. -/
theorem spacing_lt_minNormal : F.spacing < F.minNormal := by
  rw [F.spacing_def, F.minNormal_def]
  exact zpow_lt_zpow_right₀ F.one_lt_radix (by have := F.two_le_precision; omega)

/-- The subnormal spacing is represented by significand one at the least exponent. -/
@[simp] theorem spacing_mem_numbers : F.spacing ∈ F.numbers := by
  exact ⟨1, F.emin, ⟨by simpa using F.one_lt_significand_bound,
    le_rfl, F.emin_lt_emax.le⟩, by simp [value, spacing]⟩

/-- At an exponent in range, a representation is an integer multiple of the subnormal
spacing. The multiplier is explicit and remains meaningful without normalization. -/
theorem value_eq_mul_spacing {M e : ℤ} (he : F.emin ≤ e) :
    F.value M e = (M * (F.radix : ℤ) ^ (e - F.emin).toNat : ℤ) * F.spacing := by
  have hexp : ((e - F.emin).toNat : ℤ) = e - F.emin :=
    Int.toNat_of_nonneg (sub_nonneg.mpr he)
  have hpow : (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) =
      (F.radix : ℝ) ^ (e - F.emin).toNat * F.spacing := by
    rw [spacing, ← zpow_natCast, hexp, ← zpow_add₀ F.radix_pos.ne']
    congr 1
    ring
  simp only [value, hpow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  ring

/-- Every number lies in the lattice generated by the least positive subnormal. -/
theorem exists_int_mul_spacing {x : ℝ} (hx : x ∈ F.numbers) :
    ∃ m : ℤ, x = m * F.spacing := by
  rcases hx with ⟨M, e, h, rfl⟩
  exact ⟨M * (F.radix : ℤ) ^ (e - F.emin).toNat, F.value_eq_mul_spacing h.2.1⟩

/-- The subnormal spacing is the least strictly positive number of the format. -/
theorem isLeast_pos_numbers : IsLeast {x ∈ F.numbers | 0 < x} F.spacing := by
  refine ⟨⟨F.spacing_mem_numbers, F.spacing_pos⟩, ?_⟩
  rintro x ⟨hx, hxpos⟩
  obtain ⟨m, rfl⟩ := F.exists_int_mul_spacing hx
  have hm : (0 : ℝ) < (m : ℝ) := (mul_pos_iff_of_pos_right F.spacing_pos).mp hxpos
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hm')
  simpa using mul_le_mul_of_nonneg_right hm1 F.spacing_pos.le

/-- The largest allowed significand is valid at the greatest exponent. -/
theorem valid_maxFinite : F.Valid ((F.radix : ℤ) ^ F.precision - 1) F.emax := by
  refine ⟨?_, F.emin_lt_emax.le, le_rfl⟩
  rw [abs_of_nonneg (by have := F.one_lt_significand_bound; omega)]
  omega

/-- The largest finite value belongs to the format. -/
@[simp] theorem maxFinite_mem_numbers : F.maxFinite ∈ F.numbers :=
  F.value_mem_numbers F.valid_maxFinite

/-- The largest finite value is positive. -/
theorem maxFinite_pos : 0 < F.maxFinite := by
  rw [maxFinite_def, value_def]
  apply mul_pos _ (zpow_pos F.radix_pos _)
  exact_mod_cast (sub_pos.mpr F.one_lt_significand_bound)

/-- A representation with bounded significand and exponent has magnitude at most the greatest
finite number, even below the format's least exponent. -/
theorem abs_value_le_maxFinite {M e : ℤ}
    (hM_bound : |M| < (F.radix : ℤ) ^ F.precision) (he_max : e ≤ F.emax) :
    |F.value M e| ≤ F.maxFinite := by
  have hM : (|M| : ℝ) ≤ ((F.radix : ℝ) ^ F.precision - 1) := by
    exact_mod_cast (Int.le_sub_one_of_lt hM_bound)
  have he : (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) ≤
      (F.radix : ℝ) ^ (F.emax - (F.precision : ℤ) + 1) :=
    zpow_le_zpow_right₀ F.one_le_radix (by omega)
  rw [abs_value, maxFinite_def, value_def, value_def]
  push_cast
  exact mul_le_mul hM he (le_of_lt (zpow_pos F.radix_pos _))
    (by exact_mod_cast (sub_nonneg.mpr F.one_lt_significand_bound.le))

/-- Every number has magnitude at most the largest finite number. -/
theorem abs_le_maxFinite {x : ℝ} (hx : x ∈ F.numbers) : |x| ≤ F.maxFinite := by
  rcases hx with ⟨M, e, h, rfl⟩
  obtain ⟨hM, _, he⟩ := F.valid_iff.mp h
  exact F.abs_value_le_maxFinite hM he

/-- The largest finite value is the greatest number of the format. -/
theorem isGreatest_numbers : IsGreatest F.numbers F.maxFinite :=
  ⟨F.maxFinite_mem_numbers, fun _ hx => (le_abs_self _).trans (F.abs_le_maxFinite hx)⟩

/-- The negative of the largest finite value is the least number of the format. -/
theorem isLeast_numbers : IsLeast F.numbers (-F.maxFinite) :=
  ⟨F.neg_mem_numbers_iff.mpr F.maxFinite_mem_numbers,
    fun _ hx => (abs_le.mp (F.abs_le_maxFinite hx)).1⟩

/-- The least normal number is an explicit integer power of the radix times the spacing. -/
theorem minNormal_eq_mul_spacing :
    F.minNormal = (F.radix : ℝ) ^ (F.precision - 1) * F.spacing := by
  rw [minNormal_def, spacing_def, ← zpow_natCast, ← zpow_add₀ F.radix_pos.ne']
  congr 1
  have := F.two_le_precision
  omega

/-- The least normal number times `β ^ (1 - p)` is the subnormal spacing. -/
theorem minNormal_mul_radix_zpow :
    F.minNormal * (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) = F.spacing := by
  rw [minNormal_def, spacing_def, ← zpow_add₀ F.radix_pos.ne']
  congr 1
  ring

/-- Every radix power from the subnormal spacing through the top binade is representable. -/
theorem radix_zpow_mem_numbers_of_spacing_exponent_le {e : ℤ}
    (hlo : F.emin - (F.precision : ℤ) + 1 ≤ e) (hhi : e ≤ F.emax) :
    (F.radix : ℝ) ^ e ∈ F.numbers := by
  -- Clamp the exponent at emin and put the remaining power in the significand.
  let k := max F.emin e
  let j := (e - k + F.precision - 1).toNat
  have := F.two_le_precision
  refine F.mem_numbers_iff.2 ⟨(F.radix : ℤ) ^ j, k, F.valid_iff.2
    ⟨?_, le_max_left _ _, max_le F.emin_lt_emax.le hhi⟩, ?_⟩
  · rw [abs_of_nonneg (pow_nonneg (by positivity) _)]
    exact pow_lt_pow_right₀ (by exact_mod_cast F.one_lt_radix_nat) (by omega)
  · simp only [value_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast,
      ← zpow_add₀ F.radix_pos.ne']
    congr 1
    omega

/-- The least normal number is representable even when its exponent is the least one. -/
@[simp] theorem minNormal_mem_numbers : F.minNormal ∈ F.numbers := by
  rw [minNormal_def]
  exact F.radix_zpow_mem_numbers_of_spacing_exponent_le
    (by have := F.two_le_precision; omega) F.emin_lt_emax.le

/-- The largest finite value in terms of the top binade and its spacing. -/
theorem maxFinite_eq : F.maxFinite =
    ((F.radix : ℝ) - (F.radix : ℝ) ^ (1 - (F.precision : ℤ))) *
      (F.radix : ℝ) ^ F.emax := by
  have htop : (F.radix : ℝ) ^ F.precision *
      (F.radix : ℝ) ^ (F.emax - (F.precision : ℤ) + 1) =
      (F.radix : ℝ) * (F.radix : ℝ) ^ F.emax := by
    rw [← zpow_natCast, ← zpow_add₀ F.radix_pos.ne',
      ← zpow_one_add₀ F.radix_pos.ne']
    congr 1
    ring
  have hspacing : (F.radix : ℝ) ^ (F.emax - (F.precision : ℤ) + 1) =
      (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * (F.radix : ℝ) ^ F.emax := by
    rw [← zpow_add₀ F.radix_pos.ne']
    congr 1
    ring
  simp only [maxFinite, value, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one,
    sub_mul, one_mul]
  rw [htop, hspacing]

variable {F} in
/-- The largest finite number is below `β ^ (emax + 1)`. -/
theorem maxFinite_lt_radix_zpow_emax_add_one :
    F.maxFinite < (F.radix : ℝ) ^ (F.emax + 1) := by
  rw [maxFinite_eq, zpow_add_one₀ F.radix_pos.ne', mul_comm _ (F.radix : ℝ)]
  exact mul_lt_mul_of_pos_right (sub_lt_self _ (zpow_pos F.radix_pos _)) (zpow_pos F.radix_pos _)

/-- If `0 ≤ emax`, the largest finite number exceeds `1`. -/
theorem one_lt_maxFinite (h : 0 ≤ F.emax) : 1 < F.maxFinite := by
  have hb : (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ F.one_lt_radix (by have := F.two_le_precision; omega)
  have h2 : (2 : ℝ) ≤ F.radix := by exact_mod_cast F.two_le_radix
  have he : 1 ≤ (F.radix : ℝ) ^ F.emax := one_le_zpow₀ F.one_le_radix h
  rw [maxFinite_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 he) (by linarith :
    0 ≤ (F.radix : ℝ) - (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) - 1)]

/-- The least positive normal number lies in the normal range. -/
theorem minNormal_mem_normalRange : F.minNormal ∈ F.normalRange := by
  simpa only [mem_normalRange_iff, abs_of_pos F.minNormal_pos, le_refl, true_and] using
    F.abs_le_maxFinite F.minNormal_mem_numbers

/-- The binade exponent of `|x|`, clamped below at `F.emin`. At zero this is
`max F.emin 0`, which need not be a valid exponent. -/
noncomputable def exponent (x : ℝ) : ℤ :=
  max F.emin (Int.log F.radix |x|)

/-- The **quantum** `β ^ (exponent x - p + 1)` of `x`: the radix power used by `F.value` at
`F.exponent x`, the unit in the last place of the canonical representation. -/
noncomputable def quantum (x : ℝ) : ℝ :=
  (F.radix : ℝ) ^ (F.exponent x - (F.precision : ℤ) + 1)

/-- The integer floor of `x / quantum x`. For format numbers the quotient is already
integral. -/
noncomputable def integralSignificand (x : ℝ) : ℤ :=
  ⌊x / F.quantum x⌋

/-- The canonical exponent is the larger of `F.emin` and the radix logarithm of `|x|`. -/
theorem exponent_def (x : ℝ) :
    F.exponent x = max F.emin (Int.log F.radix |x|) := (rfl)

variable {F} in
/-- A nonzero real number that does not overflow has exponent at most `emax`. -/
theorem exponent_le_emax_of_abs_le_maxFinite {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ F.maxFinite) :
    F.exponent x ≤ F.emax := by
  have := (Int.lt_zpow_iff_log_lt F.one_lt_radix_nat (abs_pos.2 hx0)).1
    (hx.trans_lt maxFinite_lt_radix_zpow_emax_add_one)
  rw [exponent_def]
  exact max_le F.emin_lt_emax.le (by omega)

/-- The canonical exponent is at least the least format exponent. -/
theorem emin_le_exponent (x : ℝ) : F.emin ≤ F.exponent x := by
  rw [F.exponent_def]
  exact le_max_left _ _

/-- The canonical exponent is at least the radix logarithm of the magnitude. -/
theorem log_le_exponent (x : ℝ) : Int.log F.radix |x| ≤ F.exponent x := by
  rw [F.exponent_def]
  exact le_max_right _ _

/-- The quantum as a radix power. -/
theorem quantum_def (x : ℝ) :
    F.quantum x = (F.radix : ℝ) ^ (F.exponent x - (F.precision : ℤ) + 1) := (rfl)

/-- The integral significand is the floor of `x / quantum x`. -/
theorem integralSignificand_def (x : ℝ) : F.integralSignificand x = ⌊x / F.quantum x⌋ := (rfl)

/-- Negation preserves the canonical exponent because it preserves magnitude. -/
@[simp] theorem exponent_neg (x : ℝ) : F.exponent (-x) = F.exponent x := by
  simp only [F.exponent_def, abs_neg]

/-- Passing to the magnitude preserves the canonical exponent. -/
@[simp] theorem exponent_abs (x : ℝ) : F.exponent |x| = F.exponent x := by
  simp only [F.exponent_def, abs_abs]

/-- The quantum is positive. -/
theorem quantum_pos (x : ℝ) : 0 < F.quantum x := zpow_pos F.radix_pos _

/-- Negation preserves the quantum. -/
@[simp] theorem quantum_neg (x : ℝ) : F.quantum (-x) = F.quantum x := by
  simp only [F.quantum_def, exponent_neg]

/-- Passing to the magnitude preserves the quantum. -/
@[simp] theorem quantum_abs (x : ℝ) : F.quantum |x| = F.quantum x := by
  simp only [F.quantum_def, exponent_abs]

/-- The quantum is at least the subnormal spacing. -/
theorem spacing_le_quantum (x : ℝ) : F.spacing ≤ F.quantum x := by
  have h := F.emin_le_exponent x
  rw [F.quantum_def, F.spacing_def]
  exact zpow_le_zpow_right₀ F.one_le_radix (by omega)

variable {F} in
/-- The canonical exponent grows with the magnitude, away from zero. -/
theorem exponent_mono {x y : ℝ} (hx : x ≠ 0) (h : |x| ≤ |y|) : F.exponent x ≤ F.exponent y := by
  simp only [exponent_def]
  exact max_le_max le_rfl (Int.log_mono_right (abs_pos.2 hx) h)

/-- Comparing canonical exponents compares their quanta. -/
theorem quantum_le_quantum_of_exponent_le {x y : ℝ} (h : F.exponent x ≤ F.exponent y) :
    F.quantum x ≤ F.quantum y := by
  rw [quantum_def, quantum_def]
  exact zpow_le_zpow_right₀ F.one_le_radix (by omega)

/-- Equal canonical exponents give equal quanta. -/
theorem quantum_eq_of_exponent_eq {x y : ℝ} (h : F.exponent x = F.exponent y) :
    F.quantum x = F.quantum y := by
  rw [quantum_def, quantum_def, h]

/-- Increasing the canonical exponent by one multiplies the quantum by the radix. -/
theorem quantum_eq_radix_mul_quantum_of_exponent_eq_add_one {x y : ℝ}
    (h : F.exponent x = F.exponent y + 1) : F.quantum x = F.radix * F.quantum y := by
  have he : F.exponent x - F.precision + 1 = (F.exponent y - F.precision + 1) + 1 := by
    omega
  rw [quantum_def, quantum_def, he, zpow_add_one₀ F.radix_pos.ne', mul_comm]

/-- A strictly larger canonical exponent gives a quantum at least one radix times as large. -/
theorem radix_mul_quantum_le_of_exponent_lt {x y : ℝ} (h : F.exponent x < F.exponent y) :
    F.radix * F.quantum x ≤ F.quantum y := by
  rw [quantum_def, quantum_def, mul_comm, ← zpow_add_one₀ F.radix_pos.ne']
  exact zpow_le_zpow_right₀ F.one_le_radix (by omega)

variable {F} in
/-- The quantum grows with the magnitude, away from zero. -/
theorem quantum_mono {x y : ℝ} (hx : x ≠ 0) (h : |x| ≤ |y|) : F.quantum x ≤ F.quantum y := by
  exact F.quantum_le_quantum_of_exponent_le (exponent_mono hx h)

/-- The exponent at zero is the larger of `F.emin` and zero. -/
@[simp] theorem exponent_zero : F.exponent 0 = max F.emin 0 := by
  rw [F.exponent_def, abs_zero, Int.log_zero_right]

/-- The exponent of `1` is `max emin 0`. -/
@[simp] theorem exponent_one : F.exponent 1 = max F.emin 0 := by
  rw [exponent_def, abs_one, Int.log_one_right]

/-- The canonical integral significand of `0` is `0`, regardless of its exponent. -/
@[simp] theorem integralSignificand_zero : F.integralSignificand 0 = 0 := by
  rw [F.integralSignificand_def, zero_div, Int.floor_zero]

/-- `β ^ p` times the quantum of `x` is the radix power `β ^ (exponent x + 1)`. -/
theorem radix_pow_mul_quantum (x : ℝ) :
    (F.radix : ℝ) ^ F.precision * F.quantum x = (F.radix : ℝ) ^ (F.exponent x + 1) := by
  rw [F.quantum_def, ← zpow_natCast, ← zpow_add₀ F.radix_pos.ne']
  congr 1
  ring

/-- Every real `x` has magnitude below `β ^ p · quantum x`. -/
theorem abs_lt_radix_pow_mul_quantum (x : ℝ) :
    |x| < (F.radix : ℝ) ^ F.precision * F.quantum x := by
  have hlog := F.log_le_exponent x
  calc |x| < (F.radix : ℝ) ^ (Int.log F.radix |x| + 1) :=
        Int.lt_zpow_succ_log_self F.one_lt_radix_nat _
    _ ≤ (F.radix : ℝ) ^ (F.exponent x + 1) := zpow_le_zpow_right₀ F.one_le_radix (by omega)
    _ = (F.radix : ℝ) ^ F.precision * F.quantum x := (F.radix_pow_mul_quantum x).symm

/-- The integral significand of every real `x` is less than `β ^ p`. -/
theorem integralSignificand_add_one_le (x : ℝ) :
    F.integralSignificand x + 1 ≤ (F.radix : ℤ) ^ F.precision := by
  rw [Int.add_one_le_iff, F.integralSignificand_def, Int.floor_lt, div_lt_iff₀ (F.quantum_pos x),
    Int.cast_pow, Int.cast_natCast]
  exact (le_abs_self x).trans_lt (F.abs_lt_radix_pow_mul_quantum x)

variable {F} in
/-- The exponent of a nonzero product is at most `max emin (e₁ + e₂ + 1)`. -/
theorem exponent_mul_le {x₁ x₂ : ℝ} (hx0 : x₁ * x₂ ≠ 0) :
    F.exponent (x₁ * x₂) ≤ max F.emin (F.exponent x₁ + F.exponent x₂ + 1) := by
  have hlt : |x₁ * x₂| < (F.radix : ℝ) ^ (F.exponent x₁ + F.exponent x₂ + 2) := by
    calc |x₁ * x₂| < (F.radix : ℝ) ^ F.precision * F.quantum x₁ *
          ((F.radix : ℝ) ^ F.precision * F.quantum x₂) := by
          rw [abs_mul]
          exact mul_lt_mul'' (F.abs_lt_radix_pow_mul_quantum x₁)
            (F.abs_lt_radix_pow_mul_quantum x₂) (abs_nonneg _) (abs_nonneg _)
      _ = (F.radix : ℝ) ^ (F.exponent x₁ + F.exponent x₂ + 2) := by
          simp only [quantum_def, ← zpow_natCast, ← zpow_add₀ F.radix_pos.ne']
          congr 1
          ring
  have := (Int.lt_zpow_iff_log_lt F.one_lt_radix_nat (abs_pos.2 hx0)).1 hlt
  rw [exponent_def]
  exact max_le_max le_rfl (by omega)

/-- A significand at the canonical exponent of `x` has value `M * quantum x`. -/
theorem value_exponent (M : ℤ) (x : ℝ) : F.value M (F.exponent x) = M * F.quantum x := by
  rw [F.value_def, F.quantum_def]

/-- A radix-power bound on the magnitude of `F.value M e` is equivalent to the corresponding
radix-power bound on `|M|`. Use `simp↓` so this fires before `abs_value`. -/
@[simp↓] theorem abs_value_lt_radix_zpow_iff (M e : ℤ) (n : ℕ) :
    |F.value M e| < (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1 + (n : ℤ)) ↔
      |M| < (F.radix : ℤ) ^ n := by
  have hpow : (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1 + (n : ℤ)) =
      (F.radix : ℝ) ^ n * (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) := by
    rw [add_comm, zpow_add₀ F.radix_pos.ne', zpow_natCast]
  rw [F.abs_value, F.value_def, hpow, mul_lt_mul_iff_left₀ (zpow_pos F.radix_pos _)]
  rw [← Int.cast_natCast F.radix, ← Int.cast_pow, Int.cast_lt]

/-- A nonzero representation with an in-range significand and exponent at least `F.emin`
has exponent at least its canonical exponent. -/
theorem exponent_value_le {M e : ℤ} (hM : |M| < (F.radix : ℤ) ^ F.precision)
    (he : F.emin ≤ e) (h0 : F.value M e ≠ 0) : F.exponent (F.value M e) ≤ e := by
  have hv : 0 < |F.value M e| := abs_pos.mpr h0
  have hlt : |F.value M e| < (F.radix : ℝ) ^ (e + 1) := by
    have h := (F.abs_value_lt_radix_zpow_iff M e F.precision).2 hM
    have hadd : e - (F.precision : ℤ) + 1 + (F.precision : ℤ) = e + 1 := by omega
    rwa [hadd] at h
  have hlog : Int.log F.radix |F.value M e| < e + 1 :=
    (Int.lt_zpow_iff_log_lt F.one_lt_radix_nat hv).1 hlt
  rw [F.exponent_def]
  exact max_le he (by omega)

/-- Multiplying an integral significand by `F.radix ^ n` has the same effect on `F.value`
as increasing the exponent by `n`. -/
theorem value_mul_radix_pow (M e : ℤ) (n : ℕ) :
    F.value (M * (F.radix : ℤ) ^ n) e = F.value M (e + (n : ℤ)) := by
  have hadd : e + (n : ℤ) - (F.precision : ℤ) + 1 =
      (n : ℤ) + (e - (F.precision : ℤ) + 1) := by omega
  simp only [value_def, hadd, zpow_add₀ F.radix_pos.ne', zpow_natCast]
  push_cast
  ring

section

variable {F}

/-- An integral multiple `m * quantum x` with `|m| ≤ β ^ p` of the quantum of a real `x` with
exponent at most `emax` is a number of the format, unless it overflows. -/
theorem intCast_mul_quantum_mem_numbers_or_maxFinite_lt {x : ℝ} (hx : F.exponent x ≤ F.emax)
    {m : ℤ} (hm : |m| ≤ (F.radix : ℤ) ^ F.precision) :
    (m : ℝ) * F.quantum x ∈ F.numbers ∨ F.maxFinite < |(m : ℝ) * F.quantum x| := by
  rw [← value_exponent]
  rcases hm.lt_or_eq with hm | hm
  · exact .inl (F.value_mem_numbers (F.valid_iff.2 ⟨hm, F.emin_le_exponent x, hx⟩))
  -- At the boundary the magnitude is the first power of the next binade.
  rw [← F.abs_mem_numbers_iff, abs_value, hm, value_exponent, Int.cast_pow, Int.cast_natCast,
    radix_pow_mul_quantum]
  rcases hx.lt_or_eq with he | he
  · have := F.emin_le_exponent x
    exact .inl (F.radix_zpow_mem_numbers_of_spacing_exponent_le (by omega) (by omega))
  · rw [he]
    exact .inr maxFinite_lt_radix_zpow_emax_add_one

/-- An integral multiple `N * quantum y` with `|N| < β ^ p`, that is of magnitude less than
`β ^ p * quantum y`, is a number of the format, provided that `exponent y ≤ emax` (which holds
for every nonzero number `y`). -/
theorem mem_numbers_of_eq_intCast_mul_quantum {x y : ℝ} (hy : F.exponent y ≤ F.emax) {N : ℤ}
    (hxN : x = N * F.quantum y) (hxy : |x| < (F.radix : ℝ) ^ F.precision * F.quantum y) :
    x ∈ F.numbers := by
  have hN : |N| < (F.radix : ℤ) ^ F.precision := by
    rw [hxN, abs_mul, abs_of_pos (F.quantum_pos y)] at hxy
    exact_mod_cast lt_of_mul_lt_mul_right hxy (F.quantum_pos y).le
  rw [hxN, ← value_exponent]
  exact F.value_mem_numbers (F.valid_iff.2 ⟨hN, F.emin_le_exponent y, hy⟩)

/-- A real `x` with `|x| ≤ Ω` that is an integral multiple of `β ^ (k - p + 1)` but not a number
of the format has exponent at least `k`. -/
theorem le_exponent_of_eq_intCast_mul_radix_zpow {x : ℝ} (hx : |x| ≤ F.maxFinite)
    (hxn : x ∉ F.numbers) {M k : ℤ} (hxM : x = M * (F.radix : ℝ) ^ (k - F.precision + 1)) :
    k ≤ F.exponent x := by
  by_contra! hlt
  have hx0 : x ≠ 0 := fun h0 ↦ hxn (h0 ▸ F.zero_mem_numbers)
  -- otherwise `x = M β ^ j · quantum x` is a number at its own exponent
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = F.exponent x + j := ⟨(k - F.exponent x).toNat, by omega⟩
  have hN : x = ((M * (F.radix : ℤ) ^ j : ℤ) : ℝ) * F.quantum x := by
    rw [← value_exponent, value_mul_radix_pow, ← hj, value_def]
    exact hxM
  exact hxn (mem_numbers_of_eq_intCast_mul_quantum (exponent_le_emax_of_abs_le_maxFinite hx0 hx)
    hN (F.abs_lt_radix_pow_mul_quantum x))

end

/-- For every `x ∈ F.numbers`, the canonical significand and exponent represent `x` exactly. -/
theorem value_integralSignificand {x : ℝ} (hx : x ∈ F.numbers) :
    F.value (F.integralSignificand x) (F.exponent x) = x := by
  by_cases h0 : x = 0
  · subst x
    rw [F.integralSignificand_zero, F.value_zero]
  obtain ⟨M, e, hvalid, hvalue⟩ := F.mem_numbers_iff.mp hx
  have he : F.exponent x ≤ e :=
    hvalue ▸ F.exponent_value_le hvalid.1 hvalid.2.1 (hvalue.symm ▸ h0)
  let d := (e - F.exponent x).toNat
  have hd : (d : ℤ) = e - F.exponent x := Int.toNat_of_nonneg (sub_nonneg.mpr he)
  have hshift : F.exponent x + (d : ℤ) = e := by omega
  have hrepr : F.value (M * (F.radix : ℤ) ^ d) (F.exponent x) = x := by
    rw [F.value_mul_radix_pow, hshift, hvalue]
  have hscaled : x / F.quantum x = ((M * (F.radix : ℤ) ^ d : ℤ) : ℝ) :=
    (div_eq_iff (F.quantum_pos x).ne').2 (hrepr.symm.trans (F.value_exponent _ _))
  have hsig : F.integralSignificand x = M * (F.radix : ℤ) ^ d := by
    rw [F.integralSignificand_def, hscaled, Int.floor_intCast]
  rw [hsig, hrepr]

/-- For nonzero `x ∈ F.numbers`, the canonical significand and exponent satisfy `F.Valid`. -/
theorem valid_integralSignificand {x : ℝ} (hx : x ∈ F.numbers) (h0 : x ≠ 0) :
    F.Valid (F.integralSignificand x) (F.exponent x) := by
  have hlog := F.log_le_exponent x
  have hlt : |x| < (F.radix : ℝ) ^ (F.exponent x + 1) :=
    (Int.lt_zpow_succ_log_self F.one_lt_radix_nat |x|).trans_le
      ((zpow_le_zpow_iff_right₀ F.one_lt_radix).2 (add_le_add_left hlog 1))
  have hM : |F.integralSignificand x| < (F.radix : ℤ) ^ F.precision := by
    refine (F.abs_value_lt_radix_zpow_iff (F.integralSignificand x) (F.exponent x)
      F.precision).1 ?_
    have hadd : F.exponent x - (F.precision : ℤ) + 1 + (F.precision : ℤ) =
        F.exponent x + 1 := by omega
    rw [F.value_integralSignificand hx, hadd]
    exact hlt
  obtain ⟨M, e, hv, hrepr⟩ := F.mem_numbers_iff.mp hx
  have he : F.exponent x ≤ e :=
    hrepr ▸ F.exponent_value_le hv.1 hv.2.1 (hrepr.symm ▸ h0)
  exact ⟨hM, F.emin_le_exponent x, he.trans hv.2.2⟩

/-- A number of the format is its integral significand times its quantum. -/
theorem integralSignificand_mul_quantum {x : ℝ} (hx : x ∈ F.numbers) :
    (F.integralSignificand x : ℝ) * F.quantum x = x := by
  rw [← value_exponent]
  exact F.value_integralSignificand hx

/-- The canonical exponent of a nonzero number of the format is at most `emax`. -/
theorem exponent_le_emax {x : ℝ} (hx : x ∈ F.numbers) (h0 : x ≠ 0) : F.exponent x ≤ F.emax :=
  (F.valid_iff.1 (F.valid_integralSignificand hx h0)).2.2

section

variable {F}

/-- An integral multiple of the quantum of a number `y` that is no larger than `y` in magnitude
is a number of the format. -/
theorem mem_numbers_of_eq_intCast_mul_quantum_of_abs_le {x y : ℝ} (hy : y ∈ F.numbers) {N : ℤ}
    (hxN : x = N * F.quantum y) (hxy : |x| ≤ |y|) : x ∈ F.numbers := by
  obtain rfl | hy0 := eq_or_ne y 0
  · rw [abs_nonpos_iff.1 (hxy.trans_eq abs_zero)]
    exact F.zero_mem_numbers
  exact mem_numbers_of_eq_intCast_mul_quantum (F.exponent_le_emax hy hy0) hxN
    (hxy.trans_lt (F.abs_lt_radix_pow_mul_quantum y))

/-- An integral multiple `N * quantum y` with `|N| ≤ β ^ p` is a number of the format when
`exponent y < emax`: for `|N| = β ^ p` it is `± β ^ (exponent y + 1)`, represented with the
next exponent. -/
theorem mem_numbers_of_eq_intCast_mul_quantum_of_abs_le_radix_pow {x y : ℝ}
    (hy : F.exponent y < F.emax) {N : ℤ} (hxN : x = N * F.quantum y)
    (hN : |N| ≤ (F.radix : ℤ) ^ F.precision) : x ∈ F.numbers := by
  subst hxN
  refine (intCast_mul_quantum_mem_numbers_or_maxFinite_lt hy.le hN).resolve_right fun hlt ↦ ?_
  -- no overflow: `|N * quantum y| ≤ β ^ p * quantum y = β ^ (exponent y + 1) ≤ Ω`
  have hP := F.abs_le_maxFinite (F.radix_zpow_mem_numbers_of_spacing_exponent_le
    (e := F.exponent y + 1) (by have := F.emin_le_exponent y; omega) (by omega))
  rw [abs_of_pos (zpow_pos F.radix_pos _), ← radix_pow_mul_quantum] at hP
  rw [abs_mul, abs_of_pos (F.quantum_pos y), ← Int.cast_abs] at hlt
  have hle : ((|N| : ℤ) : ℝ) * F.quantum y ≤ (F.radix : ℝ) ^ F.precision * F.quantum y :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (F.quantum_pos y).le
  linarith

end

/-- If `x = N * quantum y` for a number `y`, then `x - y` is the integral multiple
`(N - integralSignificand y) * quantum y`. -/
theorem sub_eq_intCast_mul_quantum {x y : ℝ} (hy : y ∈ F.numbers) {N : ℤ}
    (hxN : x = N * F.quantum y) :
    x - y = ((N - F.integralSignificand y : ℤ) : ℝ) * F.quantum y := by
  rw [Int.cast_sub, sub_mul, ← hxN, F.integralSignificand_mul_quantum hy]

/-- A number `x` of the format satisfies `|x| ≤ (β ^ p - 1) * quantum x`. -/
theorem abs_le_radix_pow_sub_one_mul_quantum {x : ℝ} (hx : x ∈ F.numbers) :
    |x| ≤ ((F.radix : ℝ) ^ F.precision - 1) * F.quantum x := by
  by_cases h0 : x = 0
  · rw [h0, abs_zero]
    exact mul_nonneg (sub_nonneg.2 (one_le_pow₀ F.one_le_radix)) (F.quantum_pos 0).le
  have hM := (F.valid_iff.1 (F.valid_integralSignificand hx h0)).1
  set q := F.quantum x
  have hq : 0 < q := F.quantum_pos x
  rw [← F.integralSignificand_mul_quantum hx, abs_mul, abs_of_pos hq]
  refine mul_le_mul_of_nonneg_right ?_ hq.le
  rw [← Int.cast_abs]
  exact_mod_cast Int.le_sub_one_of_lt hM

variable {F} in
/-- The product of two numbers is the product of their integral significands times
`β ^ (e₁ + e₂ - 2p + 2)`. -/
theorem mul_eq_intCast_mul_radix_zpow {x₁ x₂ : ℝ} (h₁ : x₁ ∈ F.numbers) (h₂ : x₂ ∈ F.numbers) :
    x₁ * x₂ = ((F.integralSignificand x₁ * F.integralSignificand x₂ : ℤ) : ℝ) *
      (F.radix : ℝ) ^ (F.exponent x₁ + F.exponent x₂ - 2 * F.precision + 2) := by
  have hQ : (F.radix : ℝ) ^ (F.exponent x₁ + F.exponent x₂ - 2 * F.precision + 2) =
      F.quantum x₁ * F.quantum x₂ := by
    rw [quantum_def, quantum_def, ← zpow_add₀ F.radix_pos.ne']
    congr 1
    ring
  rw [hQ, Int.cast_mul]
  conv_lhs => rw [← F.integralSignificand_mul_quantum h₁, ← F.integralSignificand_mul_quantum h₂]
  ring

variable {F} in
/-- The integral significand of the negative of a number is the negative of its integral
significand. -/
@[simp] theorem integralSignificand_neg_of_mem {x : ℝ} (hx : x ∈ F.numbers) :
    F.integralSignificand (-x) = -F.integralSignificand x := by
  have h₁ := F.integralSignificand_mul_quantum (F.neg_mem_numbers_iff.2 hx)
  have h₂ := F.integralSignificand_mul_quantum hx
  rw [quantum_neg] at h₁
  have h : (F.integralSignificand (-x) : ℝ) = ((-F.integralSignificand x : ℤ) : ℝ) := by
    rw [Int.cast_neg, ← mul_right_cancel_iff_of_pos (F.quantum_pos x), h₁, neg_mul, h₂]
  exact_mod_cast h

/-- For nonzero `x ∈ F.numbers`, `F.exponent x` is the least exponent of a valid
representation of `x`. -/
theorem isLeast_exponent {x : ℝ} (hx : x ∈ F.numbers) (h0 : x ≠ 0) :
    IsLeast {e | ∃ M, F.Valid M e ∧ F.value M e = x} (F.exponent x) := by
  refine ⟨⟨F.integralSignificand x, F.valid_integralSignificand hx h0,
    F.value_integralSignificand hx⟩, ?_⟩
  rintro e ⟨M, hv, hrepr⟩
  exact hrepr ▸ F.exponent_value_le hv.1 hv.2.1 (hrepr.symm ▸ h0)

/-- A nonzero `x` below the normal magnitude has canonical exponent `F.emin`. -/
theorem exponent_eq_emin_of_abs_lt_minNormal {x : ℝ} (h0 : x ≠ 0)
    (hx : |x| < F.minNormal) : F.exponent x = F.emin := by
  rw [F.minNormal_def] at hx
  have hlt : Int.log F.radix |x| < F.emin :=
    (Int.lt_zpow_iff_log_lt F.one_lt_radix_nat (abs_pos.mpr h0)).1 hx
  rw [F.exponent_def, max_eq_left hlt.le]

/-- A nonzero `x` below the normal magnitude has the subnormal spacing as its quantum. -/
theorem quantum_eq_spacing_of_abs_lt_minNormal {x : ℝ} (h0 : x ≠ 0) (hx : |x| < F.minNormal) :
    F.quantum x = F.spacing := by
  rw [F.quantum_def, F.exponent_eq_emin_of_abs_lt_minNormal h0 hx, F.spacing_def]

/-- The spacing, the least positive number, has integral significand `1`. -/
@[simp] theorem integralSignificand_spacing : F.integralSignificand F.spacing = 1 := by
  have h := F.integralSignificand_mul_quantum F.spacing_mem_numbers
  rw [F.quantum_eq_spacing_of_abs_lt_minNormal F.spacing_pos.ne'
    (by rw [abs_of_pos F.spacing_pos]; exact F.spacing_lt_minNormal),
    mul_eq_right₀ F.spacing_pos.ne'] at h
  exact_mod_cast h

variable {F} in
/-- In a binade `[β ^ e, β ^ (e + 1))` with `emin ≤ e`, the quantum is `β ^ (e - p + 1)`. -/
theorem quantum_eq_of_mem_Ico {e : ℤ} (he : F.emin ≤ e) {x : ℝ}
    (hx : |x| ∈ Set.Ico ((F.radix : ℝ) ^ e) ((F.radix : ℝ) ^ (e + 1))) :
    F.quantum x = (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) := by
  have h0 : 0 < |x| := (zpow_pos F.radix_pos _).trans_le hx.1
  have hlog : Int.log F.radix |x| = e :=
    le_antisymm (by have := (Int.lt_zpow_iff_log_lt F.one_lt_radix_nat h0).1 hx.2; omega)
      ((Int.zpow_le_iff_le_log F.one_lt_radix_nat h0).1 hx.1)
  rw [quantum_def, exponent_def, hlog, max_eq_right he]

/-- If `emin < p` and `0 ≤ emax`, the number `1` belongs to the format, with the exponent
`max emin 0`: it is subnormal when `0 < emin`. -/
theorem one_mem_numbers (h₀ : F.emin < F.precision) (h₁ : 0 ≤ F.emax) :
    (1 : ℝ) ∈ F.numbers := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = F.precision - 1 - max F.emin 0 :=
    ⟨(F.precision - 1 - max F.emin 0).toNat, by have := F.two_le_precision; omega⟩
  refine F.mem_numbers_iff.2 ⟨(F.radix : ℤ) ^ n, max F.emin 0,
    F.valid_iff.2 ⟨?_, le_max_left _ _, max_le F.emin_lt_emax.le h₁⟩, ?_⟩
  · rw [abs_of_nonneg (pow_nonneg (by positivity) _)]
    exact pow_lt_pow_right₀ (by exact_mod_cast F.one_lt_radix_nat) (by omega)
  · rw [value_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast,
      ← zpow_add₀ F.radix_pos.ne', hn]
    convert zpow_zero (F.radix : ℝ) using 2
    ring

/-- The quantum of `1` is `β ^ (max emin 0 - p + 1)`; it is `β ^ (1 - p)` when `emin ≤ 0`. -/
theorem quantum_one :
    F.quantum 1 = (F.radix : ℝ) ^ (max F.emin 0 - (F.precision : ℤ) + 1) := by
  rw [quantum_def, exponent_one]

/-- Among `F.numbers`, the magnitudes below `F.minNormal` (including zero) are exactly those
whose canonical significands have magnitude below `F.radix ^ (F.precision - 1)`. -/
@[simp] theorem abs_integralSignificand_lt_iff {x : ℝ} (hx : x ∈ F.numbers) :
    |F.integralSignificand x| < (F.radix : ℤ) ^ (F.precision - 1) ↔
      |x| < F.minNormal := by
  have hp : (F.precision : ℤ) = ((F.precision - 1 : ℕ) : ℤ) + 1 := by
    have := F.two_le_precision
    omega
  have hcmp := (F.abs_value_lt_radix_zpow_iff
    (F.integralSignificand x) (F.exponent x) (F.precision - 1)).symm
  have hadd : F.exponent x - (F.precision : ℤ) + 1 + ((F.precision - 1 : ℕ) : ℤ) =
      F.exponent x := by omega
  rw [F.value_integralSignificand hx, hadd] at hcmp
  rw [hcmp]
  by_cases h0 : x = 0
  · subst x
    simp only [abs_zero, F.minNormal_pos, zpow_pos F.radix_pos]
  constructor
  · intro h
    by_contra! hnormal
    rw [F.minNormal_def] at hnormal
    have hlog : F.emin ≤ Int.log F.radix |x| :=
      (Int.zpow_le_iff_le_log F.one_lt_radix_nat (abs_pos.mpr h0)).1 hnormal
    have hge : (F.radix : ℝ) ^ F.exponent x ≤ |x| := by
      rw [F.exponent_def, max_eq_right hlog]
      exact Int.zpow_log_le_self F.one_lt_radix_nat (abs_pos.mpr h0)
    exact h.not_ge hge
  · intro h
    rw [F.exponent_eq_emin_of_abs_lt_minNormal h0 h]
    exact h

/-- The IEEE 754 binary32 format: radix `2`, precision `24`, exponents from `-126` to `127`. -/
def binary32 : FloatingPointFormat :=
  ⟨2, 24, -126, 127, le_rfl, by norm_num, by norm_num⟩

/-- The IEEE 754 binary64 format: radix `2`, precision `53`, exponents from `-1022` to `1023`. -/
def binary64 : FloatingPointFormat :=
  ⟨2, 53, -1022, 1023, le_rfl, by norm_num, by norm_num⟩

/-- The parameters of binary32. -/
@[simp] theorem binary32_radix : binary32.radix = 2 := (rfl)
@[simp, inherit_doc binary32_radix] theorem binary32_precision : binary32.precision = 24 := (rfl)
@[simp, inherit_doc binary32_radix] theorem binary32_emin : binary32.emin = -126 := (rfl)
@[simp, inherit_doc binary32_radix] theorem binary32_emax : binary32.emax = 127 := (rfl)

/-- The parameters of binary64. -/
@[simp] theorem binary64_radix : binary64.radix = 2 := (rfl)
@[simp, inherit_doc binary64_radix] theorem binary64_precision : binary64.precision = 53 := (rfl)
@[simp, inherit_doc binary64_radix] theorem binary64_emin : binary64.emin = -1022 := (rfl)
@[simp, inherit_doc binary64_radix] theorem binary64_emax : binary64.emax = 1023 := (rfl)

/-- The least positive subnormal number of binary64 is `2 ^ (-1074)`. -/
theorem binary64_spacing : binary64.spacing = 2 ^ (-1074 : ℤ) := by
  norm_num [spacing_def]

/-- The least positive subnormal number of binary32 is `2 ^ (-149)`. -/
theorem binary32_spacing : binary32.spacing = 2 ^ (-149 : ℤ) := by
  norm_num [spacing_def]

end FloatingPointFormat

end TauCeti
