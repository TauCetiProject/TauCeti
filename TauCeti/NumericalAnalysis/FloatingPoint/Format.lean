/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Real.Basic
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

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., §2.1.1–2.1.2,
  pp. 16–19 (formats, subnormal numbers, and extremal values).
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1996, §2.1, pp. 40–41.
  His exponent convention uses significands in `[1/β, 1)` instead.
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

/-- The radix is strictly greater than one as a real number. -/
theorem one_lt_radix : 1 < (F.radix : ℝ) := by
  exact_mod_cast (by have := F.two_le_radix; omega : 1 < F.radix)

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

/-- The least normal number is representable even when its exponent is the least one. -/
@[simp] theorem minNormal_mem_numbers : F.minNormal ∈ F.numbers := by
  have hp : F.precision - 1 < F.precision := by have := F.two_le_precision; omega
  refine ⟨(F.radix : ℤ) ^ (F.precision - 1), F.emin, ⟨?_, le_rfl,
    F.emin_lt_emax.le⟩, ?_⟩
  · rw [abs_of_nonneg (pow_nonneg (by positivity) _)]
    apply pow_lt_pow_right₀ _ hp
    exact_mod_cast F.one_lt_radix
  · simpa only [value_def, Int.cast_pow, Int.cast_natCast, spacing_def] using
      F.minNormal_eq_mul_spacing.symm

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

/-- The least positive normal number lies in the normal range. -/
theorem minNormal_mem_normalRange : F.minNormal ∈ F.normalRange := by
  simpa only [mem_normalRange_iff, abs_of_pos F.minNormal_pos, le_refl, true_and] using
    F.abs_le_maxFinite F.minNormal_mem_numbers

end FloatingPointFormat

end TauCeti
