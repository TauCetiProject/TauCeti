/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Basic facts about the discriminant of a number field

The discriminant of a number field is a nonzero integer (Mathlib's `NumberField.discr_ne_zero`), so
its absolute value is strictly positive and a nonzero natural number. Recording the `NeZero`
instances and absolute-value positivity lemmas lets `(discr K).natAbs` serve as the level of a
Dirichlet character whose `L`-function is taken, such as the quadratic character of a quadratic
field, and supplies `0 < |(discr K : ℝ)|` directly to analytic class-number bounds. A nontrivial
number field (`1 < Module.finrank ℚ K`) has `|discr K| > 2` by Hermite–Minkowski
(`NumberField.abs_discr_gt_two`), so its discriminant is not `1`.

## Main results

* `NumberField.instNeZeroDiscr`: `discr K ≠ 0`, as a `NeZero` instance.
* `NumberField.instNeZeroNatAbsDiscr`: `(discr K).natAbs ≠ 0`, as a `NeZero` instance.
* `NumberField.abs_discr_pos` and `NumberField.abs_cast_discr_pos`: `0 < |discr K|` in `ℤ` and in
  any strict ordered ring.
* `NumberField.isUnit_cast_discr`: `discr K` is a unit in every division ring of
  characteristic zero.
* `TauCeti.NumberField.discr_pow_finrank_dvd_discr` and
  `TauCeti.NumberField.natAbs_discr_pow_finrank_le`:
  discriminant divisibility and the resulting bound in a field extension.
* `TauCeti.NumberField.abs_cast_discr_le_rpow_finrank_div_of_le`: the corresponding real-power bound
  for the discriminant of a subfield.
* `RingEquiv.rootDiscr_eq` and `TauCeti.NumberField.rootDiscr_le_natAbs_discr`: invariance of the
  root discriminant under isomorphism and an upper bound by the absolute discriminant.
* `TauCeti.NumberField.rootDiscr_le_of_extension`: root discriminants do not decrease in extensions.
* `NumberField.one_le_abs_cast_discr`: `1 ≤ |(discr K : R)|` in any strict ordered ring.
* `NumberField.sqrt_abs_cast_discr_pos`: `0 < √|(discr K : ℝ)|`.
* `NumberField.discr_ne_one`: `discr K ≠ 1` whenever `1 < Module.finrank ℚ K`.
-/

public section

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The discriminant of a number field is nonzero, as a `NeZero` instance. -/
instance instNeZeroDiscr : NeZero (discr K) :=
  ⟨discr_ne_zero K⟩

/-- The absolute value of the discriminant of a number field is a nonzero level, as the
`L`-function of a Dirichlet character of that level requires. -/
instance instNeZeroNatAbsDiscr : NeZero (discr K).natAbs :=
  ⟨Int.natAbs_ne_zero.mpr (discr_ne_zero K)⟩

/-- The absolute value of the discriminant of a number field is strictly positive. -/
theorem abs_discr_pos (K : Type*) [Field K] [NumberField K] : 0 < |discr K| :=
  abs_pos.mpr (discr_ne_zero K)

/-- The absolute value of the cast of a number field discriminant into any strict ordered ring is
strictly positive. -/
theorem abs_cast_discr_pos (K : Type*) [Field K] [NumberField K]
    {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    0 < |(discr K : R)| :=
  abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))

/-- The discriminant of a number field is a unit in every division ring of characteristic zero. -/
theorem isUnit_cast_discr (K : Type*) [Field K] [NumberField K] (R : Type*) [DivisionRing R]
    [CharZero R] : IsUnit (discr K : R) :=
  .mk0 _ (Int.cast_ne_zero.mpr (discr_ne_zero K))

/-- The absolute value of the cast of a number field discriminant into any strict ordered ring is
at least one, so its logarithm is nonnegative. -/
theorem one_le_abs_cast_discr (K : Type*) [Field K] [NumberField K]
    {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    1 ≤ |(discr K : R)| := by
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

/-- The square root of the absolute value of a number field discriminant is strictly positive. -/
theorem sqrt_abs_cast_discr_pos (K : Type*) [Field K] [NumberField K] :
    0 < √|(discr K : ℝ)| :=
  Real.sqrt_pos.mpr (abs_cast_discr_pos K)

/-- The discriminant of a nontrivial number field (`1 < [K : ℚ]`) is not `1`. -/
theorem discr_ne_one (hK : 1 < Module.finrank ℚ K) : discr K ≠ 1 := by
  have := NumberField.abs_discr_gt_two (K := K) hK
  intro h
  simp [h] at this

end NumberField

/-- The root discriminant is invariant under field isomorphisms. -/
theorem RingEquiv.rootDiscr_eq {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) :
    NumberField.rootDiscr K = NumberField.rootDiscr L := by
  rw [NumberField.rootDiscr_def, NumberField.rootDiscr_def,
    NumberField.discr_eq_discr_of_ringEquiv K e, e.toRatAlgEquiv.toLinearEquiv.finrank_eq]

namespace TauCeti.NumberField

open _root_.NumberField (discr rootDiscr rootDiscr_def)

open scoped _root_.NumberField in
/-- In an extension of number fields, the base field discriminant raised to the relative
degree divides the extension field discriminant, by
`NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow`. -/
theorem discr_pow_finrank_dvd_discr (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] : discr F ^ Module.finrank F K ∣ discr K := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow,
    _root_.NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      F (𝓞 F) K (𝓞 K)]
  exact dvd_mul_left _ _

/-- The absolute discriminant of the base raised to the relative degree is bounded by the
absolute discriminant of the extension. -/
theorem natAbs_discr_pow_finrank_le (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] :
    (discr F).natAbs ^ Module.finrank F K ≤ (discr K).natAbs := by
  simpa only [Int.natAbs_pow] using
    Int.natAbs_le_of_dvd_ne_zero (discr_pow_finrank_dvd_discr F K)
      (_root_.NumberField.discr_ne_zero K)

/-- Taking the degree-normalized root does not increase the absolute discriminant. -/
theorem rootDiscr_le_natAbs_discr (K : Type*) [Field K] [NumberField K] :
    rootDiscr K ≤ (discr K).natAbs := by
  have hd : (1 : ℝ) ≤ (discr K).natAbs := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (discr K).natAbs)
  have hdeg : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  simp only [rootDiscr_def, ← Int.natCast_natAbs, Int.cast_natCast]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (inv_le_one_of_one_le₀ hdeg)

/-- The root discriminant cannot decrease in a number field extension. -/
theorem rootDiscr_le_of_extension (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] : rootDiscr F ≤ rootDiscr K := by
  have hdiscr := natAbs_discr_pow_finrank_le F K
  have hd : (Module.finrank F K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  simp only [rootDiscr_def, ← Int.natCast_natAbs, Int.cast_natCast]
  calc
    _ = (((discr F).natAbs : ℝ) ^ Module.finrank F K) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Module.finrank_mul_finrank ℚ F K]
      push_cast
      congr 1
      field_simp
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdiscr) (by positivity)

/-- If the discriminant of an extension of number fields has absolute value at most `D`,
the absolute discriminant of the base is at most `D ^ ([F : ℚ] / [K : ℚ])`. -/
theorem abs_cast_discr_le_rpow_finrank_div_of_le (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {D : ℝ} (hD : |(discr K : ℝ)| ≤ D) :
    |(discr F : ℝ)| ≤ D ^ ((Module.finrank ℚ F : ℝ) / Module.finrank ℚ K) := by
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans hD
  rw [div_eq_inv_mul, Real.rpow_mul hD₀]
  apply (Real.rpow_inv_le_iff_of_pos (abs_nonneg _) (Real.rpow_nonneg hD₀ _)
    (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))).mp
  calc
    _ = rootDiscr F := by rw [rootDiscr_def, Int.cast_abs]
    _ ≤ rootDiscr K := rootDiscr_le_of_extension F K
    _ ≤ _ := by
      rw [rootDiscr_def, Int.cast_abs]
      exact Real.rpow_le_rpow (abs_nonneg _) hD (by positivity)

end TauCeti.NumberField
