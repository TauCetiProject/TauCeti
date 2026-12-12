/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.TraceInversion
public import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Examples of the trace inversion condition

* For `F = ℚ`, where `discr ℚ = 1`, the integer `6` is admissible while `1` is not, although
  `discr ℚ ∣ 1`: the factor `6` is a separate requirement. Positivity excludes `0` and `-6`, which
  satisfy both divisibility conditions. Over `ℤ[1/6]` the coefficient ring has rank one.
* For `F = ℚ(i)`, where `discr F = -4`, the integer `6` is not admissible but `12` is, although a
  localization of a ring away from `6` is also a localization away from `12`. The condition is on
  the chosen integer, not on the coefficient ring. The coefficient ring has rank two over
  `ℤ[1/12]`.
-/

public section

open NumberField

namespace TauCeti

/-! ### The rational numbers -/

example : TraceInversion ℚ 6 := by
  norm_num

-- `discr ℚ = 1` divides `1`, but `6` does not.
example : ¬ TraceInversion ℚ 1 := by
  norm_num

-- `0` and `-6` satisfy both divisibility conditions but are not positive.
example : ¬ TraceInversion ℚ 0 ∧ ¬ TraceInversion ℚ (-6) := by
  norm_num

-- `2` and `3` are units in `ℤ[1/6]`.
example {R : Type*} [CommRing R] [IsLocalization.Away (6 : ℤ) R] :
    IsUnit (2 : R) ∧ IsUnit (3 : R) :=
  TraceInversion.isUnit_two_three (F := ℚ) (Δ := 6) (𝒪 := ℤ) (by norm_num)

-- The coefficient ring `𝒪_ℚ[1/6]` has rank one over `ℤ[1/6]`.
example {A R : Type*} [CommRing A] [Algebra ℤ A] [CommRing R] [Algebra (𝓞 ℚ) R] [Algebra A R]
    [IsLocalization.Away (6 : ℤ) A] [IsLocalization.Away (algebraMap ℤ (𝓞 ℚ) 6) R] :
    Module.finrank A R = 1 := by
  rw [finrank_localizationLocalization ℚ (𝓞 ℚ) (Δ := 6) (by norm_num), Module.finrank_self]

/-! ### The Gaussian rationals -/

example : ¬ TraceInversion (CyclotomicField 4 ℚ) 6 := by
  rw [traceInversion_iff, WorkedExamples.discr_cyclotomicField_four]
  norm_num

example : TraceInversion (CyclotomicField 4 ℚ) 12 := by
  rw [traceInversion_iff, WorkedExamples.discr_cyclotomicField_four]
  norm_num

-- Every localization of a ring away from `6` is also a localization away from `12`, so
-- `Δ = 6` and `Δ = 12` describe the same coefficient ring `ℤ[i][1/6]`.
example {𝒪 R : Type*} [CommRing 𝒪] [CommRing R] [Algebra 𝒪 R]
    [IsLocalization.Away (algebraMap ℤ 𝒪 6) R] : IsLocalization.Away (algebraMap ℤ 𝒪 12) R := by
  have h2 : IsUnit (algebraMap 𝒪 R (algebraMap ℤ 𝒪 2)) :=
    IsLocalization.Away.isUnit_of_dvd (algebraMap ℤ 𝒪 6) (map_dvd _ (by norm_num))
  rw [show (12 : ℤ) = 2 * 6 by norm_num, map_mul]
  exact IsLocalization.Away.mul_of_isUnit' _ _ h2

-- The coefficient ring `ℤ[i][1/12]` has rank two over `ℤ[1/12]`.
example {A R : Type*} [CommRing A] [Algebra ℤ A] [CommRing R]
    [Algebra (𝓞 (CyclotomicField 4 ℚ)) R] [Algebra A R] [IsLocalization.Away (12 : ℤ) A]
    [IsLocalization.Away (algebraMap ℤ (𝓞 (CyclotomicField 4 ℚ)) 12) R] :
    Module.finrank A R = 2 := by
  have := CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [finrank_localizationLocalization (CyclotomicField 4 ℚ) (𝓞 (CyclotomicField 4 ℚ)) (Δ := 12)
    (by norm_num)]
  -- `finrank ℚ K` uses the number-field `ℚ`-algebra, not `CyclotomicField.algebra`.
  convert IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by norm_num)) using 2
  · decide
  · convert this; exact Subsingleton.elim _ _

end TauCeti
