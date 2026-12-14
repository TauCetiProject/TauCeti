/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
public import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.LSeries.Quadratic.EffectiveSiegel
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

/-!
# Siegel's lower bounds for quadratic class numbers without an exceptional field

There is an absolute constant `c > 0` such that every real quadratic field `K` of discriminant
`D` satisfies `h R ≥ c √D / log D`, where `h` is its class number and `R` its regulator
(`TauCeti.NumberField.real_classNumber_mul_regulator_lower_bound`), and every imaginary quadratic
field satisfies `h ≥ c √|D| / log |D|`
(`TauCeti.NumberField.imaginary_classNumber_lower_bound_sqrt_div_log`).

Both combine the class number formulas `h R = √D L(1, χ_D) / 2` and `h ≥ √|D| L(1, χ_D) / π`
(`TauCeti.NumberField.classNumber_mul_regulator_eq_LFunction_one`,
`TauCeti.NumberField.sqrt_mul_LFunction_one_re_div_le_classNumber`) with Siegel's theorem in the
form `L(1, χ_D) ≥ c / log |D|` (`TauCeti.quadratic_LFunction_one_lower_bound`), applied to the
quadratic character `χ_D` of the discriminant at its level `|D|`. That form of Siegel's theorem
rests on the uniform exclusion of Landau–Siegel zeros and has no case split on a possible
exceptional character, unlike Goldfeld's proof behind
`TauCeti.NumberField.imaginary_classNumber_lower_bound`. The Lean statements are existential and do
not record the effectivity of `c`.

Since `log |D| ≤ |D| ^ ε / ε`, the bounds give `h R ≥ c ε D ^ (1 / 2 - ε)` and
`h ≥ c ε |D| ^ (1 / 2 - ε)` for every `ε > 0`.

## Main results

* `TauCeti.NumberField.fundamentalDiscriminantChar_LFunction_one_lower_bound`:
  `L(1, χ_D) ≥ c / log |D|` for the character `χ_D` of every fundamental discriminant `D ≠ 1`,
  in particular of every quadratic discriminant.
* `TauCeti.NumberField.real_classNumber_mul_regulator_lower_bound`: `h R ≥ c √D / log D` for real
  quadratic fields.
* `TauCeti.NumberField.imaginary_classNumber_lower_bound_sqrt_div_log`:
  `h ≥ c √|D| / log |D|` for imaginary quadratic fields.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. 184 (2016), 949–990, §6 (Siegel's lower bound for real quadratic fields, in the form
  `h⁺(D) log ε_D = 2 h R ≫ D ^ (1 / 2 - ε)`).
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapters 6 and 21.
-/

public section

open Module NumberField TauCeti.Multiquadratic

namespace TauCeti.NumberField

universe u

/-- **Siegel's theorem for the character of a fundamental discriminant.** There is an absolute
constant `c > 0` such that every fundamental discriminant `D ≠ 1` satisfies
`c / log |D| ≤ L(1, χ_D)`, read for the real part of `L(1, χ_D)`. This is
`TauCeti.quadratic_LFunction_one_lower_bound` applied to `χ_D` at its level `|D|`; the discriminant
of a quadratic field is such a `D` (`TauCeti.Multiquadratic.isFundamentalDiscr_discr`). -/
theorem fundamentalDiscriminantChar_LFunction_one_lower_bound :
    ∃ c > 0, ∀ (D : ℤ) (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs], D ≠ 1 →
      c / Real.log |(D : ℝ)| ≤ (DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) 1).re := by
  obtain ⟨c, hc, hS⟩ := quadratic_LFunction_one_lower_bound
  refine ⟨c, hc, fun D hD _ h1 ↦ ?_⟩
  have hχ := hS _ ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ))
    ((fundamentalDiscriminantChar_isQuadratic hD).comp _)
    ((MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
      (fundamentalDiscriminantChar_ne_one hD h1))
  rwa [Nat.cast_natAbs, Int.cast_abs] at hχ

/-- **Siegel's lower bound for real quadratic class numbers and regulators.** There is an absolute
constant `c > 0` such that every real quadratic field `K` of discriminant `D` satisfies
`c √D / log D ≤ h R`, where `h` is the class number and `R` the regulator of `K`. -/
theorem real_classNumber_mul_regulator_lower_bound :
    ∃ c > 0, ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K], finrank ℚ K = 2 →
      c * √|(discr K : ℝ)| / Real.log |(discr K : ℝ)| ≤
        classNumber K * NumberField.Units.regulator K := by
  obtain ⟨c, hc, hS⟩ := fundamentalDiscriminantChar_LFunction_one_lower_bound
  refine ⟨c / 2, by positivity, fun K _ _ _ hK ↦ ?_⟩
  have hχ := hS (discr K) (isFundamentalDiscr_discr hK) (discr_ne_one (by omega))
  rw [LFunction_one_eq_two_mul_classNumber_mul_regulator_div hK, Complex.ofReal_re] at hχ
  have hD : 0 < √|(discr K : ℝ)| := sqrt_abs_cast_discr_pos K
  calc c / 2 * √|(discr K : ℝ)| / Real.log |(discr K : ℝ)|
      = √|(discr K : ℝ)| * (c / Real.log |(discr K : ℝ)|) / 2 := by ring
    _ ≤ √|(discr K : ℝ)| *
          (2 * classNumber K * NumberField.Units.regulator K / √|(discr K : ℝ)|) / 2 := by
        gcongr
    _ = classNumber K * NumberField.Units.regulator K := by
        field_simp

/-- **Siegel's lower bound for imaginary quadratic class numbers.** There is an absolute constant
`c > 0` such that every imaginary quadratic field `K` of discriminant `D` has class number at least
`c √|D| / log |D|`. -/
theorem imaginary_classNumber_lower_bound_sqrt_div_log :
    ∃ c > 0, ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyComplex K], finrank ℚ K = 2 →
      c * √|(discr K : ℝ)| / Real.log |(discr K : ℝ)| ≤ classNumber K := by
  obtain ⟨c, hc, hS⟩ := fundamentalDiscriminantChar_LFunction_one_lower_bound
  refine ⟨c / Real.pi, div_pos hc Real.pi_pos, fun K _ _ _ hK ↦ ?_⟩
  calc c / Real.pi * √|(discr K : ℝ)| / Real.log |(discr K : ℝ)|
      = √|(discr K : ℝ)| * (c / Real.log |(discr K : ℝ)|) / Real.pi := by ring
    _ ≤ √|(discr K : ℝ)| * (DirichletCharacter.LFunction
          ((fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)).ringHomComp
            (Int.castRingHom ℂ)) 1).re / Real.pi := by
        gcongr
        exact hS (discr K) _ (discr_ne_one (by omega))
    _ ≤ classNumber K := sqrt_mul_LFunction_one_re_div_le_classNumber hK

end TauCeti.NumberField
