/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.Regulator
import TauCeti.NumberTheory.LSeries.Quadratic.EffectiveSiegel
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

/-!
# Uniform lower bounds for quadratic class numbers, strengthening Siegel's theorem

There is an absolute constant `c > 0` such that every real quadratic field `K` of discriminant
`D` satisfies `h R ≥ c √D / log D`, where `h` is its class number and `R` its regulator
(`TauCeti.NumberField.real_classNumber_mul_regulator_lower_bound`), and every imaginary quadratic
field satisfies `h ≥ c √|D| / log |D|`
(`TauCeti.NumberField.imaginary_classNumber_lower_bound_sqrt_div_log`).

These bounds are stronger than Siegel's classical theorem, which gives only, for each `ε > 0`, a
constant `c_ε > 0` with `h R ≥ c_ε D ^ (1 / 2 - ε)`, resp. `h ≥ c_ε |D| ^ (1 / 2 - ε)`, and whose
constant depends on `ε` (and, in Goldfeld's proof, ineffectively). Here one constant `c` serves
every field, and the loss is only a factor `log |D|`. The extra input is the uniform lower bound
`L(1, χ_D) ≥ c / log |D|`, which rests on the uniform exclusion of Landau–Siegel zeros
(`TauCeti.LFunctions.exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero`).

Both combine the class number formulas `h R = √D L(1, χ_D) / 2` and `h ≥ √|D| L(1, χ_D) / π`
(`TauCeti.NumberField.classNumber_mul_regulator_eq_LFunction_one`,
`TauCeti.NumberField.sqrt_mul_LFunction_one_re_div_le_classNumber`) with the bound
`L(1, χ_D) ≥ c / log |D|` for the character `χ_D` of a fundamental discriminant
(`TauCeti.fundamentalDiscriminantCharCast_LFunction_one_lower_bound`), applied to the discriminant
of the field. That bound has no case split on a possible exceptional character, unlike Goldfeld's
proof of Siegel's theorem behind `TauCeti.NumberField.imaginary_classNumber_lower_bound`. The Lean
statements are existential and do not record the effectivity of `c`.

Since `log |D| ≤ |D| ^ ε / ε`, the bounds give `h R ≥ c ε D ^ (1 / 2 - ε)` and
`h ≥ c ε |D| ^ (1 / 2 - ε)` for every `ε > 0`.

## Main results

* `TauCeti.NumberField.real_classNumber_mul_regulator_lower_bound`: `h R ≥ c √D / log D` for real
  quadratic fields.
* `TauCeti.NumberField.imaginary_classNumber_lower_bound_sqrt_div_log`:
  `h ≥ c √|D| / log |D|` for imaginary quadratic fields.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. 184 (2016), 949–990, §6 (the classical power form of Siegel's lower bound for real
  quadratic fields, `h⁺(D) log ε_D = 2 h R ≫ D ^ (1 / 2 - ε)`; the bounds here imply it).
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapters 6 and 21.
-/

public section

open Module NumberField TauCeti.Multiquadratic
open NumberField.QuadraticField (isFundamentalDiscr_discr)

namespace TauCeti.NumberField

universe u

/-- **A uniform lower bound for real quadratic class numbers and regulators.** There is an absolute
constant `c > 0` such that every real quadratic field `K` of discriminant `D` satisfies
`c √D / log D ≤ h R`, where `h` is the class number and `R` the regulator of `K`.

This strengthens Siegel's classical theorem, which gives for each `ε > 0` a constant `c_ε > 0` with
`c_ε D ^ (1 / 2 - ε) ≤ h R`; that form follows from this one. The uniform logarithmic bound uses the
uniform exclusion of Landau–Siegel zeros
(`TauCeti.LFunctions.exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero`), through
`TauCeti.fundamentalDiscriminantCharCast_LFunction_one_lower_bound`. -/
theorem real_classNumber_mul_regulator_lower_bound :
    ∃ c > 0, ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyReal K], finrank ℚ K = 2 →
      c * √|(discr K : ℝ)| / Real.log |(discr K : ℝ)| ≤
        classNumber K * NumberField.Units.regulator K := by
  obtain ⟨c, hc, hS⟩ := fundamentalDiscriminantCharCast_LFunction_one_lower_bound
  refine ⟨c / 2, by positivity, fun K _ _ _ hK ↦ ?_⟩
  have hχ := hS (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) (discr_ne_one (by omega))
  rw [← fundamentalDiscriminantCharCast_ringHomComp (R := ℤ) _ (Int.castRingHom ℂ),
    fundamentalDiscriminantCharCast_int, LFunction_one_eq_two_mul_classNumber_mul_regulator_div hK,
    Complex.ofReal_re] at hχ
  have hD : 0 < √|(discr K : ℝ)| := sqrt_abs_cast_discr_pos K
  calc c / 2 * √|(discr K : ℝ)| / Real.log |(discr K : ℝ)|
      = √|(discr K : ℝ)| * (c / Real.log |(discr K : ℝ)|) / 2 := by ring
    _ ≤ √|(discr K : ℝ)| *
          (2 * classNumber K * NumberField.Units.regulator K / √|(discr K : ℝ)|) / 2 := by
        gcongr
    _ = classNumber K * NumberField.Units.regulator K := by
        field_simp

/-- **A uniform lower bound for imaginary quadratic class numbers.** There is an absolute constant
`c > 0` such that every imaginary quadratic field `K` of discriminant `D` has class number at least
`c √|D| / log |D|`.

This strengthens Siegel's classical theorem, which gives for each `ε > 0` a constant `c_ε > 0` with
`c_ε |D| ^ (1 / 2 - ε) ≤ h`; that form follows from this one. The uniform logarithmic bound uses the
uniform exclusion of Landau–Siegel zeros
(`TauCeti.LFunctions.exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero`), through
`TauCeti.fundamentalDiscriminantCharCast_LFunction_one_lower_bound`. -/
theorem imaginary_classNumber_lower_bound_sqrt_div_log :
    ∃ c > 0, ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyComplex K], finrank ℚ K = 2 →
      c * √|(discr K : ℝ)| / Real.log |(discr K : ℝ)| ≤ classNumber K := by
  obtain ⟨c, hc, hS⟩ := fundamentalDiscriminantCharCast_LFunction_one_lower_bound
  refine ⟨c / Real.pi, div_pos hc Real.pi_pos, fun K _ _ _ hK ↦ ?_⟩
  calc c / Real.pi * √|(discr K : ℝ)| / Real.log |(discr K : ℝ)|
      = √|(discr K : ℝ)| * (c / Real.log |(discr K : ℝ)|) / Real.pi := by ring
    _ ≤ √|(discr K : ℝ)| * (DirichletCharacter.LFunction
          ((fundamentalDiscriminantChar (discr K)
            (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
            (Int.castRingHom ℂ)) 1).re / Real.pi := by
        gcongr
        rw [← fundamentalDiscriminantCharCast_int, fundamentalDiscriminantCharCast_ringHomComp]
        exact hS (discr K) _ (discr_ne_one (by omega))
    _ ≤ classNumber K := sqrt_mul_LFunction_one_re_div_le_classNumber hK

end TauCeti.NumberField
