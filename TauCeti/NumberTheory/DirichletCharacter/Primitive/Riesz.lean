/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.RemainderMellin
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.Mellin
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.RayClass
public import TauCeti.NumberTheory.LFunctions.Hecke.RieszRemainder
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.Mellin
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Mellin
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne
import TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Mellin

/-!
# First Riesz remainders for primitive Dirichlet characters

Subtract the main term from the first Riesz sum of the twisted von Mangoldt coefficients.
The resulting remainder is continuous, intertwines inversion and complex conjugation, and has
an absolutely convergent upper Mellin transform on `1 < s.re`. The transform equals the
meromorphic Riesz expression, so estimates for the prime sum can be related to poles of that
expression.

For the bundle of an arbitrary Dirichlet character, `rieszRemainder_of` writes the remainder with
the entire L-function of the primitive character, the principal case included.

Under `PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter`, the ideal von Mangoldt
coefficients grouped by norm become `χ(n) Λ(n)`. The main-term corrections also agree, so the
rational ray class and Dirichlet remainders coincide. Their meromorphic Mellin expressions
agree as well: normalization from punctured germs does not depend on which value the input
L-function takes at its pole.

The normalization, conjugation and transform identities are those of Levent Alpöge's
`Deduction.Gchi`, `Deduction.Gchi_conj`, `Deduction.mellin_Gchi_modOne` and
`Deduction.mellin_Gchi_of_ne_one` in the formalization of the Riemann hypothesis for Dirichlet
L-functions.
-/

public section

open ArithmeticFunction Filter MeasureTheory Set TauCeti.LFunctions
open scoped LSeries.notation ComplexConjugate

namespace TauCeti.PrimitiveDirichletCharacter

/-- Grouping the ideal von Mangoldt coefficients of a rational primitive ray class character
by norm gives the twisted von Mangoldt coefficients of the corresponding Dirichlet character. -/
@[simp] theorem normCoeff_vonMangoldtTransform_toPrimitiveRayClassCharacter
    (ψ : PrimitiveDirichletCharacter) (n : ℕ) :
    normCoeff ℚ (IdealArithmeticFunction.vonMangoldtTransform
      (toPrimitiveRayClassCharacter ψ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)
        n = ψ.character n * Λ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let χ := (toPrimitiveRayClassCharacter ψ).character.toUnitaryIdealWeight
  let f := χ.toIdealArithmeticFunction
  have habs {s : ℂ} (hs : 1 < s.re) : idealAbscissaOfAbsConv ℚ f < s.re :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (f := f) (C := 1) (fun I ↦ by
      simpa [f] using χ.norm_le_one I) hs
  have hsum {s : ℂ} (hs : 1 < s.re) :=
    IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform (f := f) (habs hs)
  have htwo : 1 < (2 : ℂ).re := by norm_num
  have hseries : LSeries (normCoeff ℚ f) = LSeries (↗ψ.character) := by
    funext s
    exact LSeries_congr (fun {_} hk ↦ ψ.normCoeff_toPrimitiveRayClassCharacter hk) s
  suffices normCoeff ℚ f.vonMangoldtTransform n = (↗ψ.character * ↗Λ) n by
    simpa only [Pi.mul_apply] using this
  refine LSeries.eq_of_LSeries_eventually_eq (f := normCoeff ℚ f.vonMangoldtTransform)
    (g := ↗ψ.character * ↗Λ) ?_ ?_ ?_ hn
  · exact (LSeriesSummable_normCoeff ℚ (hsum htwo)).abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_top _)
  · have hχ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ.character htwo
    exact hχ.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    have hxval : idealAbscissaOfAbsConv ℚ χ.val.toIdealArithmeticFunction < (x : ℂ).re := by
      rw [← χ.toIdealArithmeticFunction_eq_val]
      exact habs hx'
    have hlog := χ.val.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform hxval
    rw [← χ.toIdealArithmeticFunction_eq_val] at hlog
    rw [LSeries_normCoeff ℚ (hsum hx'), ← neg_inj, ← hlog, hseries, logDeriv_apply,
      DirichletCharacter.LSeries_twist_vonMangoldt_eq _ hx', neg_div, neg_neg]

/-- The first Riesz Mellin expressions of a primitive Dirichlet character and its rational
ray class character agree as meromorphic normal forms. -/
@[simp] theorem rieszRemainderMellin_toPrimitiveRayClassCharacter
    (ψ : PrimitiveDirichletCharacter) :
    rieszRemainderMellin (heckeLFunctionC (toPrimitiveRayClassCharacter ψ).character) =
      rieszRemainderMellin ψ.character.LFunction :=
  rieszRemainderMellin_congr ψ.heckeLFunctionC_toPrimitiveRayClassCharacter_eventuallyEq


/-- The first Riesz sum of `χ(n) Λ(n)` after subtracting its main term. For the character of
conductor one the main term includes `y log y`, and its linear coefficient uses Euler's
constant. -/
noncomputable def rieszRemainder (χ : PrimitiveDirichletCharacter) (y : ℝ) : ℂ := by
  classical
  exact rieszSum (fun n ↦ χ.character n * (Λ n : ℂ)) y +
    if χ = 1 then
      (y : ℂ) * (1 + (Real.eulerMascheroniConstant : ℂ)) - (y : ℂ) * Real.log y
    else (y : ℂ) * logDeriv χ.character.LFunction 1

/-- The L-function of the trivial bundle is the Riemann zeta function. -/
theorem LFunction_character_one :
    (1 : PrimitiveDirichletCharacter).character.LFunction = riemannZeta := by
  rw [character_one]
  exact DirichletCharacter.LFunction_modOne_eq

/-- At conductor one the first Riesz remainder subtracts `y log y - (1 + γ) y` from the
untwisted sum. -/
@[simp] theorem rieszRemainder_one (y : ℝ) :
    (1 : PrimitiveDirichletCharacter).rieszRemainder y =
      rieszSum (fun n ↦ (Λ n : ℂ)) y +
        ((y : ℂ) * (1 + (Real.eulerMascheroniConstant : ℂ)) - (y : ℂ) * Real.log y) := by
  rw [rieszRemainder, ite_eq_left rfl]
  simp only [character_one_apply, one_mul]

/-- A nontrivial primitive character has only a linear main term, given by the logarithmic
derivative at `1`. -/
theorem rieszRemainder_of_ne_one {χ : PrimitiveDirichletCharacter} (hχ : χ ≠ 1) (y : ℝ) :
    χ.rieszRemainder y =
      rieszSum (fun n ↦ χ.character n * (Λ n : ℂ)) y +
        (y : ℂ) * logDeriv χ.character.LFunction 1 := by
  simp [rieszRemainder, hχ]

open Classical in
/-- The first Riesz remainder of the bundle `of χ` of a Dirichlet character `χ`, written with the
entire L-function `E` of its primitive character `χ°`: `rieszSum (χ° Λ) y + y (E′/E)(1)`, minus
`y log y - y` exactly when `χ` is principal. In that case `(E′/E)(1)` is Euler's constant. -/
theorem rieszRemainder_of {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) :
    (of χ).rieszRemainder y =
      rieszSum (fun n ↦ χ.primitiveCharacter n * (Λ n : ℂ)) y +
        y * logDeriv χ.primitiveCharacter.entireLFunction 1 -
          if χ = 1 then (y : ℂ) * Real.log y - y else 0 := by
  obtain rfl | hχ := eq_or_ne χ 1
  · -- the primitive character of a principal character is the character modulo `1`
    have key : ∀ (c : ℕ) [NeZero c], c = 1 →
        (∀ n : ℕ, (1 : DirichletCharacter ℂ c) n = 1) ∧
          logDeriv (DirichletCharacter.LFunctionTrivChar₁ c) 1 =
            (Real.eulerMascheroniConstant : ℂ) := by
      rintro c _ rfl
      exact ⟨fun n ↦ by simp, DirichletCharacter.logDeriv_LFunctionTrivChar₁_one_one⟩
    obtain ⟨h1, h2⟩ := key _ (DirichletCharacter.conductor_one (R := ℂ) (n := N))
    rw [of_one, rieszRemainder_one, DirichletCharacter.primitiveCharacter_one,
      DirichletCharacter.entireLFunction_one, h2, ite_eq_left rfl]
    simp only [h1, one_mul]
    ring
  · have hp : χ.primitiveCharacter ≠ 1 :=
      mt (DirichletCharacter.primitiveCharacter_eq_one_iff χ).mp hχ
    -- `(of χ).character` is `χ.primitiveCharacter`, at the level `χ.conductor`
    have hL : (of χ).character.LFunction = χ.primitiveCharacter.LFunction := by
      refine DirichletCharacter.LFunction_eq_of_changeLevel_eq (level_of χ)
        (DirichletCharacter.changeLevel_injective χ.conductor_dvd_level ?_)
      rw [← DirichletCharacter.changeLevel_trans, changeLevel_character_of,
        χ.changeLevel_primitiveCharacter]
    rw [rieszRemainder_of_ne_one (mt of_eq_one_iff.mp hχ), ite_eq_right hχ, sub_zero,
      DirichletCharacter.entireLFunction_of_ne_one hp, hL]
    simp only [character_of_apply_natCast]

open Complex in
/-- The real part of the first Riesz remainder has a quadratic upper bound on `y ≥ 1`. -/
theorem exists_re_rieszRemainder_le_rpow_two (χ : PrimitiveDirichletCharacter) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y ≥ 1, (χ.rieszRemainder y).re ≤ D * y ^ (2 : ℝ) := by
  let a (n : ℕ) := χ.character n * (Λ n : ℂ)
  let M := ∑' n : ℕ, ‖LSeries.term a (2 : ℂ) n‖
  have hM : 0 ≤ M := tsum_nonneg fun _ ↦ norm_nonneg _
  have hs : LSeriesSummable a (2 : ℂ) :=
    χ.character.LSeriesSummable_twist_vonMangoldt (by norm_num)
  have hsum (y : ℝ) (hy : 1 ≤ y) : (rieszSum a y).re ≤ M * y ^ (2 : ℝ) := by
    rw [mul_comm M]
    exact (re_le_norm _).trans (norm_rieszSum_le (σ := 2) (by norm_num) (zero_le_one.trans hy) hs)
  have hy₂ {y : ℝ} (hy : 1 ≤ y) : y ≤ y ^ (2 : ℝ) :=
    Real.self_le_rpow_of_one_le hy (by norm_num)
  by_cases hχ : χ = 1
  · let D : ℝ := 1 + Real.eulerMascheroniConstant
    refine ⟨M + |D|, add_nonneg hM (abs_nonneg _), fun y hy ↦ ?_⟩
    have ha : rieszSum a y = rieszSum (fun n ↦ (Λ n : ℂ)) y := by
      subst χ
      simp only [a, character_one_apply, one_mul]
    have hlin : y * D ≤ |D| * y ^ (2 : ℝ) := calc
      y * D ≤ y * |D| := mul_le_mul_of_nonneg_left (le_abs_self _) (zero_le_one.trans hy)
      _ ≤ |D| * y ^ (2 : ℝ) := by
        rw [mul_comm y]
        exact mul_le_mul_of_nonneg_left (hy₂ hy) (abs_nonneg _)
    rw [hχ, rieszRemainder_one, ← ha]
    simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, one_re, add_mul]
    have hlog : 0 ≤ y * Real.log y := mul_nonneg (zero_le_one.trans hy) (Real.log_nonneg hy)
    exact add_le_add (hsum y hy) ((sub_le_self _ hlog).trans hlin)
  · let d := logDeriv χ.character.LFunction 1
    refine ⟨M + ‖d‖, add_nonneg hM (norm_nonneg _), fun y hy ↦ ?_⟩
    rw [rieszRemainder_of_ne_one hχ, add_re, add_mul]
    refine add_le_add (hsum y hy) ((re_le_norm ((y : ℂ) * d)).trans ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hy), mul_comm y]
    exact mul_le_mul_of_nonneg_left (hy₂ hy) (norm_nonneg _)

/-- The ray class remainder of the rational character corresponding to a primitive
Dirichlet character is its Dirichlet remainder, including at conductor one. -/
@[simp] theorem rieszRemainder_toPrimitiveRayClassCharacter (ψ : PrimitiveDirichletCharacter)
    (y : ℝ) : (toPrimitiveRayClassCharacter ψ).rieszRemainder y = ψ.rieszRemainder y := by
  have hcoeff : (toPrimitiveRayClassCharacter ψ).rieszCoeff = fun n : ℕ ↦ ψ.character n * Λ n := by
    rw [PrimitiveRayClassCharacter.rieszCoeff_def]
    exact funext (normCoeff_vonMangoldtTransform_toPrimitiveRayClassCharacter ψ)
  by_cases hψ : ψ = 1
  · subst ψ
    simp only [toPrimitiveRayClassCharacter_one, PrimitiveRayClassCharacter.rieszCoeff_one,
      character_one_apply, one_mul] at hcoeff
    rw [toPrimitiveRayClassCharacter_one, PrimitiveRayClassCharacter.rieszRemainder_one,
      hcoeff, rieszRemainder_one, NumberField.eulerKroneckerConstant_rat]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  · have hη : toPrimitiveRayClassCharacter ψ ≠ 1 :=
      (toPrimitiveRayClassCharacter.injective.eq_iff' toPrimitiveRayClassCharacter_one).not.mpr hψ
    have hχ : ψ.character ≠ 1 := (character_eq_one_iff ψ).not.mpr hψ
    have hL : heckeLFunctionC (toPrimitiveRayClassCharacter ψ).character = ψ.character.LFunction :=
      funext fun _ ↦ ψ.heckeLFunctionC_toPrimitiveRayClassCharacter_apply (.inr hχ)
    rw [PrimitiveRayClassCharacter.rieszRemainder_of_ne_one _ hη, hcoeff, hL,
      rieszRemainder_of_ne_one hψ]

/-- The first Riesz remainder is continuous, including at the lower Mellin endpoint `1`. -/
theorem continuous_rieszRemainder (χ : PrimitiveDirichletCharacter) :
    Continuous χ.rieszRemainder := by
  by_cases hχ : χ = 1
  · subst χ
    refine ((continuous_rieszSum (fun n ↦ (Λ n : ℂ))).add
      ((Complex.continuous_ofReal.mul_const (1 + (Real.eulerMascheroniConstant : ℂ))).sub
        (Complex.continuous_ofReal.comp Real.continuous_mul_log))).congr fun y ↦ ?_
    simp only [rieszRemainder_one, Function.comp_apply, Complex.ofReal_mul, Pi.add_apply,
      Pi.sub_apply]
  · exact ((continuous_rieszSum (fun n ↦ χ.character n * (Λ n : ℂ))).add
      (Complex.continuous_ofReal.mul_const (logDeriv χ.character.LFunction 1))).congr
        fun y ↦ (rieszRemainder_of_ne_one hχ y).symm

/-- For a bundle equal to its inverse, the logarithmic derivative of its L-function commutes
with conjugation; in particular it is real at real arguments. -/
theorem logDeriv_LFunction_conj_of_inv_eq {χ : PrimitiveDirichletCharacter} (hχ : χ⁻¹ = χ)
    (s : ℂ) :
    logDeriv χ.character.LFunction (conj s) = conj (logDeriv χ.character.LFunction s) := by
  -- Compare the characters through their bundles, so no level transport is needed.
  obtain ⟨hd, he⟩ := of_eq_iff.1 (show of χ.character⁻¹ = χ by rw [of_inv, of_character, hχ])
  exact DirichletCharacter.logDeriv_LFunction_conj_of_inv_eq
    (by rw [← he, DirichletCharacter.changeLevel_self]) s

/-- The inverse character's first Riesz remainder is the complex conjugate of the original. -/
@[simp] theorem rieszRemainder_inv (χ : PrimitiveDirichletCharacter) (y : ℝ) :
    χ⁻¹.rieszRemainder y = conj (χ.rieszRemainder y) := by
  by_cases hχ : χ = 1
  · subst χ
    simp [rieszSum_def]
  · have hi : χ⁻¹ ≠ 1 := fun hi ↦ hχ (by
      simpa only [inv_inv, inv_one] using congrArg Inv.inv hi)
    have hlog : logDeriv (χ.character⁻¹).LFunction 1 =
        conj (logDeriv χ.character.LFunction 1) := by
      simpa only [map_one] using χ.character.logDeriv_LFunction_inv_conj 1
    simp [rieszRemainder_of_ne_one hi, rieszRemainder_of_ne_one hχ, character_inv,
      rieszSum_def, hlog, ← MulChar.star_apply']

/-- The conductor-one first Riesz remainder is real. -/
theorem ofReal_re_rieszRemainder_one (y : ℝ) :
    (((1 : PrimitiveDirichletCharacter).rieszRemainder y).re : ℂ) =
      (1 : PrimitiveDirichletCharacter).rieszRemainder y := by
  refine Complex.conj_eq_iff_re.mp ?_
  simpa only [inv_one] using (rieszRemainder_inv 1 y).symm

/-- For `1 < s.re`, the remainder in logarithmic coordinates has one-sided Laplace transform
given by the meromorphic Riesz expression. -/
theorem hasLaplace_rieszRemainder_comp_exp (χ : PrimitiveDirichletCharacter) {s : ℂ}
    (hs : 1 < s.re) :
    HasLaplace (χ.rieszRemainder ∘ Real.exp) s (rieszRemainderMellin χ.character.LFunction s) := by
  have h₀ : s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  have h₁ : s - 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simpa using sub_pos.mpr hs)
  -- The twisted prime sum contributes the same logarithmic derivative term in both cases.
  have hr : HasLaplace (rieszSum (fun n ↦ χ.character n * (Λ n : ℂ)) ∘ Real.exp) s
      (-logDeriv χ.character.LFunction s / (s * (s - 1))) := by
    have hsum : LSeriesSummable (fun n : ℕ ↦ χ.character n * (Λ n : ℂ)) s :=
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character hs
    have hlog : logDeriv χ.character.LFunction s =
        -LSeries (fun n : ℕ ↦ χ.character n * (Λ n : ℂ)) s :=
      χ.character.logDeriv_LFunction_eq_neg_LSeries hs
    rw [hlog, neg_neg, hasLaplace_comp_exp_iff]
    simpa only [Real.exp_zero, neg_add', smul_eq_mul, mul_comm] using
      And.intro (integrableOn_rieszSum_mul_cpow hs hsum) (integral_rieszSum_mul_cpow hs hsum)
  have hlin (c : ℂ) := (hasLaplace_exp_mul_pow 0 hs).const_smul c
  by_cases hχ : χ = 1
  · subst χ
    rw [LFunction_character_one] at hr ⊢
    have h := hr.add ((hlin (1 + (Real.eulerMascheroniConstant : ℂ))).sub
      (hasLaplace_exp_mul_pow 1 hs))
    rw [rieszRemainderMellin_riemannZeta hs]
    convert h using 1
    · ext u
      rw [Function.comp_apply, rieszRemainder_one]
      simp only [character_one_apply, one_mul]
      simp [Real.log_exp, mul_comm]
    · simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Nat.reduceAdd, pow_one,
        smul_eq_mul, Complex.ofReal_one]
      field_simp
      ring
  · have hc : χ.character ≠ 1 := (character_eq_one_iff χ).not.mpr hχ
    have h := hr.add (hlin (logDeriv χ.character.LFunction 1))
    rw [χ.character.rieszRemainderMellin_LFunction_of_ne_one hc hs]
    convert h using 1
    · ext u
      simp [rieszRemainder_of_ne_one hχ, mul_comm]
    · simp only [Nat.factorial_zero, Nat.cast_one, Nat.zero_add, pow_one, smul_eq_mul,
        Complex.ofReal_one]
      field_simp
      ring

/-- The upper Mellin integrand of the first Riesz remainder is absolutely integrable on
`Re s > 1`. -/
theorem integrableOn_rieszRemainder_mul_cpow (χ : PrimitiveDirichletCharacter) {s : ℂ}
    (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ ↦ χ.rieszRemainder y * (y : ℂ) ^ (-s - 1)) (Ioi 1) := by
  simpa only [Real.exp_zero, neg_add', smul_eq_mul, mul_comm] using
    ((hasLaplace_comp_exp_iff χ.rieszRemainder s _ 0).mp
      (hasLaplace_rieszRemainder_comp_exp χ hs)).1

/-- The upper Mellin integral of the first Riesz remainder equals its meromorphic expression
for `1 < s.re`. -/
theorem integral_rieszRemainder_mul_cpow (χ : PrimitiveDirichletCharacter) {s : ℂ}
    (hs : 1 < s.re) :
    ∫ y in Ioi (1 : ℝ), χ.rieszRemainder y * (y : ℂ) ^ (-s - 1) =
      rieszRemainderMellin χ.character.LFunction s := by
  simpa only [Real.exp_zero, neg_add', smul_eq_mul, mul_comm] using
    ((hasLaplace_comp_exp_iff χ.rieszRemainder s _ 0).mp
      (hasLaplace_rieszRemainder_comp_exp χ hs)).2

end TauCeti.PrimitiveDirichletCharacter
