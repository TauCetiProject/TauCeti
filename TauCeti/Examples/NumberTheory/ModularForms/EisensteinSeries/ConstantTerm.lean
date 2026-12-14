/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Normalized
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Checks for the normalizations and constant terms of Eisenstein series

* At level one, Mathlib's `E₄` has `a₀ = 1` and `a₁ = 240`. The series with both characters
  trivial in the divisor-sum normalization
  (`TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF`) has `aₙ = σ₃(n)` for `n ≥ 1`, so
  `a₁ = 1`, and `a₀ = -B₄ / 8 = 1/240`. Its `q`-expansion is that of `E₄` divided by `240`: the
  two normalizations are proportional, not equal.
* For the odd quadratic character `χ = (-3 / ·)` modulo `3`, `B₁,χ = 1/3 - 2/3 = -1/3`. In both
  orderings `(1, χ)` and `(χ, 1)` the normalized weight-one series
  (`TauCeti.EisensteinSeries.normalizedCharE1MF`) has `a₀ = -B₁,χ / 2 = 1/6` and `a₁ = 1`. The
  normalized weight-two series (`TauCeti.EisensteinSeries.normalizedCharG2MF`) keeps the Bernoulli
  term only when the first modulus is `1`, so in the second ordering, with first modulus `3`, it
  has `a₀ = 0`. There `χ(-1) · 1 = -1 ≠ (-1)²` breaks the parity condition of weight two, so that
  series is in fact identically zero (`TauCeti.EisensteinSeries.charG2MF_eq_zero`).
* `E₂(z) - 2 E₂(2z)` (`TauCeti.EisensteinSeries.correctedE2 2`) begins `-1 - 24 q - 24 q² - ⋯`,
  and at `t = 1` the correction `E₂(z) - E₂(z)` is zero.
-/

public section

open UpperHalfPlane ModularForm TauCeti TauCeti.EisensteinSeries
open scoped ArithmeticFunction.sigma

namespace TauCeti.Examples.EisensteinSeriesConstantTerm

local instance : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩

/-- Mathlib's `E₄ = 1 + 240 ∑ σ₃(n) qⁿ` against the divisor-sum normalization
`1/240 + ∑ σ₃(n) qⁿ` of the level-one series with trivial characters: the constant term of the
latter is `-B₄ / 8 = 1/240`, its first coefficient is `1`, and its `q`-expansion is that of `E₄`
divided by `240`. The two are not equal. -/
example : (qExpansion 1 E₄).coeff 0 = 1 ∧ (qExpansion 1 E₄).coeff 1 = 240 ∧
    (qExpansion 1 (normalizedCharEisensteinSeriesMF (1 : DirichletCharacter ℂ 1)
      (1 : DirichletCharacter ℂ 1) (k := 4) (N := 1) (by norm_num) (by norm_num))).coeff 0 =
        1 / 240 ∧
    (qExpansion 1 (normalizedCharEisensteinSeriesMF (1 : DirichletCharacter ℂ 1)
      (1 : DirichletCharacter ℂ 1) (k := 4) (N := 1) (by norm_num) (by norm_num))).coeff 1 = 1 ∧
    qExpansion 1 E₄ = (240 : ℂ) • qExpansion 1 (normalizedCharEisensteinSeriesMF
      (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (k := 4) (N := 1) (by norm_num)
      (by norm_num)) ∧
    qExpansion 1 E₄ ≠ qExpansion 1 (normalizedCharEisensteinSeriesMF
      (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (k := 4) (N := 1) (by norm_num)
      (by norm_num)) := by
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * (1 : DirichletCharacter ℂ 1) (-1) =
      (-1) ^ ((4 : ℕ) : ℤ) := by
    rw [DirichletCharacter.modOne_eq_one', one_mul]
    norm_num
  have h0 : (qExpansion 1 E₄).coeff 0 = 1 := EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have hn0 : (qExpansion 1 (normalizedCharEisensteinSeriesMF (1 : DirichletCharacter ℂ 1)
      (1 : DirichletCharacter ℂ 1) (k := 4) (N := 1) (by norm_num) (by norm_num))).coeff 0 =
        1 / 240 := by
    rw [qExpansion_normalizedCharEisensteinSeriesMF_coeff_zero _ _ _ _ hpar
      DirichletCharacter.isPrimitive_one_level_one, DirichletCharacter.generalizedBernoulli_modOne,
      bernoulli'_four]
    norm_num
  have hn1 := qExpansion_normalizedCharEisensteinSeriesMF_coeff_one (1 : DirichletCharacter ℂ 1)
    (1 : DirichletCharacter ℂ 1) (k := 4) (N := 1) (by norm_num) (by norm_num) hpar
    DirichletCharacter.isPrimitive_one_level_one
  have hsmul : qExpansion 1 E₄ = (240 : ℂ) • qExpansion 1 (normalizedCharEisensteinSeriesMF
      (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (k := 4) (N := 1) (by norm_num)
      (by norm_num)) := by
    ext n
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [h0, hn0]
      norm_num
    · rw [ModularForm.E₄_qExpansion_coeff_of_ne_zero hn,
        qExpansion_normalizedCharEisensteinSeriesMF_coeff _ _ _ _ hpar
          DirichletCharacter.isPrimitive_one_level_one hn,
        DirichletCharacter.twistedDivisorSum_modOne_eq_sigma]
      norm_num
  refine ⟨h0, ModularForm.E₄_qExpansion_coeff_one, hn0, hn1, hsmul, fun h ↦ ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [ModularForm.E₄_qExpansion_coeff_one, hn1] at h1
  norm_num at h1

/-- For `χ = (-3 / ·)` modulo `3`, `B₁,χ = -1/3`, and the normalized weight-one series of both
orderings `(1, χ)` and `(χ, 1)` have constant term `-B₁,χ / 2 = 1/6` and first coefficient `1`.
The normalized weight-two series has `a₀ = -B₂,φ / 4` if its first modulus is `1` and `a₀ = 0`
otherwise. In the ordering `(χ, 1)` the first modulus is `3`, so `a₀ = 0`. Since
`χ(-1) · 1 = -1 ≠ (-1)²`, that series is even identically zero. -/
example :
    (kroneckerChar ℂ (-3) (by decide) (by decide)).generalizedBernoulli 1 = -1 / 3 ∧
      (qExpansion 1 (normalizedCharE1MF (1 : DirichletCharacter ℂ 1)
        (kroneckerChar ℂ (-3) (by decide) (by decide)) (N := 3) (by decide))).coeff 0 = 1 / 6 ∧
      (qExpansion 1 (normalizedCharE1MF (1 : DirichletCharacter ℂ 1)
        (kroneckerChar ℂ (-3) (by decide) (by decide)) (N := 3) (by decide))).coeff 1 = 1 ∧
      (qExpansion 1 (normalizedCharE1MF (kroneckerChar ℂ (-3) (by decide) (by decide))
        (1 : DirichletCharacter ℂ 1) (N := 3) (by decide))).coeff 0 = 1 / 6 ∧
      (qExpansion 1 (normalizedCharE1MF (kroneckerChar ℂ (-3) (by decide) (by decide))
        (1 : DirichletCharacter ℂ 1) (N := 3) (by decide))).coeff 1 = 1 ∧
      (qExpansion 1 (normalizedCharG2MF (kroneckerChar ℂ (-3) (by decide) (by decide))
        (1 : DirichletCharacter ℂ 1) (N := 3) (by decide))).coeff 0 = 0 := by
  have hB : (kroneckerChar ℂ (-3) (by decide) (by decide)).generalizedBernoulli 1 = -1 / 3 := by
    rw [DirichletCharacter.generalizedBernoulli_one_kroneckerChar_neg_three]
    norm_num
  have hodd : kroneckerChar ℂ (-3) (by decide) (by decide) (-1) = -1 := by
    rw [kroneckerChar_neg_one]
    norm_num
  have hprim : (kroneckerChar ℂ (-3) (by decide) (by decide)).IsPrimitive :=
    conductor_kroneckerChar_eq_natAbs_of_prime _ _ (by decide)
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) *
      kroneckerChar ℂ (-3) (by decide) (by decide) (-1) = -1 := by
    rw [DirichletCharacter.modOne_eq_one', one_mul, hodd]
  have hpar' : kroneckerChar ℂ (-3) (by decide) (by decide) (-1) *
      (1 : DirichletCharacter ℂ 1) (-1) = -1 := by
    rw [mul_comm, hpar]
  have hne : kroneckerChar ℂ (-3) (by decide) (by decide) ≠ 1 := fun h ↦ by
    rw [h, MulChar.one_apply isUnit_one.neg] at hodd
    norm_num at hodd
  refine ⟨hB, ?_, qExpansion_normalizedCharE1MF_coeff_one _ _ _ hpar hprim, ?_,
    qExpansion_normalizedCharE1MF_coeff_one _ _ _ hpar'
      DirichletCharacter.isPrimitive_one_level_one, ?_⟩
  · rw [qExpansion_normalizedCharE1MF_coeff_zero _ _ _ hpar hprim, hB]
    norm_num
  · rw [qExpansion_normalizedCharE1MF_coeff_zero _ _ _ hpar'
      DirichletCharacter.isPrimitive_one_level_one, hB]
    norm_num
  · rw [qExpansion_normalizedCharG2MF_coeff_zero _ _ _ (Or.inl hne)
      DirichletCharacter.isPrimitive_one_level_one]
    norm_num

/-- `E₂(z) - 2 E₂(2z)` has first coefficients `(-1, -24, -24)`: the constant term is `1 - 2`, and
`aₙ = -24 (σ(n) - 2 σ(n / 2))`, with the second term only for even `n`. At `t = 1` the
correction is the zero form. -/
example : (qExpansion 1 (correctedE2 2)).coeff 0 = -1 ∧
    (qExpansion 1 (correctedE2 2)).coeff 1 = -24 ∧
    (qExpansion 1 (correctedE2 2)).coeff 2 = -24 ∧ correctedE2 1 = 0 := by
  have h1 : σ 1 1 = 1 := by decide
  have h2 : σ 1 2 = 3 := by decide
  refine ⟨?_, ?_, ?_, correctedE2_one⟩
  · rw [qExpansion_coeff_correctedE2]
    norm_num
  · rw [qExpansion_coeff_correctedE2]
    norm_num [h1]
  · rw [qExpansion_coeff_correctedE2]
    norm_num [h1, h2]

end TauCeti.Examples.EisensteinSeriesConstantTerm
