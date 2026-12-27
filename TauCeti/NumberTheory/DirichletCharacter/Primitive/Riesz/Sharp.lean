/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz.ExplicitFormula
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.LSeries.RiemannZeta.FirstRieszSum

/-!
# Sharp character sums from the first Riesz explicit formula

The first Riesz sum is affine on each closed unit interval. Its slope times the left
endpoint, minus its value there, is the inclusive sharp sum. In particular the unknown
linear correction at one drops out. For the principal character the same operation
on `y log y` produces a main term between the two endpoints.

Apply this identity to the completed zero formula for each primitive character. After
removing the smoothing the negative gamma poles cost a constant, and the origin costs
at most one logarithm. What remains to estimate is the completed zero series and its
unit increment at the integer part of the cutoff. The unit-step estimate is proved for
primitive ray class characters and specialized to the rational field.
-/

public section

open Complex Set
open scoped ArithmeticFunction

namespace TauCeti

namespace PrimitiveDirichletCharacter

open LFunctions

open Classical in
/-- The error after subtracting `x` for the principal character and zero otherwise is
bounded by the value and the unit increment of the first Riesz remainder. Only the
principal character incurs a rounding error. -/
theorem norm_sum_mul_vonMangoldt_sub_le_riesz_step (χ : PrimitiveDirichletCharacter)
    {x : ℝ} (hx : 0 ≤ x) :
    let n := (⌊x⌋₊ : ℝ)
    ‖(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, χ.character k * (Λ k : ℂ)) -
      (if χ = 1 then (x : ℂ) else 0)‖ ≤
        n * ‖χ.rieszRemainder (n + 1) - χ.rieszRemainder n‖ + ‖χ.rieszRemainder n‖ +
          if χ = 1 then 1 else 0 := by
  have he : toPrimitiveRayClassCharacter χ = 1 ↔ χ = 1 :=
    toPrimitiveRayClassCharacter.injective.eq_iff' toPrimitiveRayClassCharacter_one
  simpa only [PrimitiveRayClassCharacter.rieszCoeff_def,
    normCoeff_vonMangoldtTransform_toPrimitiveRayClassCharacter,
    rieszRemainder_toPrimitiveRayClassCharacter, he] using
    (toPrimitiveRayClassCharacter χ).norm_sum_rieszCoeff_sub_le_unit_step hx

-- The conductor-one formula has the same shape, with no logarithm at the origin.
private theorem exists_riesz_correction (χ : PrimitiveDirichletCharacter) :
    ∃ (a : ℝ) (b c : ℂ), 1 ≤ a ∧ ∀ y ≥ 1, χ.rieszRemainder y =
      rieszZeroSeries (dirichletData χ.character χ.isPrimitive).entireCompletion y +
        (rieszGammaCorrection a 2 y + (b + c * Real.log y)) := by
  by_cases hχ : χ = 1
  · subst χ
    refine ⟨2, Real.log (2 * Real.pi), 0, one_le_two, fun y hy ↦ ?_⟩
    rw [rieszRemainder_one_eq_riemannZetaRieszZeroSide hy, riemannZetaRieszZeroSide_def,
      dirichletData_entireCompletion_eq_zetaEntireCompletion_of_eq_one _ _ character_one,
      zero_mul, add_zero, add_assoc]
  · let m : ℂ := (meromorphicOrderAt χ.character.LFunction 0).untop₀
    refine ⟨χ.character.gammaPoleOffset, logDerivFinitePart χ.character.LFunction 0 + m, m, ?_, ?_⟩
    · rcases χ.character.even_or_odd with he | ho
      · rw [χ.character.gammaPoleOffset_of_even he]
        exact one_le_two
      · rw [χ.character.gammaPoleOffset_of_odd ho]
    · intro y hy
      rw [rieszRemainder_eq_rieszZeroSide χ hχ hy, DirichletCharacter.rieszZeroSide_def]
      dsimp only [m]
      ring

open Classical in
/-- After subtracting `x` for the principal character and zero otherwise, the error
in the sharp von Mangoldt sum is bounded using the completed Riesz zero series at the
integer part of `x` and its unit increment. The logarithmic error includes the gamma
poles, the origin and rounding the main term. -/
theorem exists_norm_sum_mul_vonMangoldt_sub_le_rieszZeroSeries (χ : PrimitiveDirichletCharacter) :
    let Z := rieszZeroSeries (dirichletData χ.character χ.isPrimitive).entireCompletion
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 2 ≤ x →
      let n := (⌊x⌋₊ : ℝ)
      ‖(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, χ.character k * (Λ k : ℂ)) -
        (if χ = 1 then (x : ℂ) else 0)‖ ≤
          n * ‖Z (n + 1) - Z n‖ + ‖Z n‖ + C * Real.log x := by
  intro Z
  obtain ⟨a, b, c, ha, h⟩ := exists_riesz_correction χ
  obtain ⟨B, hB, hb⟩ := exists_norm_rieszGammaCorrection_add_log_unit_step_le ha two_pos b c
  let E (t : ℝ) := rieszGammaCorrection a 2 t + (b + c * Real.log t)
  refine ⟨3 * B + 2, by positivity, fun {x} hx ↦ ?_⟩
  intro n
  have hx₁ := one_lt_two.le.trans hx
  have hn : 1 ≤ n := by
    have hn' : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx₁)
    unfold n
    exact_mod_cast hn'
  have hn₀ := zero_lt_one.trans_le hn
  have he : n * ‖E (n + 1) - E n‖ + ‖E n‖ + 1 ≤ (3 * B + 2) * Real.log x := by
    have hl := Real.one_half_le_log_of_two_le hx
    have hl' : Real.log n ≤ Real.log x :=
      Real.log_le_log hn₀ (Nat.floor_le (zero_le_one.trans hx₁))
    refine (add_le_add_left (hb n hn) 1).trans ?_
    linarith [mul_le_mul_of_nonneg_left (show 1 + Real.log n ≤ 3 * Real.log x by linarith) hB]
  have hround : (if χ = 1 then (1 : ℝ) else 0) ≤ 1 := by split <;> simp
  refine (norm_sum_mul_vonMangoldt_sub_le_riesz_step χ (zero_le_one.trans hx₁)).trans
    ((add_le_add le_rfl hround).trans ?_)
  rw [h n hn, h (n + 1) (by linarith), add_sub_add_comm]
  have h₁ := mul_le_mul_of_nonneg_left (norm_add_le (Z (n + 1) - Z n) (E (n + 1) - E n)) hn₀.le
  have h₂ := norm_add_le (Z n) (E n)
  exact (add_le_add_left (add_le_add h₁ h₂) 1).trans (by linarith)

end PrimitiveDirichletCharacter

end TauCeti
