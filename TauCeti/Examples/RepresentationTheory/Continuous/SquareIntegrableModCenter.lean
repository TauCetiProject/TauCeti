/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Essential
import Mathlib.MeasureTheory.Group.Measure

/-!
# Checks for square integrability modulo a central subgroup

The group is `ℝ`, written multiplicatively, and the representations are characters on `ℂ`.

* The trivial character is not square integrable modulo the trivial subgroup, for the image of a
  Haar measure (`not_isSquareIntegrableMod_bot_trivial`), but it is square integrable modulo the
  whole group, for any finite measure on the one-point quotient
  (`isSquareIntegrableMod_top_trivial`).
* The character `t ↦ exp t`, which is not unitary, is not square integrable modulo the whole group
  (`not_isSquareIntegrableMod_top_exp`), but it is essentially square integrable
  (`isEssentiallySquareIntegrableMod_top_exp`).
-/

public section

open MeasureTheory ContRepresentation

namespace TauCeti.SquareIntegrableModCenterExamples

/-- The trivial character of `ℝ` is not square integrable modulo the trivial subgroup. -/
theorem not_isSquareIntegrableMod_bot_trivial (μ : Measure (Multiplicative ℝ)) [μ.IsHaarMeasure] :
    ¬(trivial ℂ (Multiplicative ℝ) ℂ).IsSquareIntegrableMod ⊥ (μ.map QuotientGroup.mk) := by
  intro h
  have hfin := (h.isFiniteMeasure isUnitary_trivial).measure_univ_lt_top
  rw [Measure.map_apply QuotientGroup.measurable_coe .univ, Set.preimage_univ,
    measure_univ_of_isMulLeftInvariant] at hfin
  exact hfin.ne rfl

/-- The trivial character of `ℝ` is square integrable modulo the whole group. -/
theorem isSquareIntegrableMod_top_trivial
    (μ : Measure (Multiplicative ℝ ⧸ (⊤ : Subgroup (Multiplicative ℝ)))) [IsFiniteMeasure μ] :
    (trivial ℂ (Multiplicative ℝ) ℂ).IsSquareIntegrableMod ⊤ μ := by
  have h : (trivial ℂ (Multiplicative ℝ) ℂ).HasUnitaryCentralCharacter ⊤ :=
    hasUnitaryCentralCharacter_iff.2 ⟨1, fun z v ↦ by simp⟩
  refine h.isSquareIntegrableMod_iff.2 fun v w ↦ ?_
  have hconst : h.normCoeffMod v w = fun _ ↦ ‖inner ℂ v w‖ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H g => simp
  rw [hconst]
  exact memLp_const _

/-- The character `t ↦ exp t` of `ℝ`, with values in the units of `ℂ`. -/
noncomputable def expChar : Multiplicative ℝ →* ℂˣ where
  toFun t := Units.mk0 (Complex.exp t.toAdd) (Complex.exp_ne_zero _)
  map_one' := by ext; simp
  map_mul' s t := by ext; simp [Complex.exp_add]

@[simp]
theorem coe_expChar (t : Multiplicative ℝ) : (expChar t : ℂ) = Complex.exp t.toAdd :=
  (rfl)

theorem continuous_expChar : Continuous expChar := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp continuous_toAdd)
  · have h : (fun t ↦ ((expChar t)⁻¹ : ℂˣ).val) = fun t ↦ Complex.exp (-(t.toAdd : ℂ)) := by
      ext t
      simp [Complex.exp_neg]
    rw [h]
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp continuous_toAdd).neg

/-- The character `t ↦ exp t` is not square integrable modulo the whole group, because its values do
not have absolute value one. -/
theorem not_isSquareIntegrableMod_top_exp
    (μ : Measure (Multiplicative ℝ ⧸ (⊤ : Subgroup (Multiplicative ℝ)))) :
    ¬(charTwist expChar (trivial ℂ (Multiplicative ℝ) ℂ)).IsSquareIntegrableMod ⊤ μ := by
  intro h
  have h1 := h.hasUnitaryCentralCharacter.norm_inner_mul_right 1 1 1
    (Subgroup.mem_top (Multiplicative.ofAdd (1 : ℝ)))
  simp [Complex.norm_exp] at h1

/-- The character `t ↦ exp t` is essentially square integrable modulo the whole group. -/
theorem isEssentiallySquareIntegrableMod_top_exp
    (μ : Measure (Multiplicative ℝ ⧸ (⊤ : Subgroup (Multiplicative ℝ)))) [IsFiniteMeasure μ] :
    (charTwist expChar (trivial ℂ (Multiplicative ℝ) ℂ)).IsEssentiallySquareIntegrableMod ⊤ μ := by
  rw [isEssentiallySquareIntegrableMod_charTwist_iff continuous_expChar,
    isUnitary_trivial.isEssentiallySquareIntegrableMod_iff]
  exact isSquareIntegrableMod_top_trivial μ

end TauCeti.SquareIntegrableModCenterExamples
