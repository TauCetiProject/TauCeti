/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.LinearAlgebra.LinearMap.Coprod
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# Splitting coefficients for additive Haar measures

Let `p` and `q` be subspaces of a finite-dimensional real vector space `E`, with a fixed
Haar measure on each of the three spaces. The splitting coefficient is the absolute
determinant of addition from `p × q` to `E`, extended by zero when addition fails to be
bijective. It measures the volume of the sum of two unit-volume sets in complementary
subspaces. In particular the ambient measure enters in the numerator.

This is the measure factor in Arthur's splitting formula, where the two subspaces are
the relative real spaces attached to two Levi subgroups. Formulating it with independent
measures keeps track of all three normalizations, including on zero-dimensional spaces.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, pp. 97–101.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (p q : Submodule ℝ E)

/-- Addition from the product of two complementary subspaces is a measurable embedding. -/
theorem measurableEmbedding_prodEquivOfIsCompl (h : IsCompl p q) :
    MeasurableEmbedding (p.prodEquivOfIsCompl q h) :=
  (p.prodEquivOfIsCompl q h).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

variable (μ : Measure E) (ν : Measure p) (ρ : Measure q)
  [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [ρ.IsAddHaarMeasure]

open scoped Classical in
/-- The absolute determinant of addition from `p × q` to `E` with respect to the product
measure `ν.prod ρ` and the ambient measure `μ`. It vanishes for noncomplementary subspaces,
including when the dimensions do not add up. -/
def addHaarSplittingCoeff : ℝ≥0 :=
  if h : IsCompl p q then
    μ.addHaarScalarFactor ((ν.prod ρ).map (p.prodEquivOfIsCompl q h).toContinuousLinearEquiv)
  else 0

open scoped Classical in
theorem addHaarSplittingCoeff_def :
    p.addHaarSplittingCoeff q μ ν ρ =
      if h : IsCompl p q then
        μ.addHaarScalarFactor ((ν.prod ρ).map (p.prodEquivOfIsCompl q h).toContinuousLinearEquiv)
      else 0 := (rfl)

theorem addHaarSplittingCoeff_of_isCompl (h : IsCompl p q) :
    p.addHaarSplittingCoeff q μ ν ρ =
      μ.addHaarScalarFactor
        ((ν.prod ρ).map (p.prodEquivOfIsCompl q h).toContinuousLinearEquiv) := by
  rw [addHaarSplittingCoeff_def, dite_eq_left h]

@[simp] theorem addHaarSplittingCoeff_of_not_isCompl (h : ¬IsCompl p q) :
    p.addHaarSplittingCoeff q μ ν ρ = 0 := by
  simp [addHaarSplittingCoeff_def, h]

/-- Exactly the complementary pairs contribute with positive weight. -/
@[simp] theorem addHaarSplittingCoeff_pos_iff :
    0 < p.addHaarSplittingCoeff q μ ν ρ ↔ IsCompl p q := by
  by_cases h : IsCompl p q
  · rw [addHaarSplittingCoeff_of_isCompl p q μ ν ρ h]
    exact iff_of_true (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _) h
  · simp [h]

@[simp] theorem addHaarSplittingCoeff_eq_zero_iff :
    p.addHaarSplittingCoeff q μ ν ρ = 0 ↔ ¬IsCompl p q := by
  rw [← addHaarSplittingCoeff_pos_iff p q μ ν ρ, not_lt, nonpos_iff_eq_zero]

/-- The nonzero locus expressed directly in terms of the addition map. -/
theorem addHaarSplittingCoeff_ne_zero_iff_bijective :
    p.addHaarSplittingCoeff q μ ν ρ ≠ 0 ↔ Function.Bijective (p.subtype.coprod q.subtype) := by
  rw [← pos_iff_ne_zero, addHaarSplittingCoeff_pos_iff, LinearMap.bijective_coprod_iff]
  simp

/-- The coefficient is characterized by pushforward of the product measure under addition. -/
theorem addHaarSplittingCoeff_eq_iff (h : IsCompl p q) (c : ℝ≥0) :
    p.addHaarSplittingCoeff q μ ν ρ = c ↔
      μ = c • (ν.prod ρ).map (p.prodEquivOfIsCompl q h) := by
  rw [addHaarSplittingCoeff_of_isCompl p q μ ν ρ h, ← LinearEquiv.coe_toContinuousLinearEquiv']
  constructor
  · rintro rfl
    exact Measure.isAddLeftInvariant_eq_smul _ _
  · intro hc
    subst μ
    rw [Measure.addHaarScalarFactor_smul, Measure.addHaarScalarFactor_self, smul_eq_mul, mul_one]

/-- The change of variables for addition on complementary subspaces. -/
theorem eq_addHaarSplittingCoeff_smul_map (h : IsCompl p q) :
    μ = p.addHaarSplittingCoeff q μ ν ρ • (ν.prod ρ).map (p.prodEquivOfIsCompl q h) :=
  (p.addHaarSplittingCoeff_eq_iff q μ ν ρ h _).mp rfl

/-- Swapping the two subspaces preserves the coefficient. -/
theorem addHaarSplittingCoeff_comm :
    p.addHaarSplittingCoeff q μ ν ρ = q.addHaarSplittingCoeff p μ ρ ν := by
  by_cases h : IsCompl p q
  · rw [addHaarSplittingCoeff_eq_iff p q μ ν ρ h]
    have hswap : (ν.prod ρ).map (p.prodEquivOfIsCompl q h) =
        (ρ.prod ν).map (q.prodEquivOfIsCompl p h.symm) := by
      rw [← Measure.prod_swap (μ := ρ) (ν := ν),
        Measure.map_map (p.measurableEmbedding_prodEquivOfIsCompl q h).measurable measurable_swap]
      exact congrArg (fun e : (q × p) ≃ₗ[ℝ] E ↦ (ρ.prod ν).map e)
        (p.prodComm_trans_prodEquivOfIsCompl q h)
    rw [hswap]
    exact q.eq_addHaarSplittingCoeff_smul_map p μ ρ ν h.symm
  · simp [h, mt IsCompl.symm h]

/-- Changing the three Haar measures multiplies the splitting coefficient by the ambient
scale divided by the two subspace scales. The cross-multiplied form also applies when
the coefficient vanishes. -/
theorem addHaarSplittingCoeff_mul_addHaarScalarFactor_mul_addHaarScalarFactor
    (μ' : Measure E) (ν' : Measure p) (ρ' : Measure q)
    [μ'.IsAddHaarMeasure] [ν'.IsAddHaarMeasure] [ρ'.IsAddHaarMeasure] :
    p.addHaarSplittingCoeff q μ' ν' ρ' * (ν'.addHaarScalarFactor ν * ρ'.addHaarScalarFactor ρ) =
      μ'.addHaarScalarFactor μ * p.addHaarSplittingCoeff q μ ν ρ := by
  by_cases h : IsCompl p q
  · let e := (p.prodEquivOfIsCompl q h).toContinuousLinearEquiv
    have hprod : (ν'.prod ρ').map e =
        (ν'.addHaarScalarFactor ν * ρ'.addHaarScalarFactor ρ) • (ν.prod ρ).map e := by
      calc
        _ = ((ν'.addHaarScalarFactor ν • ν).prod (ρ'.addHaarScalarFactor ρ • ρ)).map e := by
          rw [← Measure.isAddLeftInvariant_eq_smul, ← Measure.isAddLeftInvariant_eq_smul]
        _ = _ := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
            Measure.map_smul _ e.continuous.measurable.aemeasurable]
    rw [addHaarSplittingCoeff_of_isCompl p q μ ν ρ h,
      ← Measure.addHaarScalarFactor_eq_mul μ' μ,
      ← addHaarSplittingCoeff_of_isCompl p q μ' ν ρ h, eq_comm,
      addHaarSplittingCoeff_eq_iff p q μ' ν ρ h]
    conv_lhs => rw [eq_addHaarSplittingCoeff_smul_map p q μ' ν' ρ' h]
    rw [← LinearEquiv.coe_toContinuousLinearEquiv', hprod, smul_smul]
  · simp [h]

/-- The measure of the image of an arbitrary set under addition. -/
theorem addHaar_image_prodEquivOfIsCompl (h : IsCompl p q) (s : Set (p × q)) :
    μ (p.prodEquivOfIsCompl q h '' s) =
      (p.addHaarSplittingCoeff q μ ν ρ : ℝ≥0∞) * (ν.prod ρ) s := by
  have he := p.measurableEmbedding_prodEquivOfIsCompl q h
  conv_lhs => rw [eq_addHaarSplittingCoeff_smul_map p q μ ν ρ h]
  rw [Measure.coe_nnreal_smul_apply, he.map_apply_image]

/-- Change of variables for the Bochner integral over a direct sum. -/
theorem integral_eq_addHaarSplittingCoeff_smul (h : IsCompl p q)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    ∫ x, f x ∂μ = p.addHaarSplittingCoeff q μ ν ρ •
      ∫ x : p × q, f (x.1 + x.2) ∂ν.prod ρ := by
  conv_lhs => rw [eq_addHaarSplittingCoeff_smul_map p q μ ν ρ h]
  simp only [integral_smul_nnreal_measure,
    (p.measurableEmbedding_prodEquivOfIsCompl q h).integral_map, coe_prodEquivOfIsCompl']

end Submodule
