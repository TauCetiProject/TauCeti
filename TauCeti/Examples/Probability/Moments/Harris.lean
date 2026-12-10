/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Harris
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reflection of the uniform cube

Reflecting every coordinate of the unit cube is an antithetic transformation. For the identity
on the unit interval the pair has covariance exactly -1/12 and its average is constant.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval

namespace TauCeti.Examples

/-- Coordinatewise reflection bounds the variance for every monotone observable of the cube. -/
theorem variance_unitCube_reflection_le {ι : Type*} [Fintype ι] {f : (ι → I) → ℝ}
    (hfm : Monotone f) (hf : MemLp f 2 (Measure.pi fun _ : ι ↦ volume)) :
    variance (fun x ↦ (f x + f (fun i ↦ unitInterval.symm (x i))) / 2)
      (Measure.pi fun _ : ι ↦ volume) ≤ variance f (Measure.pi fun _ : ι ↦ volume) / 2 := by
  apply variance_add_comp_antitone_div_two_le (fun _ : ι ↦ volume) hfm hf
    (T := fun x i ↦ unitInterval.symm (x i))
    (fun _ _ h i ↦ unitInterval.symm_le_symm.mpr (h i))
    (measurePreserving_pi _ _ (fun _ ↦ unitInterval.measurePreserving_symm))

private theorem unitInterval_integral_pow (n : ℕ) :
    (∫ x : I, (x : ℝ) ^ n) = 1 / (n + 1) := by
  rw [unitInterval.measurePreserving_subtypeVal.integral_comp
    unitInterval.measurableEmbedding_subtypeVal (fun x ↦ x ^ n),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

/-- Reflection of a uniform coordinate produces covariance -1/12 and a deterministic average. -/
theorem uniform_reflection_covariance_variance :
    covariance (fun x : I ↦ (x : ℝ)) (fun x : I ↦ (unitInterval.symm x : ℝ)) volume = -(1 / 12) ∧
      variance (fun x : I ↦ ((x : ℝ) + (unitInterval.symm x : ℝ)) / 2) volume = 0 := by
  let f := fun x : I ↦ (x : ℝ)
  have hf : MemLp f 2 volume := MemLp.of_bound (by fun_prop) 1 <|
    .of_forall fun x ↦ by simpa [f, Real.norm_eq_abs, abs_of_nonneg x.property.1] using x.property.2
  have hm : (∫ x : I, f x) = 1 / 2 := by
    simpa [f, show (1 : ℝ) + 1 = 2 by norm_num] using unitInterval_integral_pow 1
  have hs : (∫ x : I, f x ^ 2) = 1 / 3 := by
    simpa [f, show (2 : ℝ) + 1 = 3 by norm_num] using unitInterval_integral_pow 2
  constructor
  · simp_rw [unitInterval.coe_symm_eq]
    rw [covariance_const_sub_right (hf.integrable (by norm_num)), covariance_self hf.aemeasurable,
      variance_eq_sub hf, hm]
    simp only [Pi.pow_apply]
    rw [hs]
    norm_num
  · have he (x : I) : ((x : ℝ) + (unitInterval.symm x : ℝ)) / 2 = 1 / 2 := by
      rw [unitInterval.coe_symm_eq]
      ring
    simp_rw [he]
    rw [variance_eq_integral aemeasurable_const]
    simp

end TauCeti.Examples
