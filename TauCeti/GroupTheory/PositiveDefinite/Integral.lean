/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.GroupTheory.PositiveDefinite.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.Finset

/-!
# Averaging a positive-definite function

A positive-definite function `φ` on a group moves by little under averaging its left translates
against a probability measure `ν` whose mean `∫ φ dν` is close to `φ 1`: integrating the pointwise
estimate `Matrix.PosSemidef.norm_apply_sub_apply_sq_le` and applying the Cauchy–Schwarz inequality
bounds `‖φ x - ∫ φ (x * y) dν(y)‖ ^ 2` by `2 re (φ 1) (re (φ 1) - re (∫ φ dν))`, uniformly in `x`.
This is the estimate behind Raikov's theorem.

## Main results

* `Matrix.PosSemidef.norm_apply_sub_integral_apply_mul_sq_le`: for a measurable positive-definite
  function `φ` and a probability measure `ν`,
  `‖φ x - ∫ φ (x * y) dν(y)‖ ^ 2 ≤ 2 re (φ 1) (re (φ 1) - re (∫ φ dν))`.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, New Mathematical Monographs
  11, Cambridge University Press (2008), Proposition C.4.2.
-/

public section

open MeasureTheory
open scoped ComplexOrder

namespace Matrix.PosSemidef

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G] [MeasurableMul G] {φ : G → 𝕜}

/-- The integrated form of `Matrix.PosSemidef.norm_apply_sub_apply_sq_le`: averaging the left
translate `y ↦ φ (x * y)` of a measurable positive-definite function `φ` against a probability
measure `ν` moves the value `φ x` by at most `√(2 re (φ 1) (re (φ 1) - re (∫ φ dν)))`. -/
theorem norm_apply_sub_integral_apply_mul_sq_le
    (hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef) (hm : Measurable φ)
    (ν : Measure G) [IsProbabilityMeasure ν] (x : G) :
    ‖φ x - ∫ y, φ (x * y) ∂ν‖ ^ 2 ≤
      2 * RCLike.re (φ 1) * (RCLike.re (φ 1) - RCLike.re (∫ y, φ y ∂ν)) := by
  set A := RCLike.re (φ 1)
  have hb (z : G) : ‖φ z‖ ≤ A := hφ.norm_apply_le_re_apply_one z
  have hint : Integrable φ ν := .of_bound hm.aestronglyMeasurable A (.of_forall hb)
  have hintx : Integrable (fun y ↦ φ (x * y)) ν :=
    .of_bound (hm.comp (measurable_const_mul x)).aestronglyMeasurable A (.of_forall fun y ↦ hb _)
  set t : G → ℝ := fun y ↦ ‖φ x - φ (x * y)‖
  have ht2 : Integrable (fun y ↦ t y ^ 2) ν :=
    .of_bound (((integrable_const (φ x)).sub hintx).norm.aestronglyMeasurable.pow 2) ((2 * A) ^ 2)
      (.of_forall fun y ↦ by
        simp only [t, norm_pow, Real.norm_eq_abs, abs_norm]
        gcongr
        exact (norm_sub_le _ _).trans (by linarith [hb x, hb (x * y)]))
  have h₁ : φ x - ∫ y, φ (x * y) ∂ν = ∫ y, (φ x - φ (x * y)) ∂ν := by
    rw [integral_const_sub hintx, probReal_univ, one_smul]
  -- Cauchy–Schwarz for the square, then the pointwise estimate at `x` and `x * y`.
  have h₂ : (∫ y, t y ∂ν) ^ 2 ≤ ∫ y, t y ^ 2 ∂ν := by
    simpa using TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq t Set.univ
      (measure_ne_top ν _) ht2.integrableOn
  have h₃ : ∫ y, t y ^ 2 ∂ν ≤ ∫ y, 2 * A * (A - RCLike.re (φ y)) ∂ν := by
    refine integral_mono ht2 (((integrable_const _).sub hint.re).const_mul _) fun y ↦ ?_
    simpa [t] using hφ.norm_apply_sub_apply_sq_le x (x * y)
  have h₄ : ∫ y, 2 * A * (A - RCLike.re (φ y)) ∂ν = 2 * A * (A - RCLike.re (∫ y, φ y ∂ν)) := by
    rw [integral_const_mul, integral_const_sub hint.re, probReal_univ, one_smul, integral_re hint]
  calc ‖φ x - ∫ y, φ (x * y) ∂ν‖ ^ 2 ≤ (∫ y, t y ∂ν) ^ 2 := by
        rw [h₁]
        gcongr
        exact norm_integral_le_integral_norm _
    _ ≤ _ := h₂.trans (h₃.trans h₄.le)

end Matrix.PosSemidef
