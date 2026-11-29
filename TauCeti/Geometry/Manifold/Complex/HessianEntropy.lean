/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Entropy for complex Hessian equations

For a reference form `κ` on an `n`-dimensional complex manifold, the entropy of a real function
`F` at exponent `p` is the integral of `exp(n F) |F|^p` against `κ^n`, divided by the volume
`∫ κ^n` (`TauCeti.hessianEntropy`). For a taming form, this entropy bounds the mass of the
exponential density and controls lower moments. These estimates split the pointwise bound
according to whether `|F| ≥ 1` and then use monotonicity of the top-form integral.

The definition and mass estimate are in Guo, Phong and Tong, *On L∞ estimates for complex
Monge–Ampère equations*, [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1),
equations (1.3) and (3.2). See ComplexHessianEquations §3.4.
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

private theorem continuous_hessianEntropyIntegrand {X : Type*} [TopologicalSpace X]
    {F : X → ℝ} {p : ℝ} (n : ℝ) (hF : Continuous F) (hp : 0 ≤ p) :
    Continuous (fun x ↦ Real.exp (n * F x) * |F x| ^ p) :=
  (Real.continuous_exp.comp (continuous_const.mul hF)).mul (hF.abs.rpow_const fun _ ↦ Or.inr hp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {F : X → ℝ} {p q : ℝ}

/-- The generalized entropy `Entₚ(F) = V⁻¹ ∫ exp(nF)·|F|ᵖ·κⁿ` with `V = ∫ κⁿ`. -/
def hessianEntropy (κ : SmoothTwoForm 𝓘(ℝ, E) X) (p : ℝ) (F : X → ℝ) : ℝ :=
  formPowIntegral κ (fun x ↦ Real.exp (finrank ℂ E * F x) * |F x| ^ p) / formPowIntegral κ 1

/-- The integral formula for the generalized entropy. -/
theorem hessianEntropy_def (κ : SmoothTwoForm 𝓘(ℝ, E) X) (p : ℝ) (F : X → ℝ) :
    hessianEntropy κ p F =
      formPowIntegral κ (fun x ↦ Real.exp (finrank ℂ E * F x) * |F x| ^ p) / formPowIntegral κ 1 :=
  (rfl)

/-- The entropy of the constant log-density `a` is `exp(n a) |a|^p` when the volume is nonzero. -/
theorem hessianEntropy_const (κ : SmoothTwoForm 𝓘(ℝ, E) X)
    (hV : formPowIntegral κ 1 ≠ 0) (a : ℝ) :
    hessianEntropy κ p (fun _ ↦ a) = Real.exp (finrank ℂ E * a) * |a| ^ p := by
  rw [hessianEntropy_def, div_formPowIntegral_const κ hV]

/-- The zero log-density has zero entropy at any nonzero exponent. -/
@[simp]
theorem hessianEntropy_zero (κ : SmoothTwoForm 𝓘(ℝ, E) X) (hp : p ≠ 0) :
    hessianEntropy κ p 0 = 0 := by
  simp only [hessianEntropy, Pi.zero_apply, abs_zero, Real.zero_rpow hp, mul_zero]
  -- The constant-zero function is zero in the function space.
  change formPowIntegral κ 0 / formPowIntegral κ 1 = 0
  rw [formPowIntegral_zero, zero_div]

namespace SmoothTwoForm

variable [NeZero (finrank ℂ E)]

/-- Entropy relative to a taming form is nonnegative. -/
theorem Tames.hessianEntropy_nonneg
    (hκ : κ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E X)) :
    0 ≤ hessianEntropy κ p F :=
  div_nonneg
    (hκ.formPowIntegral_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
    (hκ.formPowIntegral_nonneg fun _ ↦ zero_le_one)

/-- The normalized integral of `exp(nF)` is at most `Entₚ(F) + exp(n)`. -/
theorem Tames.div_formPowIntegral_exp_le_hessianEntropy_add_exp [CompactSpace X]
    (hκ : κ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hF : Continuous F) (hp : 0 ≤ p) :
    formPowIntegral κ (fun x ↦ Real.exp (finrank ℂ E * F x)) / formPowIntegral κ 1 ≤
      hessianEntropy κ p F + Real.exp (finrank ℂ E) := by
  have h_exp : Continuous (fun x ↦ Real.exp (finrank ℂ E * F x)) :=
    Real.continuous_exp.comp (continuous_const.mul hF)
  have hV : 0 ≤ formPowIntegral κ 1 := hκ.formPowIntegral_nonneg fun _ ↦ zero_le_one
  have hpoint (x : X) : Real.exp (finrank ℂ E * F x) ≤
      Real.exp (finrank ℂ E * F x) * |F x| ^ p + Real.exp (finrank ℂ E) := by
    by_cases hx : 1 ≤ |F x|
    · exact (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_rpow hx hp)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hFx : F x ≤ 1 := (le_abs_self _).trans (le_of_not_ge hx)
      have hle : Real.exp (finrank ℂ E * F x) ≤ Real.exp (finrank ℂ E) :=
        Real.exp_le_exp.mpr (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hFx (Nat.cast_nonneg (α := ℝ) (finrank ℂ E)))
      exact hle.trans (le_add_of_nonneg_left
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)))
  have h_entropy := continuous_hessianEntropyIntegrand (finrank ℂ E) hF hp
  have hsum : Continuous (fun x ↦
      Real.exp (finrank ℂ E * F x) * |F x| ^ p + Real.exp (finrank ℂ E)) :=
    h_entropy.add continuous_const
  have hle := hκ.formPowIntegral_mono h_exp hsum hpoint
  have h_const : formPowIntegral κ (fun _ ↦ Real.exp (finrank ℂ E)) =
      Real.exp (finrank ℂ E) * formPowIntegral κ 1 := by
    simpa only [Pi.one_apply, mul_one] using
      formPowIntegral_const_mul κ (Real.exp (finrank ℂ E)) 1
  rw [formPowIntegral_add κ h_entropy continuous_const, h_const] at hle
  refine (div_le_div_of_nonneg_right hle hV).trans ?_
  rw [add_div, hessianEntropy, mul_div_assoc]
  exact add_le_add_right
    ((mul_le_mul_of_nonneg_left (div_self_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)) _

/-- The lower moment is controlled by the higher moment plus the normalized exponential mass. -/
theorem Tames.hessianEntropy_le_add_div_formPowIntegral_exp [CompactSpace X]
    (hκ : κ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hF : Continuous F) (hq : 0 ≤ q) (hqp : q ≤ p) :
    hessianEntropy κ q F ≤ hessianEntropy κ p F +
      formPowIntegral κ (fun x ↦ Real.exp (finrank ℂ E * F x)) / formPowIntegral κ 1 := by
  have h_exp : Continuous (fun x ↦ Real.exp (finrank ℂ E * F x)) :=
    Real.continuous_exp.comp (continuous_const.mul hF)
  have hp := hq.trans hqp
  have hV : 0 ≤ formPowIntegral κ 1 := hκ.formPowIntegral_nonneg fun _ ↦ zero_le_one
  rw [hessianEntropy, hessianEntropy, ← add_div,
    ← formPowIntegral_add κ (continuous_hessianEntropyIntegrand (finrank ℂ E) hF hp) h_exp]
  refine div_le_div_of_nonneg_right (hκ.formPowIntegral_mono
    (continuous_hessianEntropyIntegrand (finrank ℂ E) hF hq)
    ((continuous_hessianEntropyIntegrand (finrank ℂ E) hF hp).add h_exp) fun x ↦ ?_) hV
  suffices |F x| ^ q ≤ |F x| ^ p + 1 by
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  by_cases hx : 1 ≤ |F x|
  · exact (Real.rpow_le_rpow_of_exponent_le hx hqp).trans (le_add_of_nonneg_right zero_le_one)
  · exact (Real.rpow_le_one (abs_nonneg _) (le_of_not_ge hx) hq).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))

/-- For normalized exponential mass, `Ent_q(F) ≤ Ent_p(F) + 1` whenever `0 ≤ q ≤ p`. -/
theorem Tames.hessianEntropy_le_add_one [CompactSpace X]
    (hκ : κ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hF : Continuous F) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hnorm : formPowIntegral κ (fun x ↦ Real.exp (finrank ℂ E * F x)) = formPowIntegral κ 1) :
    hessianEntropy κ q F ≤ hessianEntropy κ p F + 1 := by
  refine (hκ.hessianEntropy_le_add_div_formPowIntegral_exp hF hq hqp).trans ?_
  rw [hnorm]
  exact add_le_add_right (div_self_le_one (formPowIntegral κ 1)) _

end SmoothTwoForm

end TauCeti
