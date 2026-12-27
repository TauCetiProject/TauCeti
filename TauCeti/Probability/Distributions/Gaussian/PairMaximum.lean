/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Algebra.Order.Ring.PosPart.Mul
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PositivePart

/-!
# Maximum of two independent Gaussian variables

For a common mean the difference is centered, so its positive part can be integrated
by scaling a standard Gaussian, even when one or both variances vanish.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℝ} {v₁ v₂ : ℝ≥0}

/-- Expected maximum of two independent real Gaussians with the same mean, including
the case of zero variance. -/
theorem ProbabilityTheory.IndepFun.integral_max_gaussianReal {X Y : Ω → ℝ}
    (h : IndepFun X Y P) (hX : HasLaw X (gaussianReal m v₁) P)
    (hY : HasLaw Y (gaussianReal m v₂) P) :
    ∫ ω, max (X ω) (Y ω) ∂P = m + √(((v₁ : ℝ) + v₂) / (2 * π)) := by
  have hx := hX.hasGaussianLaw.integrable
  have hy := hY.hasGaussianLaw.integrable
  have hd : HasLaw (Y - X) (gaussianReal 0 (v₂ + v₁)) P := by
    refine ⟨(hy.sub hx).aemeasurable, ?_⟩
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      gaussianReal_add_gaussianReal_of_indepFun h.symm.neg_right hY (gaussianReal_neg hX)
  let c := √((v₁ : ℝ) + v₂)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hmap : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 (v₂ + v₁) := by
    apply TauCeti.Probability.gaussianReal_zero_one_map_const_mul
    rw [NNReal.coe_add, add_comm (v₂ : ℝ)]
    exact Real.sq_sqrt (by positivity)
  have hp : ∫ ω, max (Y ω - X ω) 0 ∂P = √(((v₁ : ℝ) + v₂) / (2 * π)) := by
    have hd' := hd.integral_comp (f := fun z ↦ max z 0) (by fun_prop)
    simp only [Function.comp_def, Pi.sub_apply] at hd'
    rw [hd', ← hmap, integral_map (by fun_prop) (by fun_prop)]
    have hscale (z : ℝ) : max (c * z) 0 = c * max z 0 :=
      TauCeti.posPart_mul_of_nonneg_left hc z
    simp only [hscale, integral_const_mul]
    have hz := TauCeti.Probability.integral_max_sub_gaussianReal 0
    simp only [sub_zero, zero_mul, TauCeti.Probability.gaussianPDFReal_self,
      NNReal.coe_one, mul_one] at hz
    rw [hz, ← div_eq_mul_inv, Real.sqrt_div (by positivity)]
  have hi : Integrable (fun ω ↦ max (Y ω - X ω) 0) P :=
    (hy.sub hx).sup (integrable_zero _ _ _)
  simp_rw [← TauCeti.add_max_sub_zero_eq_max (X _) (Y _)]
  rw [integral_add hx hi, hp, hX.integral_gaussianReal]
