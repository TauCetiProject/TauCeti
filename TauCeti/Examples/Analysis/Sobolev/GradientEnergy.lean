/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The solenoidal gradient-energy identity fails for gradient fields

The solenoidal identity `‖∇u‖²_{L²} = ½ ‖∇u - (∇u)†‖²_{L²}` of
`TauCeti.IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint` needs `div u = 0`. For the
gradient field `u = ∇φ` of a compactly supported `C²` function `φ`, whose derivative is the
Hessian `D²φ`:

* `integral_sq_hilbertSchmidtNorm_hessianOperator_sub_adjoint_div_two_eq_zero`: the right side
  `½ ‖D²φ - (D²φ)†‖²_{L²}` is zero, by `ContDiffAt.hessianOperator_sub_adjoint`;
* the left side is `‖D²φ‖²_{L²} = ‖Δφ‖²_{L²}`, by
  `TauCeti.integral_sq_hilbertSchmidtNorm_hessianOperator_eq_integral_trace_sq`;
* `integral_sq_hilbertSchmidtNorm_hessianOperator_pos`: when `E` has positive dimension and `μ`
  is a Haar measure, the left side is positive for every nonzero such `φ`, since a compactly
  supported function with vanishing Hessian vanishes, by
  `HasCompactSupport.eq_zero_of_fderiv_apply_eq_zero` applied to `∇φ` and then to `φ`;
* `integral_sq_hilbertSchmidtNorm_hessianOperator_ne_sub_adjoint_div_two`: hence the identity
  fails for every such `φ`, and `exists_integral_sq_hilbertSchmidtNorm_hessianOperator_ne` exhibits
  one, a smooth bump function.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped Gradient ContDiff

namespace TauCeti.Examples.GradientEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {φ : E → ℝ}

/-- For a gradient field `u = ∇φ`, the right side `½ ‖∇u - (∇u)†‖²_{L²}` of the solenoidal
gradient-energy identity is zero, because the Hessian `∇u = D²φ` is self-adjoint. -/
theorem integral_sq_hilbertSchmidtNorm_hessianOperator_sub_adjoint_div_two_eq_zero
    (μ : Measure E) (hφ : ContDiff ℝ 2 φ) :
    (∫ x, (hessianOperator φ x - adjoint (hessianOperator φ x)).hilbertSchmidtNorm ^ 2 ∂μ) / 2 =
      0 := by
  simp [fun x ↦ (hφ.contDiffAt (x := x)).hessianOperator_sub_adjoint]

/-- **The Hessian energy of a nonzero test function is positive.** On a space of positive
dimension with a Haar measure, a nonzero compactly supported `C²` function `φ` has
`0 < ∫ ‖D²φ‖_HS²`. -/
theorem integral_sq_hilbertSchmidtNorm_hessianOperator_pos [Nontrivial E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hne : φ ≠ 0) : 0 < ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ := by
  have hgrad : ContDiff ℝ 1 (∇ φ) := hφ.gradient_right (by norm_num)
  have hH : HasCompactSupport (hessianOperator φ) := by
    simpa only [← funext (fderiv_gradient φ)] using hc.gradient.fderiv (𝕜 := ℝ)
  -- Some Hessian is nonzero: otherwise `∇φ` and then `φ` vanish.
  obtain ⟨x, hx⟩ : ∃ x, hessianOperator φ x ≠ 0 := by
    by_contra! h
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hgrad₀ (x : E) : ∇ φ x = 0 :=
      hc.gradient.eq_zero_of_fderiv_apply_eq_zero (hgrad.differentiable one_ne_zero) hv
        (fun w ↦ by rw [fderiv_gradient, h, zero_apply]) x
    exact hne (funext (hc.eq_zero_of_fderiv_apply_eq_zero (hφ.differentiable two_ne_zero) hv
      fun w ↦ by rw [gradient_eq_zero_iff.1 (hgrad₀ w), zero_apply]))
  let b := stdOrthonormalBasis ℝ E
  let g : (E →L[ℝ] E) → ℝ := fun T ↦ ∑ i, ‖T (b i)‖ ^ 2
  have hg : Continuous g := by fun_prop
  simp only [sq_hilbertSchmidtNorm_eq_sum _ b]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
    (hg.comp (hφ.contDiff_hessianOperator (m := 0) (by norm_num)).continuous)
    (hH.comp_left (g := g) (by simp [g])) (fun y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) ?_
  intro hsum
  refine hx (ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦ ?_))
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 hsum i (Finset.mem_univ i)

/-- **The solenoidal identity fails for gradient fields.** On a space of positive dimension with a
Haar measure, every nonzero compactly supported `C²` function `φ` has
`‖D²φ‖²_{L²} ≠ ½ ‖D²φ - (D²φ)†‖²_{L²}`. -/
theorem integral_sq_hilbertSchmidtNorm_hessianOperator_ne_sub_adjoint_div_two [Nontrivial E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hne : φ ≠ 0) :
    ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ ≠
      (∫ x, (hessianOperator φ x - adjoint (hessianOperator φ x)).hilbertSchmidtNorm ^ 2 ∂μ) /
        2 := by
  rw [integral_sq_hilbertSchmidtNorm_hessianOperator_sub_adjoint_div_two_eq_zero μ hφ]
  exact (integral_sq_hilbertSchmidtNorm_hessianOperator_pos μ hφ hc hne).ne'

/-- A concrete gradient field violating the solenoidal identity: on a space of positive dimension
with a Haar measure, a smooth bump function `φ` has
`‖D²φ‖²_{L²} ≠ ½ ‖D²φ - (D²φ)†‖²_{L²}`. -/
theorem exists_integral_sq_hilbertSchmidtNorm_hessianOperator_ne [Nontrivial E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ ≠
        (∫ x, (hessianOperator φ x - adjoint (hessianOperator φ x)).hilbertSchmidtNorm ^ 2 ∂μ) /
          2 := by
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hne : (f : E → ℝ) ≠ 0 := fun h ↦ by
    simpa [f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] using
      congrFun h 0
  exact ⟨f, f.contDiff, f.hasCompactSupport,
    integral_sq_hilbertSchmidtNorm_hessianOperator_ne_sub_adjoint_div_two μ
      f.contDiff f.hasCompactSupport hne⟩

end TauCeti.Examples.GradientEnergy
