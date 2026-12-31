/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FokkerPlanck.Generator.Basic

import TauCeti.Analysis.Calculus.FDeriv.Hessian.HilbertSchmidt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedGradient.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The weighted elliptic estimate for the generator of the Gibbs law

Let `V` be a potential of class `C²` on a finite-dimensional real inner product space, with Gibbs
law `μ = gibbsMeasure V` and generator `L u = Δ u - ⟪∇ V, ∇ u⟫` (`TauCeti.gibbsGenerator`), and
suppose that its second derivative satisfies `‖D²V‖ ≤ c (1 + ‖DV‖)`. This file proves the `H²`
estimate for the resolvent equation `u - m - t L u = g`, `t > 0`, with `u` a test function and `m` a
constant:

`‖D²u‖ + ‖ ‖DV‖ ‖Du‖ ‖ ≤ C ‖g‖` in `L²(μ)`,

with a constant depending only on `c`, `t` and the dimension. The gradient of a confining potential
can be unbounded, so the second term is not controlled by `‖Du‖`. In the `L²` theory of
hypocoercivity for the Langevin dynamics, where `m` is the mean of `u`, this estimate bounds the
auxiliary operator composed with the transport part of the generator.

The weighted term is absorbed by the second derivative through the inequality
`∫ ‖∇ V‖² w² dμ ≤ C₁ (∫ w² dμ + ∫ ‖∇ w‖² dμ)`, which needs only the one-sided bound
`Δ V ≤ a (1 + ‖∇ V‖)`, and the second derivative is controlled by the integrated Bochner identity
`TauCeti.integral_sq_gibbsGenerator`.

No Poincaré inequality, no lower bound on `V` and no integrability of `exp (-V)` is assumed; if
`exp (-V)` is not integrable then `μ = 0` and every integral vanishes.

## Main results

* `TauCeti.integral_sq_norm_gradient_mul_sq_le`: the weighted bound for a test function `w`.
* `TauCeti.integral_sq_hilbertSchmidtNorm_hessianOperator_add_le`: the second derivative and the
  weighted gradient are bounded by `L u` and `∇ u`.
* `TauCeti.gibbs_elliptic_estimate_sq`: the elliptic estimate for squared norms, with an explicit
  constant and the Hilbert–Schmidt norm of the Hessian.
* `TauCeti.gibbs_elliptic_estimate_sq_iteratedFDeriv`: the elliptic estimate for squared norms with
  the operator norm of the second derivative and a different explicit constant, whose leading term
  is smaller.
* `TauCeti.gibbs_elliptic_estimate`: the elliptic estimate for norms, uniform in the potential.

## References

* J. Dolbeault, C. Mouhot and C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015), 3807–3828, Proposition 5 and Lemmas 6–8.
* M. Grothaus and P. Stilgenbauer, *Hypocoercivity for Kolmogorov backward evolution equations and
  applications*, J. Funct. Anal. 267 (2014), 3515–3556, Section 5.
* C. Villani, *Hypocoercivity*, Mem. Amer. Math. Soc. 202 (2009), no. 950, Lemma A.18.
-/

public section

open MeasureTheory InnerProductSpace
open scoped Gradient Laplacian

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V u w : E → ℝ} {a c : ℝ}

/-- The constant in a bound of the second derivative by the first is non-negative. -/
private theorem nonneg_of_forall_norm_fderiv_fderiv_le
    (hc : ∀ x, ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ c * (1 + ‖fderiv ℝ V x‖)) : 0 ≤ c := by
  have h : 0 ≤ c * (1 + ‖fderiv ℝ V 0‖) := (norm_nonneg (fderiv ℝ (fderiv ℝ V) 0)).trans (hc 0)
  exact nonneg_of_mul_nonneg_left h (by positivity)

variable [FiniteDimensional ℝ E]

/-- A bound of the second derivative by the first gives a one-sided bound of the Laplacian by the
gradient, with the constant multiplied by the dimension. -/
private theorem laplacian_le_of_norm_fderiv_fderiv_le {x : E}
    (hc : ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ c * (1 + ‖fderiv ℝ V x‖)) :
    Δ V x ≤ Module.finrank ℝ E * c * (1 + ‖∇ V x‖) := by
  rw [norm_gradient_eq_norm_fderiv, mul_assoc]
  exact (Real.le_norm_self _).trans ((norm_laplacian_le V x).trans (by gcongr))

/-- The pointwise inequality behind `TauCeti.integral_sq_norm_gradient_mul_sq_le`, for the value `r`
and the gradient `z` of the test function: the last term integrates to zero. -/
private theorem sq_norm_gradient_mul_sq_le {x : E} (ha : Δ V x ≤ a * (1 + ‖∇ V x‖)) (r : ℝ)
    (z : E) :
    ‖∇ V x‖ ^ 2 * r ^ 2 ≤ 2 * a * (1 + a) * r ^ 2 + 8 * ‖z‖ ^ 2 -
      2 * (r ^ 2 * gibbsGenerator V V x + ⟪(2 * r) • z, ∇ V x⟫_ℝ) := by
  have h₂ : r * ⟪z, ∇ V x⟫_ℝ ≤ |r| * (‖z‖ * ‖∇ V x‖) :=
    (le_abs_self _).trans <| by rw [abs_mul]; gcongr; exact abs_real_inner_le_norm _ _
  rw [gibbsGenerator_apply, real_inner_self_eq_norm_sq, real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg r), sq_abs r,
    sq_nonneg (|r| * ‖∇ V x‖ - 4 * ‖z‖), sq_nonneg (r * (‖∇ V x‖ - 2 * a))]

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **The gradient of the potential is controlled in `L²` by one derivative.** If `V` is `C²` with
`Δ V ≤ a (1 + ‖∇ V‖)`, then for every test function `w` of class `C¹`,
`∫ ‖∇ V‖² w² dμ ≤ 2 a (1 + a) ∫ w² dμ + 8 ∫ ‖∇ w‖² dμ`, with `μ` the Gibbs law of `V`. The
hypothesis holds with `a = c dim E` if `‖D²V‖ ≤ c (1 + ‖DV‖)`. -/
theorem integral_sq_norm_gradient_mul_sq_le (hV : ContDiff ℝ 2 V)
    (ha : ∀ x, Δ V x ≤ a * (1 + ‖∇ V x‖)) (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) :
    ∫ x, ‖∇ V x‖ ^ 2 * w x ^ 2 ∂gibbsMeasure V ≤
      2 * a * (1 + a) * ∫ x, w x ^ 2 ∂gibbsMeasure V +
        8 * ∫ x, ‖∇ w x‖ ^ 2 ∂gibbsMeasure V := by
  have hgV := hV.continuous_gradient two_ne_zero
  have hgw := hw.continuous_gradient one_ne_zero
  have hw₀ := hw.continuous
  have hw₂c : HasCompactSupport fun x ↦ w x ^ 2 := hwc.comp_left (g := (· ^ 2)) (by simp)
  have hW : Integrable (fun x ↦ w x ^ 2) (gibbsMeasure V) :=
    hw₀.integrable_sq_of_hasCompactSupport hwc
  have hG : Integrable (fun x ↦ ‖∇ w x‖ ^ 2) (gibbsMeasure V) :=
    hgw.integrable_norm_sq_of_hasCompactSupport hwc.gradient
  have hI : Integrable (fun x ↦ ‖∇ V x‖ ^ 2 * w x ^ 2) (gibbsMeasure V) := by
    simpa using hgV.norm.integrable_sq_mul_norm_sq_of_hasCompactSupport hw₀ hwc
  have hP : Integrable (fun x ↦ w x ^ 2 * gibbsGenerator V V x) (gibbsMeasure V) :=
    (hw₀.pow 2).integrable_mul_of_continuousOn hw₂c subset_rfl
      ((hV.of_le one_le_two).continuous_gibbsGenerator hV).continuousOn
  have hgrad (x : E) : ∇ (fun y ↦ w y ^ 2) x = (2 * w x) • ∇ w x := by
    simp only [pow_two]
    rw [gradient_fun_mul (hw.differentiable one_ne_zero x) (hw.differentiable one_ne_zero x),
      conj_trivial, ← add_smul, two_mul]
  have hQ : Integrable (fun x ↦ ⟪∇ (fun y ↦ w y ^ 2) x, ∇ V x⟫_ℝ) (gibbsMeasure V) :=
    ((hw.pow 2).continuous_gradient one_ne_zero).integrable_inner_of_hasCompactSupport_left hgV
      hw₂c.gradient
  -- Test the potential itself against `w ^ 2`.
  have hgreen := integral_mul_gibbsGenerator_of_hasCompactSupport_left (hV.of_le one_le_two)
    (hw.pow 2) hw₂c hV
  have hpt (x : E) : ‖∇ V x‖ ^ 2 * w x ^ 2 ≤ 2 * a * (1 + a) * w x ^ 2 + 8 * ‖∇ w x‖ ^ 2 -
      2 * (w x ^ 2 * gibbsGenerator V V x + ⟪∇ (fun y ↦ w y ^ 2) x, ∇ V x⟫_ℝ) := by
    rw [hgrad]
    exact sq_norm_gradient_mul_sq_le (ha x) (w x) (∇ w x)
  have hP' : ∫ x, (w x ^ 2 * gibbsGenerator V V x + ⟪∇ (fun y ↦ w y ^ 2) x, ∇ V x⟫_ℝ)
      ∂gibbsMeasure V = 0 := by
    rw [integral_add hP hQ, hgreen, neg_add_cancel]
  have hR₁ : Integrable (fun x ↦ 2 * a * (1 + a) * w x ^ 2 + 8 * ‖∇ w x‖ ^ 2) (gibbsMeasure V) :=
    (hW.const_mul _).add (hG.const_mul _)
  have hR₂ : Integrable (fun x ↦ 2 * (w x ^ 2 * gibbsGenerator V V x +
      ⟪∇ (fun y ↦ w y ^ 2) x, ∇ V x⟫_ℝ)) (gibbsMeasure V) := (hP.add hQ).const_mul 2
  refine (integral_mono hI (hR₁.sub hR₂) hpt).trans_eq ?_
  rw [integral_sub' hR₁ hR₂, integral_add (hW.const_mul _) (hG.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, hP', mul_zero, sub_zero]

/-- The bound of `TauCeti.integral_sq_norm_gradient_mul_sq_le` for the gradient of a test function
`u` of class `C²`: if `Δ V ≤ a (1 + ‖∇ V‖)`, then
`∫ ‖∇ V‖² ‖∇ u‖² dμ ≤ 2 a (1 + a) ∫ ‖∇ u‖² dμ + 8 ∫ ‖D²u‖_HS² dμ`. -/
theorem integral_sq_norm_gradient_mul_sq_norm_gradient_le (hV : ContDiff ℝ 2 V)
    (ha : ∀ x, Δ V x ≤ a * (1 + ‖∇ V x‖)) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    ∫ x, ‖∇ V x‖ ^ 2 * ‖∇ u x‖ ^ 2 ∂gibbsMeasure V ≤
      2 * a * (1 + a) * ∫ x, ‖∇ u x‖ ^ 2 ∂gibbsMeasure V +
        8 * ∫ x, (hessianOperator u x).hilbertSchmidtNorm ^ 2 ∂gibbsMeasure V := by
  let b := stdOrthonormalBasis ℝ E
  have hdu (i) : ContDiff ℝ 1 fun y ↦ fderiv ℝ u y (b i) :=
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hduc (i) : HasCompactSupport fun y ↦ fderiv ℝ u y (b i) := huc.fderiv_apply ℝ (b i)
  have hgV := hV.continuous_gradient two_ne_zero
  have hdu₀ (i) := (hdu i).continuous
  have hgdu (i) := (hdu i).continuous_gradient one_ne_zero
  have hi₁ (i) : Integrable (fun x ↦ ‖∇ V x‖ ^ 2 * fderiv ℝ u x (b i) ^ 2) (gibbsMeasure V) := by
    simpa using hgV.norm.integrable_sq_mul_norm_sq_of_hasCompactSupport (hdu₀ i) (hduc i)
  have hi₂ (i) : Integrable (fun x ↦ fderiv ℝ u x (b i) ^ 2) (gibbsMeasure V) :=
    (hdu₀ i).integrable_sq_of_hasCompactSupport (hduc i)
  have hi₃ (i) : Integrable (fun x ↦ ‖∇ (fun y ↦ fderiv ℝ u y (b i)) x‖ ^ 2) (gibbsMeasure V) :=
    (hgdu i).integrable_norm_sq_of_hasCompactSupport (hduc i).gradient
  -- Sum the scalar bound over the derivatives of `u` along an orthonormal basis.
  have hsum (x : E) : ∑ i, fderiv ℝ u x (b i) ^ 2 = ‖∇ u x‖ ^ 2 := by
    simpa [inner_gradient_left] using b.sum_sq_norm_inner_left (∇ u x)
  have hsum₂ (x : E) : ∑ i, ‖∇ (fun y ↦ fderiv ℝ u y (b i)) x‖ ^ 2 =
      (hessianOperator u x).hilbertSchmidtNorm ^ 2 :=
    (hu.contDiffAt.sq_hilbertSchmidtNorm_hessianOperator_eq_sum b).symm
  simp only [← hsum, ← hsum₂, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ hi₁ i, integral_finsetSum _ fun i _ ↦ hi₂ i,
    integral_finsetSum _ fun i _ ↦ hi₃ i, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ integral_sq_norm_gradient_mul_sq_le hV ha (hdu i) (hduc i)

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- The energy of the second derivative with the operator norm is at most the one with the
Hilbert–Schmidt norm. -/
private theorem integral_sq_norm_iteratedFDeriv_two_le (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    ∫ x, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 ∂gibbsMeasure V ≤
      ∫ x, (hessianOperator u x).hilbertSchmidtNorm ^ 2 ∂gibbsMeasure V := by
  have hH := (hu.contDiff_hessianOperator (m := 0) (by simp)).continuous
  have hHS : Continuous fun x ↦ (hessianOperator u x).hilbertSchmidtNorm ^ 2 :=
    (ContinuousLinearMap.continuous_hilbertSchmidtNorm.comp hH).pow 2
  have hHc : HasCompactSupport (hessianOperator u) := by
    simpa [funext (fderiv_gradient u)] using hasCompactSupport_iteratedGradientChain huc 1
  refine integral_mono_of_nonneg (.of_forall fun x ↦ by positivity)
    (hHS.integrable_of_hasCompactSupport <| hHc.comp_left
      (g := fun T : E →L[ℝ] E ↦ T.hilbertSchmidtNorm ^ 2) (by simp)) (.of_forall fun x ↦ ?_)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_iteratedFDeriv_two_le_hilbertSchmidtNorm_hessianOperator u x) 2

/-- The Bochner identity bounds the Hessian energy of a test function `u` by `∫ (L u)² dμ`, up to a
small multiple of the weighted gradient energy: if `‖D²V‖ ≤ c (1 + ‖DV‖)`, then
`∫ ‖D²u‖_HS² dμ ≤ ∫ (L u)² dμ + (c + δ⁻¹ c² / 4) ∫ ‖∇ u‖² dμ + δ ∫ ‖∇ V‖² ‖∇ u‖² dμ` for
`δ > 0`. -/
private theorem integral_sq_hilbertSchmidtNorm_hessianOperator_le (hV : ContDiff ℝ 2 V)
    (hc : ∀ x, ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ c * (1 + ‖fderiv ℝ V x‖))
    (hu : ContDiff ℝ 3 u) (huc : HasCompactSupport u) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, (hessianOperator u x).hilbertSchmidtNorm ^ 2 ∂gibbsMeasure V ≤
      ∫ x, gibbsGenerator V u x ^ 2 ∂gibbsMeasure V +
        (c + δ⁻¹ * c ^ 2 / 4) * ∫ x, ‖∇ u x‖ ^ 2 ∂gibbsMeasure V +
          δ * ∫ x, ‖∇ V x‖ ^ 2 * ‖∇ u x‖ ^ 2 ∂gibbsMeasure V := by
  have hgV := hV.continuous_gradient two_ne_zero
  have hgu := hu.continuous_gradient (by norm_num)
  have hH := (hV.contDiff_hessianOperator (m := 0) (by simp)).continuous
  have hA : Integrable (fun x ↦ ‖∇ u x‖ ^ 2) (gibbsMeasure V) :=
    hgu.integrable_norm_sq_of_hasCompactSupport huc.gradient
  have hG : Integrable (fun x ↦ ‖∇ V x‖ ^ 2 * ‖∇ u x‖ ^ 2) (gibbsMeasure V) :=
    hgV.norm.integrable_sq_mul_norm_sq_of_hasCompactSupport hgu huc.gradient
  have hR : Integrable (fun x ↦ -⟪hessianOperator V x (∇ u x), ∇ u x⟫_ℝ) (gibbsMeasure V) :=
    ((hH.clm_apply hgu).integrable_inner_of_hasCompactSupport_right hgu huc.gradient).neg
  have hpt (x : E) : -⟪hessianOperator V x (∇ u x), ∇ u x⟫_ℝ ≤
      (c + δ⁻¹ * c ^ 2 / 4) * ‖∇ u x‖ ^ 2 + δ * (‖∇ V x‖ ^ 2 * ‖∇ u x‖ ^ 2) := by
    have h₁ : -⟪hessianOperator V x (∇ u x), ∇ u x⟫_ℝ ≤
        c * (1 + ‖∇ V x‖) * ‖∇ u x‖ ^ 2 := by
      rw [inner_hessianOperator_left, norm_gradient_eq_norm_fderiv V, pow_two, ← mul_assoc]
      refine (neg_le_abs _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      gcongr
      exact hc x
    have h₂ : c * ‖∇ V x‖ ≤ δ⁻¹ * c ^ 2 / 4 + δ * ‖∇ V x‖ ^ 2 := by
      have : δ⁻¹ * c ^ 2 / 4 + δ * ‖∇ V x‖ ^ 2 - c * ‖∇ V x‖ =
          δ⁻¹ * (c / 2 - δ * ‖∇ V x‖) ^ 2 := by field_simp; ring
      linarith [mul_nonneg (inv_nonneg.2 hδ.le) (sq_nonneg (c / 2 - δ * ‖∇ V x‖))]
    linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖∇ u x‖)]
  have h := integral_mono hR ((hA.const_mul _).add (hG.const_mul _)) hpt
  rw [integral_neg, integral_add' (hA.const_mul _) (hG.const_mul _), integral_const_mul,
    integral_const_mul] at h
  linarith [integral_sq_gibbsGenerator hV hu huc]

/-- **The second derivative is controlled by the generator and the gradient.** If `V` is `C²` with
`‖D²V‖ ≤ c (1 + ‖DV‖)` and Gibbs law `μ`, then for every test function `u` of class `C³` the sum
`∫ ‖D²u‖_HS² dμ + ∫ ‖∇ V‖² ‖∇ u‖² dμ` is at most `18 (∫ (L u)² dμ + N ∫ ‖∇ u‖² dμ)`, where
`N = c + 4 c² + a (1 + a) / 4` and `a = c dim E`. -/
theorem integral_sq_hilbertSchmidtNorm_hessianOperator_add_le (hV : ContDiff ℝ 2 V)
    (hc : ∀ x, ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ c * (1 + ‖fderiv ℝ V x‖))
    (hu : ContDiff ℝ 3 u) (huc : HasCompactSupport u) :
    ∫ x, (hessianOperator u x).hilbertSchmidtNorm ^ 2 ∂gibbsMeasure V +
        ∫ x, ‖∇ V x‖ ^ 2 * ‖∇ u x‖ ^ 2 ∂gibbsMeasure V ≤
      18 * (∫ x, gibbsGenerator V u x ^ 2 ∂gibbsMeasure V +
        (c + 4 * c ^ 2 + Module.finrank ℝ E * c * (1 + Module.finrank ℝ E * c) / 4) *
          ∫ x, ‖∇ u x‖ ^ 2 ∂gibbsMeasure V) := by
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hc₀ : 0 ≤ c := nonneg_of_forall_norm_fderiv_fderiv_le hc
  -- The Hessian of the potential costs a small multiple of the weighted gradient energy.
  have hB := integral_sq_hilbertSchmidtNorm_hessianOperator_le hV hc hu huc
    (by norm_num : (0 : ℝ) < 1 / 16)
  have hW := integral_sq_norm_gradient_mul_sq_norm_gradient_le hV
    (fun x ↦ laplacian_le_of_norm_fderiv_fderiv_le (hc x)) hu₂ huc
  have hA₀ : 0 ≤ ∫ x, ‖∇ u x‖ ^ 2 ∂gibbsMeasure V := integral_nonneg fun x ↦ by positivity
  have hd : 0 ≤ Module.finrank ℝ E * c * (1 + Module.finrank ℝ E * c) := by positivity
  nlinarith [mul_nonneg hd hA₀]

/-- Each term of the energy identity `TauCeti.integral_sq_sub_sub_mul_gibbsGenerator` is at most the
whole: for `t > 0`, the integral `G = ∫ (u - m - t L u)² dμ` satisfies `∫ (L u)² dμ ≤ G / t²` and
`∫ ‖∇ u‖² dμ ≤ G / (2 t)`. -/
private theorem integral_sq_gibbsGenerator_le_and_integral_sq_norm_gradient_le
    (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) (m : ℝ) {t : ℝ}
    (ht : 0 < t) :
    ∫ x, gibbsGenerator V u x ^ 2 ∂gibbsMeasure V ≤
        (t ^ 2)⁻¹ * ∫ x, (u x - m - t * gibbsGenerator V u x) ^ 2 ∂gibbsMeasure V ∧
      ∫ x, ‖∇ u x‖ ^ 2 ∂gibbsMeasure V ≤
        (∫ x, (u x - m - t * gibbsGenerator V u x) ^ 2 ∂gibbsMeasure V) / (2 * t) := by
  have hid := integral_sq_sub_sub_mul_gibbsGenerator hV hu huc m t
  have hu₀ : 0 ≤ ∫ x, (u x - m) ^ 2 ∂gibbsMeasure V := integral_nonneg fun x ↦ by positivity
  have hA₀ : 0 ≤ ∫ x, ‖∇ u x‖ ^ 2 ∂gibbsMeasure V := integral_nonneg fun x ↦ by positivity
  have hL₀ : 0 ≤ ∫ x, gibbsGenerator V u x ^ 2 ∂gibbsMeasure V :=
    integral_nonneg fun x ↦ by positivity
  constructor
  · rw [inv_mul_eq_div, le_div_iff₀' (by positivity)]
    linarith [mul_nonneg (mul_nonneg zero_le_two ht.le) hA₀]
  · rw [le_div_iff₀' (by positivity)]
    linarith [mul_nonneg (sq_nonneg t) hL₀]

/-- **The weighted elliptic estimate for squared norms**, with an explicit constant. If `V` is `C²`
with `‖D²V‖ ≤ c (1 + ‖DV‖)` and Gibbs law `μ`, then for every test function `u` of class `C³`, every
constant `m` and every `t > 0`, the sum `∫ ‖D²u‖_HS² dμ + ∫ ‖∇ V‖² ‖∇ u‖² dμ` is at most
`18 (1 / t² + N / (2 t)) ∫ (u - m - t L u)² dμ`, where `N = c + 4 c² + a (1 + a) / 4` and
`a = c dim E`. -/
theorem gibbs_elliptic_estimate_sq (hV : ContDiff ℝ 2 V)
    (hc : ∀ x, ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ c * (1 + ‖fderiv ℝ V x‖))
    (hu : ContDiff ℝ 3 u) (huc : HasCompactSupport u) (m : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, (hessianOperator u x).hilbertSchmidtNorm ^ 2 ∂gibbsMeasure V +
        ∫ x, ‖∇ V x‖ ^ 2 * ‖∇ u x‖ ^ 2 ∂gibbsMeasure V ≤
      18 * ((t ^ 2)⁻¹ +
        (c + 4 * c ^ 2 + Module.finrank ℝ E * c * (1 + Module.finrank ℝ E * c) / 4) / (2 * t)) *
          ∫ x, (u x - m - t * gibbsGenerator V u x) ^ 2 ∂gibbsMeasure V := by
  have hc₀ : 0 ≤ c := nonneg_of_forall_norm_fderiv_fderiv_le hc
  obtain ⟨h₁, h₂⟩ := integral_sq_gibbsGenerator_le_and_integral_sq_norm_gradient_le
    (hV.of_le one_le_two) (hu.of_le (by norm_num)) huc m ht
  refine (integral_sq_hilbertSchmidtNorm_hessianOperator_add_le hV hc hu huc).trans ?_
  set N := c + 4 * c ^ 2 + Module.finrank ℝ E * c * (1 + Module.finrank ℝ E * c) / 4
  set G := ∫ x, (u x - m - t * gibbsGenerator V u x) ^ 2 ∂gibbsMeasure V
  have : 0 ≤ N := by positivity
  calc
    _ ≤ 18 * ((t ^ 2)⁻¹ * G + N * (G / (2 * t))) := by gcongr
    _ = _ := by ring

/-- **The weighted elliptic estimate for squared norms**, with the operator norm of the second
derivative. If `V` is `C²` with `‖D²V‖ ≤ c (1 + ‖∇ V‖)` and Gibbs law `μ`, then for `β > 0`, every
test function `u` of class `C³` and every constant `m`,
`∫ ‖D²u‖² dμ + ∫ ‖∇ V‖² ‖∇ u‖² dμ ≤ C ∫ (u - m - β⁻¹ (Δ u - ⟪∇ V, ∇ u⟫))² dμ`
with `C = 12 β² + (6 (c + 8 c²) + 2 (d c + (d c)²)) β`, where `d` is the dimension of the space.
Compared with `TauCeti.gibbs_elliptic_estimate_sq` for `t = β⁻¹`, the coefficient of `β²` is `12`
instead of `18`. -/
theorem gibbs_elliptic_estimate_sq_iteratedFDeriv (hV : ContDiff ℝ 2 V)
    (hc : ∀ x, ‖iteratedFDeriv ℝ 2 V x‖ ≤ c * (1 + ‖∇ V x‖)) (hu : ContDiff ℝ 3 u)
    (huc : HasCompactSupport u) (m : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∫ x, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 ∂gibbsMeasure V +
        ∫ x, ‖∇ V x‖ ^ 2 * ‖∇ u x‖ ^ 2 ∂gibbsMeasure V ≤
      (12 * β ^ 2 + (6 * (c + 8 * c ^ 2) +
          2 * (Module.finrank ℝ E * c + (Module.finrank ℝ E * c) ^ 2)) * β) *
        ∫ x, (u x - m - β⁻¹ * gibbsGenerator V u x) ^ 2 ∂gibbsMeasure V := by
  simp only [← norm_fderiv_fderiv, norm_gradient_eq_norm_fderiv V] at hc
  have hc₀ : 0 ≤ c := nonneg_of_forall_norm_fderiv_fderiv_le hc
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  obtain ⟨hL, hA⟩ := integral_sq_gibbsGenerator_le_and_integral_sq_norm_gradient_le
    (hV.of_le one_le_two) hu₂ huc m (inv_pos.2 hβ)
  have hH := integral_sq_hilbertSchmidtNorm_hessianOperator_le hV hc hu huc
    (by norm_num : (0 : ℝ) < 1 / 32)
  have hW := integral_sq_norm_gradient_mul_sq_norm_gradient_le hV
    (fun x ↦ laplacian_le_of_norm_fderiv_fderiv_le (hc x)) hu₂ huc
  have hD := integral_sq_norm_iteratedFDeriv_two_le (V := V) hu₂ huc
  have hG : 0 ≤ ∫ x, (u x - m - β⁻¹ * gibbsGenerator V u x) ^ 2 ∂gibbsMeasure V :=
    integral_nonneg fun x ↦ sq_nonneg _
  set G := ∫ x, (u x - m - β⁻¹ * gibbsGenerator V u x) ^ 2 ∂gibbsMeasure V
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  rw [show (β⁻¹ ^ 2)⁻¹ = β ^ 2 by simp] at hL
  rw [show G / (2 * β⁻¹) = β / 2 * G by field_simp] at hA
  -- Absorb the weighted term into the Hessian energy, then bound everything by `G`.
  have h₁ := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ c + 8 * c ^ 2)
  have h₂ := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ d * c + (d * c) ^ 2)
  have h₃ : 0 ≤ (d * c + (d * c) ^ 2) * β * G := by positivity
  linarith

/-- **The weighted elliptic estimate.** For `t > 0` there is a constant `C`, depending only on `c`,
`t` and the space, such that for every potential `V` of class `C²` with `‖D²V‖ ≤ c (1 + ‖DV‖)`,
every test function `u` of class `C³` and every constant `m`, in `L²` of the Gibbs law of `V`,
`‖D²u‖ + ‖ ‖DV‖ ‖Du‖ ‖ ≤ C ‖u - m - t (Δ u - ⟪∇ V, ∇ u⟫)‖`. -/
theorem gibbs_elliptic_estimate (c : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ V : E → ℝ, ContDiff ℝ 2 V →
      (∀ x, ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ c * (1 + ‖fderiv ℝ V x‖)) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u → HasCompactSupport u → ∀ m : ℝ,
        √(∫ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ^ 2 ∂gibbsMeasure V) +
            √(∫ x, ‖fderiv ℝ V x‖ ^ 2 * ‖fderiv ℝ u x‖ ^ 2 ∂gibbsMeasure V) ≤
          C * √(∫ x, (u x - m - t * gibbsGenerator V u x) ^ 2 ∂gibbsMeasure V) := by
  set K := 18 * ((t ^ 2)⁻¹ +
    (c + 4 * c ^ 2 + Module.finrank ℝ E * c * (1 + Module.finrank ℝ E * c) / 4) / (2 * t))
  refine ⟨√(2 * K), fun V hV hc u hu huc m ↦ ?_⟩
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hop := integral_sq_norm_iteratedFDeriv_two_le (V := V) hu₂ huc
  simp only [← norm_fderiv_fderiv] at hop
  have hsq := gibbs_elliptic_estimate_sq hV hc hu huc m ht
  simp only [norm_gradient_eq_norm_fderiv] at hsq
  have hA := integral_nonneg (μ := gibbsMeasure V) fun x ↦ sq_nonneg ‖fderiv ℝ (fderiv ℝ u) x‖
  have hB : 0 ≤ ∫ x, ‖fderiv ℝ V x‖ ^ 2 * ‖fderiv ℝ u x‖ ^ 2 ∂gibbsMeasure V :=
    integral_nonneg fun x ↦ by positivity
  rw [← Real.sqrt_mul' _ (integral_nonneg fun x ↦ sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le (add_sq_le.trans ?_)
  rw [Real.sq_sqrt hA, Real.sq_sqrt hB, mul_assoc]
  linarith

end TauCeti
