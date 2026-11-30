/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Gaussian-weighted sub-mean inequalities for holomorphic functions

On a finite-dimensional complex inner product space `E`, viewed as a real inner product space
through `Re ⟪·, ·⟫`, the squared norm of a holomorphic map has nonnegative Laplacian
(`TauCeti.laplacian_norm_sq_nonneg`), so it satisfies the ball sub-mean inequality for any additive
Haar measure (`TauCeti.mul_norm_sq_le_setIntegral_ball`). Applied to the Gaussian tilt
`f u * exp (-⟪z, u⟫ + ‖z‖² / 2)`, whose squared norm is `‖f u‖² e^{-‖u‖²} e^{‖u - z‖²}`, this bounds
the Gaussian squared modulus `‖f z‖² e^{-‖z‖²}` at the centre of a ball by its integral over the
ball, up to the factor `e^A` for any bound `A` on `‖u - z‖²` there
(`TauCeti.norm_sq_mul_exp_neg_mul_measureReal_ball_le`).
-/

public section

open MeasureTheory Metric Set
open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The squared norm of the Gaussian tilt `f u * exp (-⟪z, u⟫ + ‖z‖² / 2)` is the Gaussian squared
modulus of `f` at `u` times `e^{‖u - z‖²}`. -/
theorem norm_sq_mul_cexp_neg_inner_add (f : E → ℂ) (z u : E) :
    ‖f u * Complex.exp (-innerSL ℂ z u + (‖z‖ ^ 2 / 2 : ℝ))‖ ^ 2 =
      ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2) * Real.exp (‖u - z‖ ^ 2) := by
  rw [norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add,
    norm_sub_sq (𝕜 := ℂ)]
  congr 2
  simp only [Nat.cast_ofNat, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    innerSL_apply_apply, RCLike.re_to_complex]
  have hinner : (⟪z, u⟫_ℂ).re = (⟪u, z⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) z u
  rw [hinner]
  ring

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Ball sub-mean inequality for the squared norm of a holomorphic map.** For an additive Haar
measure `μ`, `μ (B(x, r)) ‖g x‖² ≤ ∫_{B(x, r)} ‖g‖² dμ`. -/
theorem mul_norm_sq_le_setIntegral_ball {g : E → ℂ} (hg : Differentiable ℂ g) (x : E) (r : ℝ) :
    μ.real (ball x r) * ‖g x‖ ^ 2 ≤ ∫ u in ball x r, ‖g u‖ ^ 2 ∂μ := by
  have hg₂ : ContDiff ℂ 2 g := hg.contDiff_of_finiteDimensional
  have hs : ContDiff ℝ 2 (fun u ↦ ‖g u‖ ^ 2) := (hg₂.restrict_scalars ℝ).norm_sq ℝ
  exact mul_le_setIntegral_ball_of_laplacian_nonneg hs.contDiffOn hs.continuous.continuousOn
    fun _ _ ↦ laplacian_norm_sq_nonneg hg₂.contDiffAt

/-- **Gaussian-weighted sub-mean inequality.** For an entire `f`, an additive Haar measure `μ` and
a bound `‖u - z‖² ≤ A` on the ball `B(z, r)`, the Gaussian squared modulus at the centre satisfies
`‖f z‖² e^{-‖z‖²} μ (B(z, r)) ≤ e^A ∫_{B(z, r)} ‖f u‖² e^{-‖u‖²} dμ`. -/
theorem norm_sq_mul_exp_neg_mul_measureReal_ball_le {f : E → ℂ} (hf : Differentiable ℂ f)
    (z : E) {r A : ℝ} (hA : ∀ u ∈ ball z r, ‖u - z‖ ^ 2 ≤ A) :
    ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) * μ.real (ball z r) ≤
      Real.exp A * ∫ u in ball z r, ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2) ∂μ := by
  let G (u : E) := f u * Complex.exp (-innerSL ℂ z u + (‖z‖ ^ 2 / 2 : ℝ))
  have hG : Differentiable ℂ G :=
    hf.mul (Complex.differentiable_exp.comp ((innerSL ℂ z).differentiable.neg.add_const _))
  have hmean := mul_norm_sq_le_setIntegral_ball (μ := μ) hG z r
  have hz : ‖G z‖ ^ 2 = ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
    simp only [G]
    rw [norm_sq_mul_cexp_neg_inner_add, sub_self, norm_zero]
    simp
  rw [hz] at hmean
  have hfc := hf.continuous
  have hint {φ : E → ℝ} (hφ : Continuous φ) : IntegrableOn φ (ball z r) μ :=
    (hφ.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hw : IntegrableOn (fun u ↦ ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) (ball z r) μ :=
    hint (by fun_prop)
  rw [mul_comm _ (μ.real _), ← integral_const_mul]
  refine hmean.trans (setIntegral_mono_on (hint (by fun_prop)) (hw.const_mul (Real.exp A))
    measurableSet_ball fun u hu ↦ ?_)
  simp only [G]
  rw [norm_sq_mul_cexp_neg_inner_add, mul_comm (Real.exp A)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hA u hu)) (by positivity)

end TauCeti
