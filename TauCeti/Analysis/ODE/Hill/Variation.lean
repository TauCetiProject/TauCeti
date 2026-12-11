/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Hill.Floquet
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Sqrt

/-!
# The variation formula for the discriminant of Hill's equation

Let `Q : ℝ → ℝ` be continuous and let `w_I = hillWI Q λ`, `w_II = hillWII Q λ` be the basic
solutions of Hill's equation `w'' + (λ + Q(x)) w = 0`. This file proves the formula for the
derivative of the discriminant `Δ(λ) = w_I(π, λ) + w_II'(π, λ)` (`TauCeti.hillDiscriminant`):

  `Δ′(λ) = −∫₀^π (w_II(π) w_I(x)² + (w_II′(π) − w_I(π)) w_I(x) w_II(x) − w_I′(π) w_II(x)²) dx`.

No periodicity of `Q` is needed.

For solutions `u` at `λ` and `w` at `μ`, the Wronskian `u w′ − u′ w` has derivative
`(λ − μ) u w` (`TauCeti.IsHillSolution.wronskian_sub_wronskian_eq_integral`). Taking for `u` one
of `w_I(·, λ)`, `w_II(·, λ)` and for `w` one of `w_I(·, μ)`, `w_II(·, μ)`, whose Cauchy data at `0`
do not depend on `μ`, the difference quotient in `μ` of the Wronskian at `π` is
`−∫₀^π u w(·, μ)`, which tends to `−∫₀^π u w(·, λ)` as `μ → λ` by dominated convergence, with the
uniform growth bound `TauCeti.norm_le_of_isHillSolution` applied to the shifted potential
`Q − c`. The four resulting linear equations in the `λ`-derivatives of `w_I(π)`, `w_I′(π)`,
`w_II(π)`, `w_II′(π)`, together with the unit Wronskian, give the formula
(Levitan–Sargsjan (4.13)–(4.16)).

## Main results

* `TauCeti.IsHillSolution.wronskian_sub_wronskian_eq_integral`: for Hill solutions `u` at `λ` and
  `w` at `μ`, `[u w′ − u′ w]ₐᵇ = (λ − μ) ∫ₐᵇ u w`.
* `TauCeti.deriv_hillDiscriminant`: the variation formula for `Δ′(λ)`.

## References

* B. M. Levitan, I. S. Sargsjan, *Sturm–Liouville and Dirac Operators*, Kluwer, 1991, §1.4,
  formulas (4.13)–(4.16), pp. 18–20.
* NIST Digital Library of Mathematical Functions, §28.29, <https://dlmf.nist.gov/28.29>.
-/

public section

open Filter Set MeasureTheory
open scoped Real Topology

namespace TauCeti

variable {Q : ℝ → ℝ}

/-- **The Wronskian of solutions at two values of `λ`.** For a solution `u` of Hill's equation at
`λ` and a solution `w` at `μ`, `(u w′ − u′ w)′ = (λ − μ) u w`, so
`[u w′ − u′ w]ₐᵇ = (λ − μ) ∫ₐᵇ u w`. No regularity of `Q` is needed. -/
theorem IsHillSolution.wronskian_sub_wronskian_eq_integral {lam μ : ℂ} {u w : ℝ → ℂ}
    (hu : IsHillSolution Q lam u) (hw : IsHillSolution Q μ w) (a b : ℝ) :
    u b * deriv w b - deriv u b * w b - (u a * deriv w a - deriv u a * w a) =
      (lam - μ) * ∫ x in a..b, u x * w x := by
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ u x * deriv w x - deriv u x * w x) (fun x _ ↦ ?_)
    (Continuous.intervalIntegrable (u := fun x ↦ (lam - μ) * (u x * w x))
      (continuous_const.mul (hu.continuous.mul hw.continuous)) _ _)).symm
  convert ((hu.hasDerivAt x).mul (hw.hasDerivAt_deriv x)).sub
    ((hu.hasDerivAt_deriv x).mul (hw.hasDerivAt x)) using 1
  ring

/-- A solution at `μ` for the potential `Q` is a solution at `μ + c` for `Q − c`. -/
private theorem IsHillSolution.sub_potential {μ : ℂ} {w : ℝ → ℂ} (hw : IsHillSolution Q μ w)
    (c : ℝ) : IsHillSolution (fun x ↦ Q x - c) (μ + c) w :=
  isHillSolution_iff.2 ⟨hw.contDiff, fun x ↦ by push_cast; linear_combination hw.eq x⟩

/-- A family of solutions `w μ` at `μ` with Cauchy data at `0` independent of `μ` is bounded on
`[-π, π]`, uniformly for `μ` in the unit ball about `λ`. -/
private theorem exists_norm_le_of_isHillSolution (hQ : Continuous Q) (lam : ℂ)
    {w : ℂ → ℝ → ℂ} (hw : ∀ μ, IsHillSolution Q μ (w μ)) {c₀ c₁ : ℂ} (h0 : ∀ μ, w μ 0 = c₀)
    (h1 : ∀ μ, deriv (w μ) 0 = c₁) :
    ∃ B : ℝ, ∀ μ ∈ Metric.ball lam 1, ∀ x : ℝ, |x| ≤ π → ‖w μ x‖ ≤ B := by
  set c : ℝ := ‖lam‖ + 2
  obtain ⟨C, hC0, hC⟩ := 
    norm_le_of_isHillSolution (Q := fun x ↦ Q x - c) (hQ.sub continuous_const) π
  refine ⟨C * (‖c₀‖ + ‖c₁‖) * Real.exp (π * (‖lam‖ + 1 + c)), fun μ hμ x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hμ
  have hμn : ‖μ‖ ≤ ‖lam‖ + 1 := by linarith [norm_le_norm_add_norm_sub' μ lam]
  have hcn : ‖((c : ℝ) : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz : 1 ≤ ‖μ + c‖ := by
    have := norm_sub_le (μ + c) μ
    rw [add_sub_cancel_left, hcn] at this
    linarith
  have hzn : ‖μ + c‖ ≤ ‖lam‖ + 1 + c := by linarith [norm_add_le μ (c : ℂ)]
  set s := Complex.sqrt (μ + c)
  have hs2 : ‖s‖ ^ 2 = ‖μ + c‖ := by rw [← norm_pow, Complex.sq_sqrt]
  have hs1 : 1 ≤ ‖s‖ := by nlinarith [norm_nonneg s]
  have h := hC hz ((hw μ).sub_potential c) x hx
  rw [h0, h1] at h
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC0) ?_ (Real.exp_pos _).le
    (by positivity))
  · gcongr
    exact div_le_self (norm_nonneg _) hs1
  · gcongr
    calc |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      _ ≤ ‖s‖ ^ 2 := by nlinarith
      _ ≤ ‖lam‖ + 1 + c := hs2 ▸ hzn

/-- For a family of solutions `w μ` at `μ` with Cauchy data at `0` independent of `μ` and
pointwise continuous in `μ`, and continuous `u`, `μ ↦ ∫₀^π u w(·, μ)` is continuous. -/
private theorem continuousAt_integral_mul_of_isHillSolution (hQ : Continuous Q) (lam : ℂ)
    {u : ℝ → ℂ} (hu : Continuous u) {w : ℂ → ℝ → ℂ} (hw : ∀ μ, IsHillSolution Q μ (w μ))
    {c₀ c₁ : ℂ} (h0 : ∀ μ, w μ 0 = c₀) (h1 : ∀ μ, deriv (w μ) 0 = c₁)
    (hc : ∀ x, Continuous fun μ ↦ w μ x) :
    ContinuousAt (fun μ ↦ ∫ x in (0 : ℝ)..π, u x * w μ x) lam := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_isHillSolution hQ lam hw h0 h1
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun x ↦ ‖u x‖ * B)
    (Eventually.of_forall fun μ ↦ (hu.mul (hw μ).continuous).aestronglyMeasurable) ?_
    (Continuous.intervalIntegrable (u := fun x ↦ ‖u x‖ * B) (hu.norm.mul continuous_const) _ _)
    (ae_of_all _ fun x _ ↦ (continuous_const.mul (hc x)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds lam one_pos] with μ hμ
  refine ae_of_all _ fun x hx ↦ ?_
  rw [uIoc_of_le Real.pi_pos.le] at hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB μ hμ x (abs_le.2 ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩))
    (norm_nonneg _)

/-- For a solution `u` at `λ` and a family of solutions `w μ` at `μ` with Cauchy data at `0`
independent of `μ` and pointwise continuous in `μ`, the Wronskian `u w′(·, μ) − u′ w(·, μ)` at `π`
has `μ`-derivative `−∫₀^π u w(·, λ)` at `μ = λ`. -/
private theorem hasDerivAt_wronskian_of_isHillSolution (hQ : Continuous Q) {lam : ℂ}
    {u : ℝ → ℂ} (hu : IsHillSolution Q lam u) {w : ℂ → ℝ → ℂ}
    (hw : ∀ μ, IsHillSolution Q μ (w μ)) {c₀ c₁ : ℂ} (h0 : ∀ μ, w μ 0 = c₀)
    (h1 : ∀ μ, deriv (w μ) 0 = c₁) (hc : ∀ x, Continuous fun μ ↦ w μ x) :
    HasDerivAt (fun μ ↦ u π * deriv (w μ) π - deriv u π * w μ π)
      (-∫ x in (0 : ℝ)..π, u x * w lam x) lam := by
  have hG := continuousAt_integral_mul_of_isHillSolution hQ lam hu.continuous hw h0 h1 hc
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hG.neg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have em := hu.wronskian_sub_wronskian_eq_integral (hw μ) 0 π
  have el := hu.wronskian_sub_wronskian_eq_integral (hw lam) 0 π
  rw [h0, h1] at em el
  rw [slope_def_field, eq_div_iff (sub_ne_zero.2 hμ), Pi.neg_apply]
  linear_combination el - em

/-- **The variation formula for the discriminant** (Levitan–Sargsjan (4.13)–(4.16)): for
continuous `Q`,
`Δ′(λ) = −∫₀^π (w_II(π) w_I(x)² + (w_II′(π) − w_I(π)) w_I(x) w_II(x) − w_I′(π) w_II(x)²) dx`.
No periodicity of `Q` is needed. -/
theorem deriv_hillDiscriminant (hQ : Continuous Q) (lam : ℂ) :
    deriv (hillDiscriminant Q) lam =
      -∫ x in (0 : ℝ)..π, (hillWII Q lam π * hillWI Q lam x ^ 2 +
        (deriv (hillWII Q lam) π - hillWI Q lam π) * hillWI Q lam x * hillWII Q lam x -
        deriv (hillWI Q lam) π * hillWII Q lam x ^ 2) := by
  have hφ := isHillSolution_hillWI Q
  have hψ := isHillSolution_hillWII Q
  have cφ x := (differentiable_hillWI hQ x).continuous
  have cψ x := (differentiable_hillWII hQ x).continuous
  have dφ := (differentiable_hillWI hQ π lam).hasDerivAt
  have dφ' := (differentiable_deriv_hillWI hQ π lam).hasDerivAt
  have dψ := (differentiable_hillWII hQ π lam).hasDerivAt
  have dψ' := (differentiable_deriv_hillWII hQ π lam).hasDerivAt
  have e11 := (hasDerivAt_wronskian_of_isHillSolution hQ (hφ lam) hφ (hillWI_zero hQ)
    (deriv_hillWI_zero Q) cφ).unique ((dφ'.const_mul _).sub (dφ.const_mul _))
  have e12 := (hasDerivAt_wronskian_of_isHillSolution hQ (hφ lam) hψ (hillWII_zero Q)
    (deriv_hillWII_zero hQ) cψ).unique ((dψ'.const_mul _).sub (dψ.const_mul _))
  have e21 := (hasDerivAt_wronskian_of_isHillSolution hQ (hψ lam) hφ (hillWI_zero hQ)
    (deriv_hillWI_zero Q) cφ).unique ((dφ'.const_mul _).sub (dφ.const_mul _))
  have e22 := (hasDerivAt_wronskian_of_isHillSolution hQ (hψ lam) hψ (hillWII_zero Q)
    (deriv_hillWII_zero hQ) cψ).unique ((dψ'.const_mul _).sub (dψ.const_mul _))
  have hW := hillWI_mul_deriv_hillWII_sub hQ lam π
  have hint : ∀ {f g : ℝ → ℂ}, Continuous f → Continuous g →
      IntervalIntegrable (fun x ↦ f x * g x) volume 0 π :=
    fun hf hg ↦ (hf.mul hg).intervalIntegrable _ _
  have hI1 := hint (hφ lam).continuous (hφ lam).continuous
  have hI2 := hint (hφ lam).continuous (hψ lam).continuous
  have hI3 := hint (hψ lam).continuous (hψ lam).continuous
  rw [show hillDiscriminant Q = fun μ ↦ hillWI Q μ π + deriv (hillWII Q μ) π from
      funext (hillDiscriminant_def Q),
    (show HasDerivAt (fun μ ↦ hillWI Q μ π + deriv (hillWII Q μ) π) _ lam from
      dφ.add dψ').deriv,
    intervalIntegral.integral_congr (g := fun x ↦
      hillWII Q lam π * (hillWI Q lam x * hillWI Q lam x) +
        (deriv (hillWII Q lam) π - hillWI Q lam π) * (hillWI Q lam x * hillWII Q lam x) -
        deriv (hillWI Q lam) π * (hillWII Q lam x * hillWII Q lam x)) fun x _ ↦ by ring,
    intervalIntegral.integral_sub ((hI1.const_mul _).add (hI2.const_mul _)) (hI3.const_mul _),
    intervalIntegral.integral_add (hI1.const_mul _) (hI2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have e21' : ∫ x in (0 : ℝ)..π, hillWII Q lam x * hillWI Q lam x =
      ∫ x in (0 : ℝ)..π, hillWI Q lam x * hillWII Q lam x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [e21'] at e21
  linear_combination -(deriv (fun μ ↦ hillWI Q μ π) lam +
      deriv (fun μ ↦ deriv (hillWII Q μ) π) lam) * hW -
    hillWII Q lam π * e11 + hillWI Q lam π * e21 - deriv (hillWII Q lam) π * e12 +
    deriv (hillWI Q lam) π * e22

end TauCeti
