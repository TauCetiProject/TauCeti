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
import TauCeti.Analysis.Complex.Sqrt

/-!
# The variation formula for the discriminant of Hill's equation

Let `Q : ℝ → ℝ` be continuous and let `w_I = hillWI Q λ`, `w_II = hillWII Q λ` be the basic
solutions of Hill's equation `w'' + (λ + Q(x)) w = 0`. This file computes the derivatives in `λ`
of `w_I(x, λ)`, `w_II(x, λ)` and their `x`-derivatives:

  `∂_λ w(x) = w_I(x) ∫₀^x w_II w − w_II(x) ∫₀^x w_I w`,
  `∂_λ w′(x) = w_I′(x) ∫₀^x w_II w − w_II′(x) ∫₀^x w_I w`

for `w = w_I, w_II`, and from them the formula for the derivative of the discriminant
`Δ(λ) = w_I(π, λ) + w_II'(π, λ)` (`TauCeti.hillDiscriminant`):

  `Δ′(λ) = −∫₀^π (w_II(π) w_I(x)² + (w_II′(π) − w_I(π)) w_I(x) w_II(x) − w_I′(π) w_II(x)²) dx`.

No periodicity of `Q` is needed.

For solutions `u` at `λ` and `w` at `μ`, the Wronskian `u w′ − u′ w` has derivative
`(λ − μ) u w` (`TauCeti.IsHillSolution.wronskian_sub_wronskian_eq_integral`). Taking for `u` one
of `w_I(·, λ)`, `w_II(·, λ)` and for `w` one of `w_I(·, μ)`, `w_II(·, μ)`, whose Cauchy data at `0`
do not depend on `μ`, the difference quotient in `μ` of the Wronskian at `x` is
`−∫₀^x u w(·, μ)`, which tends to `−∫₀^x u w(·, λ)` as `μ → λ` by dominated convergence, with the
uniform growth bound `TauCeti.norm_le_of_isHillSolution` applied to the shifted potential
`Q − c`. Solving the resulting linear equations in the `λ`-derivatives of `w(x)`, `w′(x)` with
the unit Wronskian gives the formulas (Levitan–Sargsjan (4.13)–(4.16) at `x = π`).

## Main results

* `TauCeti.hasDerivAt_hillWI`, `TauCeti.hasDerivAt_deriv_hillWI`, `TauCeti.hasDerivAt_hillWII`,
  `TauCeti.hasDerivAt_deriv_hillWII`: the `λ`-derivatives of the Cauchy data of `w_I`, `w_II`.
* `TauCeti.hasDerivAt_hillDiscriminant`: `Δ′(λ)` in terms of the monodromy entries and the
  integrals `∫₀^π w_I²`, `∫₀^π w_I w_II`, `∫₀^π w_II²`.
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

/-- A family of solutions `w μ` at `μ` with Cauchy data at `0` independent of `μ` is bounded on
`[-X, X]`, uniformly for `μ` in the unit ball about `λ`. -/
private theorem exists_norm_le_of_isHillSolution (hQ : Continuous Q) (lam : ℂ) (X : ℝ)
    {w : ℂ → ℝ → ℂ} (hw : ∀ μ, IsHillSolution Q μ (w μ)) {c₀ c₁ : ℂ} (h0 : ∀ μ, w μ 0 = c₀)
    (h1 : ∀ μ, deriv (w μ) 0 = c₁) :
    ∃ B : ℝ, ∀ μ ∈ Metric.ball lam 1, ∀ x : ℝ, |x| ≤ X → ‖w μ x‖ ≤ B := by
  set c : ℝ := ‖lam‖ + 2
  obtain ⟨C, hC0, hC⟩ :=
    norm_le_of_isHillSolution (Q := fun x ↦ Q x - c) (hQ.sub continuous_const) X
  refine ⟨C * (‖c₀‖ + ‖c₁‖) * Real.exp (max X 0 * (‖lam‖ + 1 + c)), fun μ hμ x hx ↦ ?_⟩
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
    · exact hx.trans (le_max_left _ _)
    · calc |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
        _ ≤ ‖s‖ ^ 2 := by nlinarith
        _ ≤ ‖lam‖ + 1 + c := hs2 ▸ hzn

/-- For a family of solutions `w μ` at `μ` with Cauchy data at `0` independent of `μ` and
pointwise continuous in `μ`, and continuous `u`, `μ ↦ ∫₀^X u w(·, μ)` is continuous. -/
private theorem continuousAt_integral_mul_of_isHillSolution (hQ : Continuous Q) (lam : ℂ)
    (X : ℝ) {u : ℝ → ℂ} (hu : Continuous u) {w : ℂ → ℝ → ℂ}
    (hw : ∀ μ, IsHillSolution Q μ (w μ)) {c₀ c₁ : ℂ} (h0 : ∀ μ, w μ 0 = c₀)
    (h1 : ∀ μ, deriv (w μ) 0 = c₁) (hc : ∀ x, Continuous fun μ ↦ w μ x) :
    ContinuousAt (fun μ ↦ ∫ x in (0 : ℝ)..X, u x * w μ x) lam := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_isHillSolution hQ lam |X| hw h0 h1
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun x ↦ ‖u x‖ * B)
    (Eventually.of_forall fun μ ↦ (hu.mul (hw μ).continuous).aestronglyMeasurable) ?_
    (Continuous.intervalIntegrable (u := fun x ↦ ‖u x‖ * B) (hu.norm.mul continuous_const) _ _)
    (ae_of_all _ fun x _ ↦ (continuous_const.mul (hc x)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds lam one_pos] with μ hμ
  refine ae_of_all _ fun x hx ↦ ?_
  have hxX : |x| ≤ |X| := by
    rcases Set.mem_uIoc.1 hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self X, neg_abs_le X]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB μ hμ x hxX) (norm_nonneg _)

/-- For a solution `u` at `λ` and a family of solutions `w μ` at `μ` with Cauchy data at `0`
independent of `μ` and pointwise continuous in `μ`, the Wronskian `u w′(·, μ) − u′ w(·, μ)` at `X`
has `μ`-derivative `−∫₀^X u w(·, λ)` at `μ = λ`. -/
private theorem hasDerivAt_wronskian_of_isHillSolution (hQ : Continuous Q) {lam : ℂ}
    {u : ℝ → ℂ} (hu : IsHillSolution Q lam u) {w : ℂ → ℝ → ℂ}
    (hw : ∀ μ, IsHillSolution Q μ (w μ)) {c₀ c₁ : ℂ} (h0 : ∀ μ, w μ 0 = c₀)
    (h1 : ∀ μ, deriv (w μ) 0 = c₁) (hc : ∀ x, Continuous fun μ ↦ w μ x) (X : ℝ) :
    HasDerivAt (fun μ ↦ u X * deriv (w μ) X - deriv u X * w μ X)
      (-∫ x in (0 : ℝ)..X, u x * w lam x) lam := by
  have hG := continuousAt_integral_mul_of_isHillSolution hQ lam X hu.continuous hw h0 h1 hc
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hG.neg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have em := hu.wronskian_sub_wronskian_eq_integral (hw μ) 0 X
  have el := hu.wronskian_sub_wronskian_eq_integral (hw lam) 0 X
  rw [h0, h1] at em el
  rw [slope_def_field, eq_div_iff (sub_ne_zero.2 hμ), Pi.neg_apply]
  linear_combination el - em

/-- For a family of solutions `w μ` at `μ`, entire in `μ`, with Cauchy data at `0` independent
of `μ`, the `λ`-derivatives of `w(x, λ)` and `w′(x, λ)` are
`w_I(x) ∫₀^x w_II w − w_II(x) ∫₀^x w_I w` and `w_I′(x) ∫₀^x w_II w − w_II′(x) ∫₀^x w_I w`. -/
private theorem hasDerivAt_of_isHillSolution (hQ : Continuous Q) {w : ℂ → ℝ → ℂ}
    (hw : ∀ μ, IsHillSolution Q μ (w μ)) {c₀ c₁ : ℂ} (h0 : ∀ μ, w μ 0 = c₀)
    (h1 : ∀ μ, deriv (w μ) 0 = c₁) (hd : ∀ x, Differentiable ℂ fun μ ↦ w μ x)
    (hd' : ∀ x, Differentiable ℂ fun μ ↦ deriv (w μ) x) (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun μ ↦ w μ x)
        (hillWI Q lam x * (∫ t in (0 : ℝ)..x, hillWII Q lam t * w lam t) -
          hillWII Q lam x * ∫ t in (0 : ℝ)..x, hillWI Q lam t * w lam t) lam ∧
      HasDerivAt (fun μ ↦ deriv (w μ) x)
        (deriv (hillWI Q lam) x * (∫ t in (0 : ℝ)..x, hillWII Q lam t * w lam t) -
          deriv (hillWII Q lam) x * ∫ t in (0 : ℝ)..x, hillWI Q lam t * w lam t) lam := by
  have hc x := (hd x).continuous
  have dw := (hd x lam).hasDerivAt
  have dw' := (hd' x lam).hasDerivAt
  have e1 := (hasDerivAt_wronskian_of_isHillSolution hQ (isHillSolution_hillWI Q lam) hw h0 h1
    hc x).unique ((dw'.const_mul _).sub (dw.const_mul _))
  have e2 := (hasDerivAt_wronskian_of_isHillSolution hQ (isHillSolution_hillWII Q lam) hw h0 h1
    hc x).unique ((dw'.const_mul _).sub (dw.const_mul _))
  have hW := hillWI_mul_deriv_hillWII_sub hQ lam x
  refine ⟨dw.congr_deriv ?_, dw'.congr_deriv ?_⟩
  · linear_combination hillWI Q lam x * e2 - hillWII Q lam x * e1 -
      deriv (fun μ ↦ w μ x) lam * hW
  · linear_combination deriv (hillWI Q lam) x * e2 - deriv (hillWII Q lam) x * e1 -
      deriv (fun μ ↦ deriv (w μ) x) lam * hW

/-- **The `λ`-derivative of `w_I`.** For continuous `Q`,
`∂_λ w_I(x, λ) = w_I(x) ∫₀^x w_I w_II − w_II(x) ∫₀^x w_I²`. -/
theorem hasDerivAt_hillWI (hQ : Continuous Q) (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun μ ↦ hillWI Q μ x)
      (hillWI Q lam x * (∫ t in (0 : ℝ)..x, hillWI Q lam t * hillWII Q lam t) -
        hillWII Q lam x * ∫ t in (0 : ℝ)..x, hillWI Q lam t ^ 2) lam := by
  simpa only [mul_comm (hillWII Q lam _) (hillWI Q lam _), ← sq] using
    (hasDerivAt_of_isHillSolution hQ (isHillSolution_hillWI Q) (hillWI_zero hQ)
      (deriv_hillWI_zero Q) (differentiable_hillWI hQ) (differentiable_deriv_hillWI hQ) lam x).1

/-- **The `λ`-derivative of `w_I′`.** For continuous `Q`,
`∂_λ w_I′(x, λ) = w_I′(x) ∫₀^x w_I w_II − w_II′(x) ∫₀^x w_I²`. -/
theorem hasDerivAt_deriv_hillWI (hQ : Continuous Q) (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun μ ↦ deriv (hillWI Q μ) x)
      (deriv (hillWI Q lam) x * (∫ t in (0 : ℝ)..x, hillWI Q lam t * hillWII Q lam t) -
        deriv (hillWII Q lam) x * ∫ t in (0 : ℝ)..x, hillWI Q lam t ^ 2) lam := by
  simpa only [mul_comm (hillWII Q lam _) (hillWI Q lam _), ← sq] using
    (hasDerivAt_of_isHillSolution hQ (isHillSolution_hillWI Q) (hillWI_zero hQ)
      (deriv_hillWI_zero Q) (differentiable_hillWI hQ) (differentiable_deriv_hillWI hQ) lam x).2

/-- **The `λ`-derivative of `w_II`.** For continuous `Q`,
`∂_λ w_II(x, λ) = w_I(x) ∫₀^x w_II² − w_II(x) ∫₀^x w_I w_II`. -/
theorem hasDerivAt_hillWII (hQ : Continuous Q) (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun μ ↦ hillWII Q μ x)
      (hillWI Q lam x * (∫ t in (0 : ℝ)..x, hillWII Q lam t ^ 2) -
        hillWII Q lam x * ∫ t in (0 : ℝ)..x, hillWI Q lam t * hillWII Q lam t) lam := by
  simpa only [← sq] using
    (hasDerivAt_of_isHillSolution hQ (isHillSolution_hillWII Q) (hillWII_zero Q)
      (deriv_hillWII_zero hQ) (differentiable_hillWII hQ) (differentiable_deriv_hillWII hQ) lam x).1

/-- **The `λ`-derivative of `w_II′`.** For continuous `Q`,
`∂_λ w_II′(x, λ) = w_I′(x) ∫₀^x w_II² − w_II′(x) ∫₀^x w_I w_II`. -/
theorem hasDerivAt_deriv_hillWII (hQ : Continuous Q) (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun μ ↦ deriv (hillWII Q μ) x)
      (deriv (hillWI Q lam) x * (∫ t in (0 : ℝ)..x, hillWII Q lam t ^ 2) -
        deriv (hillWII Q lam) x * ∫ t in (0 : ℝ)..x, hillWI Q lam t * hillWII Q lam t) lam := by
  simpa only [← sq] using
    (hasDerivAt_of_isHillSolution hQ (isHillSolution_hillWII Q) (hillWII_zero Q)
      (deriv_hillWII_zero hQ) (differentiable_hillWII hQ) (differentiable_deriv_hillWII hQ) lam x).2

/-- **The `λ`-derivative of the discriminant.** For continuous `Q`, in terms of the entries
`a = w_I(π)`, `b = w_II(π)`, `c = w_I′(π)`, `d = w_II′(π)` of the monodromy matrix,
`Δ′(λ) = (a − d) ∫₀^π w_I w_II − b ∫₀^π w_I² + c ∫₀^π w_II²`. No periodicity of `Q` is needed. -/
theorem hasDerivAt_hillDiscriminant (hQ : Continuous Q) (lam : ℂ) :
    HasDerivAt (hillDiscriminant Q)
      ((hillWI Q lam π - deriv (hillWII Q lam) π) *
          (∫ x in (0 : ℝ)..π, hillWI Q lam x * hillWII Q lam x) -
        hillWII Q lam π * (∫ x in (0 : ℝ)..π, hillWI Q lam x ^ 2) +
        deriv (hillWI Q lam) π * ∫ x in (0 : ℝ)..π, hillWII Q lam x ^ 2) lam := by
  rw [show hillDiscriminant Q = fun μ ↦ hillWI Q μ π + deriv (hillWII Q μ) π from
    funext (hillDiscriminant_def Q)]
  exact ((hasDerivAt_hillWI hQ lam π).add (hasDerivAt_deriv_hillWII hQ lam π)).congr_deriv
    (by ring)

/-- **The variation formula for the discriminant** (Levitan–Sargsjan (4.13)–(4.16)): for
continuous `Q`,
`Δ′(λ) = −∫₀^π (w_II(π) w_I(x)² + (w_II′(π) − w_I(π)) w_I(x) w_II(x) − w_I′(π) w_II(x)²) dx`.
No periodicity of `Q` is needed. -/
theorem deriv_hillDiscriminant (hQ : Continuous Q) (lam : ℂ) :
    deriv (hillDiscriminant Q) lam =
      -∫ x in (0 : ℝ)..π, (hillWII Q lam π * hillWI Q lam x ^ 2 +
        (deriv (hillWII Q lam) π - hillWI Q lam π) * hillWI Q lam x * hillWII Q lam x -
        deriv (hillWI Q lam) π * hillWII Q lam x ^ 2) := by
  have cφ := (isHillSolution_hillWI Q lam).continuous
  have cψ := (isHillSolution_hillWII Q lam).continuous
  have i1 : IntervalIntegrable (fun x ↦ hillWII Q lam π * hillWI Q lam x ^ 2) volume 0 π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x ↦ (deriv (hillWII Q lam) π - hillWI Q lam π) *
      (hillWI Q lam x * hillWII Q lam x)) volume 0 π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x ↦ deriv (hillWI Q lam) π * hillWII Q lam x ^ 2) volume 0 π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (g := fun x ↦
      hillWII Q lam π * hillWI Q lam x ^ 2 +
        (deriv (hillWII Q lam) π - hillWI Q lam π) * (hillWI Q lam x * hillWII Q lam x) -
        deriv (hillWI Q lam) π * hillWII Q lam x ^ 2) fun x _ ↦ by ring,
    intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, (hasDerivAt_hillDiscriminant hQ lam).deriv]
  ring

end TauCeti
