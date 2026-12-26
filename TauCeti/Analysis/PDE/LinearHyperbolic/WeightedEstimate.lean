/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Hyperbolic.Complex
public import TauCeti.Analysis.PDE.ConstantCoefficient

/-!
# The weighted `L²` estimate for hyperbolic operators

Let `P` be a complex polynomial of total degree `m` in `d` variables, with principal part `P_m`,
and `θ ∈ ℝ^d` a direction such that `P(ξ + iτθ) ≠ 0` for every real `ξ` and every `τ < -τ₀`; this
is the second condition in the definition of a polynomial hyperbolic with respect to `θ`
(`MvPolynomial.IsHyperbolicWrt`). For `τ < -τ₀` and every `u ∈ C_c^∞(ℝ^d)`, the operator
`P(D)`, `D = -i∂` (`MvPolynomial.constCoeffOp`), satisfies the weighted estimate

`|P_m(θ)| (-τ - τ₀)^m ‖e^{τ⟨·, θ⟩} u‖_{L²} ≤ ‖e^{τ⟨·, θ⟩} P(D)u‖_{L²}`

(`TauCeti.mul_integral_norm_exp_smul_sq_le_integral_constCoeffOp_of_hasCompactSupport`, stated
with the squares of both sides). For `τ` very negative the weight `e^{τ⟨x, θ⟩}` is small on the
side `⟨x, θ⟩ > 0` into which solutions of the forward Cauchy problem propagate. If `P_m(θ) ≠ 0`,
which is the first condition of `MvPolynomial.IsHyperbolicWrt`, the constant
`|P_m(θ)| (-τ - τ₀)^m` grows like `|τ|^m` as `τ → -∞`; if `P_m(θ) = 0` the constant is `0` and the
estimate is trivial.

The proof is Plancherel's theorem. With `w = e^{τ⟨·, θ⟩} u`, the Fourier transform of
`e^{τ⟨·, θ⟩} P(D)u` is `P(2πξ + iτθ) 𝓕 w(ξ)`
(`MvPolynomial.exists_schwartzMap_exp_smul_constCoeffOp`), and Gårding's lower bound
`|P(ξ + iτθ)| ≥ |P_m(θ)| (-τ - τ₀)^m` (`MvPolynomial.norm_eval_homogeneousComponent_mul_pow_le`)
holds at every frequency. The estimate holds more generally whenever `e^{τ⟨·, θ⟩} u` is a Schwartz
function (`TauCeti.mul_integral_norm_exp_smul_sq_le_integral_constCoeffOp`).

## Main results

* `TauCeti.mul_integral_norm_exp_smul_sq_le_integral_constCoeffOp`: the weighted estimate when
  `e^{τ⟨·, θ⟩} u` is a Schwartz function.
* `TauCeti.mul_integral_norm_exp_smul_sq_le_integral_constCoeffOp_of_hasCompactSupport`: the
  weighted estimate for smooth compactly supported `u`.

## References

* L. Gårding, *Linear hyperbolic partial differential equations with constant coefficients*,
  Acta Math. 85 (1951), 1–62.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer, 1983,
  §12.3.
-/

public section

open MvPolynomial MeasureTheory SchwartzMap FourierTransform Real
open scoped ContDiff

namespace TauCeti

variable {d : ℕ} {P : MvPolynomial (Fin d) ℂ} {θ : Fin d → ℝ} {τ₀ τ : ℝ}

/-- **The weighted `L²` estimate.** If `P(ξ + iτθ) ≠ 0` for all real `ξ` and `τ < -τ₀`, then for
`τ < -τ₀` and every `u` such that `e^{τ⟨·, θ⟩} u` is a Schwartz function,
`(|P_m(θ)| (-τ - τ₀)^m)² ∫ |e^{τ⟨x, θ⟩} u(x)|² dx ≤ ∫ |e^{τ⟨x, θ⟩} P(D)u(x)|² dx`, where `m` is
the total degree of `P` and `P_m` its principal part. -/
theorem mul_integral_norm_exp_smul_sq_le_integral_constCoeffOp
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (hτ : τ < -τ₀) {u : CoordinateSpace d → ℂ} (w : 𝓢(CoordinateSpace d, ℂ))
    (hw : ∀ x, w x = Real.exp (τ * ∑ i, x i * θ i) • u x) :
    (‖eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P)‖ *
        (-τ - τ₀) ^ P.totalDegree) ^ 2 * ∫ x, ‖Real.exp (τ * ∑ i, x i * θ i) • u x‖ ^ 2 ≤
      ∫ x, ‖Real.exp (τ * ∑ i, x i * θ i) • constCoeffOp P u x‖ ^ 2 := by
  obtain ⟨v, hv, hvξ⟩ := exists_schwartzMap_exp_smul_constCoeffOp P θ τ w hw
  simp_rw [← hw, ← hv]
  rw [← integral_norm_sq_fourier w, ← integral_norm_sq_fourier v, ← integral_const_mul]
  refine integral_mono ((((𝓕 w).memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero).const_mul _)
    (((𝓕 v).memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero) fun ξ ↦ ?_
  rw [hvξ, norm_smul, mul_pow _ ‖𝓕 w ξ‖]
  gcongr
  · exact mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)
  -- Gårding's lower bound at the real point `2πξ` and `z = iτ`.
  convert norm_eval_homogeneousComponent_mul_pow_le h (fun j ↦ 2 * π * ξ j)
    (z := τ * Complex.I) (by simpa using hτ) using 3
  simp

/-- **The weighted `L²` estimate for test functions.** If `P(ξ + iτθ) ≠ 0` for all real `ξ` and
`τ < -τ₀`, then for `τ < -τ₀` and every smooth compactly supported `u`,
`(|P_m(θ)| (-τ - τ₀)^m)² ∫ |e^{τ⟨x, θ⟩} u(x)|² dx ≤ ∫ |e^{τ⟨x, θ⟩} P(D)u(x)|² dx`, where `m` is
the total degree of `P` and `P_m` its principal part. -/
theorem mul_integral_norm_exp_smul_sq_le_integral_constCoeffOp_of_hasCompactSupport
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (hτ : τ < -τ₀) {u : CoordinateSpace d → ℂ} (hu : ContDiff ℝ ∞ u)
    (hus : HasCompactSupport u) :
    (‖eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P)‖ *
        (-τ - τ₀) ^ P.totalDegree) ^ 2 * ∫ x, ‖Real.exp (τ * ∑ i, x i * θ i) • u x‖ ^ 2 ≤
      ∫ x, ‖Real.exp (τ * ∑ i, x i * θ i) • constCoeffOp P u x‖ ^ 2 := by
  have hs : HasCompactSupport fun x ↦ Real.exp (τ * ∑ i, x i * θ i) • u x :=
    hus.mono fun x hx hux ↦ hx (by simp [hux])
  have hℓ : ContDiff ℝ ∞ fun x : CoordinateSpace d ↦ ∑ i, x i * θ i := by
    simpa [PiLp.inner_apply] using
      (innerSL ℝ (WithLp.toLp 2 θ : CoordinateSpace d)).contDiff (n := ∞)
  have hc : ContDiff ℝ ∞ fun x : CoordinateSpace d ↦ Real.exp (τ * ∑ i, x i * θ i) • u x :=
    (Real.contDiff_exp.comp (contDiff_const.mul hℓ)).smul hu
  exact mul_integral_norm_exp_smul_sq_le_integral_constCoeffOp h hτ (hs.toSchwartzMap hc)
    fun _ ↦ rfl

end TauCeti
