/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
public import TauCeti.Analysis.MvPolynomial.Hyperbolic.Complex
public import TauCeti.Analysis.PDE.ConstantCoefficient
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff

/-!
# The forward fundamental solution of a hyperbolic operator

Let `P` be a complex polynomial in `d` variables, hyperbolic with respect to the direction `θ`
(`MvPolynomial.IsHyperbolicWrt`): its principal part does not vanish at `θ`, and
`P(ξ + iτθ) ≠ 0` for every real `ξ` and every `τ < -τ₀`. By Gårding's lower bound
`|P(ξ + iτθ)| ≥ |P_m(θ)| (-τ - τ₀)^m` (`MvPolynomial.norm_eval_homogeneousComponent_mul_pow_le`),
for `τ < -τ₀` the function `ξ ↦ 1 / P(ξ + iτθ)` is bounded, and it is smooth with every
derivative of polynomial growth (`MvPolynomial.IsHyperbolicWrt.hasTemperateGrowth_inv_eval`).
This rests on the general fact that the reciprocal of a function of temperate growth that is
bounded below by a negative power of `1 + ‖ξ‖` has temperate growth
(`Function.HasTemperateGrowth.inv`).

So `1 / P(ξ + iτθ)` is a Fourier multiplier, and the forward fundamental solution of `P(D)`,
`D = -i∂` (`MvPolynomial.constCoeffOp`), is the distribution

`E = e^{-τ⟨x, θ⟩} 𝓕⁻¹[ξ ↦ 1 / P(ξ + iτθ)]`

(`MvPolynomial.forwardFundamentalSolution`). With Mathlib's normalisation of the Fourier
transform, whose frequency is `ξ / 2π`, the symbol is `ξ ↦ 1 / P(2πξ + iτθ)`: the tempered
distribution `𝓕⁻¹[1 / P(2πξ + iτθ)]` is the Fourier multiplier with this symbol applied to the
Dirac mass at `0`. Its pairing with a complex test function `ψ` is
`∫ 𝓕⁻¹(e^{-τ⟨·, θ⟩} ψ)(ξ) / P(2πξ + iτθ) dξ`
(`MvPolynomial.IsHyperbolicWrt.complexPairing_forwardFundamentalSolution`).

The main result is that `E` is a fundamental solution, `P(D)E = δ`. It is stated as
`E ∗ P(D)χ = χ` for every complex test function `χ`: the pairing of `E` with the reflected
translate `y ↦ P(D)χ(x - y)` is `χ(x)`
(`IsHyperbolicWrt.complexPairing_forwardFundamentalSolution_reflectTranslate_constCoeffOp`).
At `x = 0` this is `⟨P(D)E, Rχ⟩ = ⟨E, P(-D)Rχ⟩ = Rχ(0)`, where `Rχ(y) = χ(-y)`, since the
transpose of `P(D)` is `P(-D)` and `P(-D)Rχ` is the reflection of `P(D)χ`. The proof is the
Fourier–Laplace transform of `P(D)χ`: with `v = e^{τ⟨·, θ⟩} P(D)χ` and `w₀ = e^{τ⟨·, θ⟩} χ`,
`𝓕 v(ξ) = P(2πξ + iτθ) 𝓕 w₀(ξ)` (`MvPolynomial.exists_schwartzMap_exp_smul_constCoeffOp`), so the
symbol cancels and Fourier inversion gives `w₀(x) = e^{τ⟨x, θ⟩} χ(x)`.

The definition depends on the weight `τ`. That `E` does not depend on `τ < -τ₀`, and that it is
supported in the dual cone `{x : ⟨x, y⟩ ≥ 0 for all y ∈ Γ}` of the Gårding cone `Γ`, both by a
contour shift, are not proved here.

## Main declarations

* `MvPolynomial.IsHyperbolicWrt.hasTemperateGrowth_inv_eval`: `ξ ↦ 1 / P(ξ + iτθ)` has temperate
  growth for `τ < -τ₀`.
* `MvPolynomial.forwardFundamentalSolution`: the distribution
  `E = e^{-τ⟨x, θ⟩} 𝓕⁻¹[1 / P(2πξ + iτθ)]`.
* `MvPolynomial.IsHyperbolicWrt.complexPairing_forwardFundamentalSolution`: the pairing of `E`
  with a complex test function.
* `IsHyperbolicWrt.complexPairing_forwardFundamentalSolution_reflectTranslate_constCoeffOp`:
  `E` is a fundamental solution of `P(D)`, in the form `E ∗ P(D)χ = χ`.

## References

* L. Gårding, *Linear hyperbolic partial differential equations with constant coefficients*,
  Acta Math. 85 (1951), 1–62.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer, 1983,
  Chapter 12.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap FourierTransform Real TopologicalSpace TauCeti
open scoped ContDiff Distributions RealInnerProductSpace

namespace MvPolynomial

namespace IsHyperbolicWrt

variable {ι : Type*} [Fintype ι] {P : MvPolynomial ι ℂ} {θ : ι → ℝ} {τ₀ τ : ℝ}

/-- **The symbol of the forward fundamental solution.** If `P` is hyperbolic with respect to `θ`
and `P(ξ + iτθ) ≠ 0` for all real `ξ` and `τ < -τ₀`, then for `τ < -τ₀` the function
`ξ ↦ 1 / P(ξ + iτθ)` is smooth with every derivative of polynomial growth. For the explicit
lower bound on `|P(ξ + iτθ)|` see `MvPolynomial.norm_eval_homogeneousComponent_mul_pow_le`. -/
theorem hasTemperateGrowth_inv_eval (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : ι → ℝ) (τ : ℝ), τ < -τ₀ → eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (hτ : τ < -τ₀) :
    (fun ξ : EuclideanSpace ℝ ι ↦
      (eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P)⁻¹).HasTemperateGrowth := by
  have hpoly : (fun ξ : EuclideanSpace ℝ ι ↦
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P).HasTemperateGrowth :=
    Function.HasTemperateGrowth.mvPolynomial_eval (fun i ↦ by
      simpa using (Complex.ofRealCLM.comp (EuclideanSpace.proj i :
        EuclideanSpace ℝ ι →L[ℝ] ℝ)).hasTemperateGrowth.fun_add
          (.const ((τ : ℂ) * Complex.I * θ i))) P
  have hc : 0 < ‖eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P)‖ *
      (-τ - τ₀) ^ P.totalDegree :=
    mul_pos (norm_pos_iff.2 hP.eval_homogeneousComponent_ne_zero) (pow_pos (by linarith) _)
  refine hpoly.inv hc (k := 0) fun ξ ↦ ?_
  rw [pow_zero, mul_one]
  simpa using norm_eval_homogeneousComponent_mul_pow_le h (fun i ↦ ξ i) (z := τ * Complex.I)
    (by simpa using hτ)

end IsHyperbolicWrt

variable {d : ℕ}

/-- **The forward fundamental solution** of the constant-coefficient operator `P(D)`,
`D = -i∂`, with respect to the direction `θ`, at the weight `τ`: the distribution

`E = e^{-τ⟨x, θ⟩} 𝓕⁻¹[ξ ↦ 1 / P(2πξ + iτθ)]`,

where `𝓕` is Mathlib's Fourier transform, with frequency `ξ / 2π`. The tempered distribution
`𝓕⁻¹[1 / P(2πξ + iτθ)]` is the Fourier multiplier with symbol `1 / P(2πξ + iτθ)` applied to the
Dirac mass at `0`. When `P` is hyperbolic with respect to `θ` and `τ < -τ₀`, the symbol has
temperate growth (`MvPolynomial.IsHyperbolicWrt.hasTemperateGrowth_inv_eval`), and `E` is a
fundamental solution of `P(D)`
(`IsHyperbolicWrt.complexPairing_forwardFundamentalSolution_reflectTranslate_constCoeffOp`).
Otherwise the Fourier multiplier, and so `E`, may be `0`. -/
def forwardFundamentalSolution (P : MvPolynomial (Fin d) ℂ) (θ : Fin d → ℝ) (τ : ℝ) :
    𝓓'((⊤ : Opens (CoordinateSpace d)), ℂ) :=
  Distribution.smulLeftCLM ⊤ ℂ ⊤ (fun x : CoordinateSpace d ↦ Real.exp (-(τ * ∑ i, x i * θ i)))
    (TemperedDistribution.toDistribution ⊤ (TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : CoordinateSpace d ↦
        (eval (fun j ↦ ((2 * π * ξ j : ℝ) : ℂ) + τ * Complex.I * θ j) P)⁻¹)
      (TemperedDistribution.delta 0)))

namespace IsHyperbolicWrt

variable {P : MvPolynomial (Fin d) ℂ} {θ : Fin d → ℝ} {τ₀ τ : ℝ}

/-- The symbol `ξ ↦ 1 / P(2πξ + iτθ)` of the forward fundamental solution, in Mathlib's
normalisation of the Fourier transform, has temperate growth. -/
theorem hasTemperateGrowth_inv_eval_two_pi_mul (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (hτ : τ < -τ₀) :
    (fun ξ : CoordinateSpace d ↦
      (eval (fun j ↦ ((2 * π * ξ j : ℝ) : ℂ) + τ * Complex.I * θ j) P)⁻¹).HasTemperateGrowth := by
  have h2π := (hP.hasTemperateGrowth_inv_eval h hτ).comp
    ((2 * π) • ContinuousLinearMap.id ℝ (CoordinateSpace d)).hasTemperateGrowth
  convert h2π using 1
  funext ξ
  simp

/-- **The pairing of the forward fundamental solution with a test function.** If `P` is
hyperbolic with respect to `θ`, `P(ξ + iτθ) ≠ 0` for all real `ξ` and `τ < -τ₀`, and `τ < -τ₀`,
then the pairing of `E = e^{-τ⟨x, θ⟩} 𝓕⁻¹[1 / P(2πξ + iτθ)]` with a complex test function `ψ` is
`∫ 𝓕⁻¹ w(ξ) / P(2πξ + iτθ) dξ`, where `w = e^{-τ⟨·, θ⟩} ψ`. -/
theorem complexPairing_forwardFundamentalSolution (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (hτ : τ < -τ₀) (ψ : 𝓓((⊤ : Opens (CoordinateSpace d)), ℂ)) (w : 𝓢(CoordinateSpace d, ℂ))
    (hw : ∀ x, w x = Real.exp (-(τ * ∑ i, x i * θ i)) • ψ x) :
    (forwardFundamentalSolution P θ τ).complexPairing ψ =
      ∫ ξ, (eval (fun j ↦ ((2 * π * ξ j : ℝ) : ℂ) + τ * Complex.I * θ j) P)⁻¹ * 𝓕⁻ w ξ := by
  have hexp : ContDiff ℝ ∞ fun x : CoordinateSpace d ↦ Real.exp (-(τ * ∑ i, x i * θ i)) := by
    fun_prop
  have hW : TestFunction.toSchwartzMapCLM ℝ (TestFunction.smulLeftCLM ⊤ ℂ ⊤
      (fun x : CoordinateSpace d ↦ Real.exp (-(τ * ∑ i, x i * θ i))) ψ) = w := by
    ext x
    rw [TestFunction.toSchwartzMapCLM_apply, TestFunction.smulLeftCLM_apply_apply hexp, hw]
  rw [forwardFundamentalSolution, Distribution.complexPairing_smulLeftCLM,
    Distribution.complexPairing_toDistribution, hW,
    TemperedDistribution.fourierMultiplierCLM_apply_apply, TemperedDistribution.delta_apply,
    fourier_coe, Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    smulLeftCLM_apply_apply (hP.hasTemperateGrowth_inv_eval_two_pi_mul h hτ), smul_eq_mul]

/-- **The forward fundamental solution is a fundamental solution**, `P(D)E = δ`. If `P` is
hyperbolic with respect to `θ`, `P(ξ + iτθ) ≠ 0` for all real `ξ` and `τ < -τ₀`, and `τ < -τ₀`,
then `E = e^{-τ⟨x, θ⟩} 𝓕⁻¹[1 / P(2πξ + iτθ)]` satisfies `E ∗ P(D)χ = χ` for every complex test
function `χ`: its pairing with the reflected translate `ψ(y) = P(D)χ(x - y)` is `χ(x)`. At
`x = 0` this is `⟨P(D)E, Rχ⟩ = ⟨E, P(-D)Rχ⟩ = Rχ(0)`, with `Rχ(y) = χ(-y)`, since the transpose of
`P(D)` is `P(-D)` and `P(-D)Rχ` is the reflection of `P(D)χ`. -/
theorem complexPairing_forwardFundamentalSolution_reflectTranslate_constCoeffOp
    (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (hτ : τ < -τ₀) (χ ψ : 𝓓((⊤ : Opens (CoordinateSpace d)), ℂ)) (x : CoordinateSpace d)
    (hψ : ∀ y, ψ y = constCoeffOp P χ (x - y)) :
    (forwardFundamentalSolution P θ τ).complexPairing ψ = χ x := by
  set ℓ : CoordinateSpace d → ℝ := fun y ↦ ∑ i, y i * θ i with hℓ
  have hℓsub (y : CoordinateSpace d) : ℓ (x - y) = ℓ x - ℓ y := by
    simp [hℓ, sub_mul, Finset.sum_sub_distrib]
  -- `w₀ = e^{τ⟨·, θ⟩} χ` and `v = e^{τ⟨·, θ⟩} P(D)χ` are Schwartz functions, with
  -- `𝓕 v(ξ) = P(2πξ + iτθ) 𝓕 w₀(ξ)`.
  have hℓc : ContDiff ℝ ∞ ℓ := by fun_prop
  have hχs : HasCompactSupport fun y ↦ Real.exp (τ * ℓ y) • χ y :=
    χ.hasCompactSupport.mono fun y hy hχy ↦ hy (by simp [hχy])
  set w₀ : 𝓢(CoordinateSpace d, ℂ) :=
    hχs.toSchwartzMap ((Real.contDiff_exp.comp (contDiff_const.mul hℓc)).smul χ.contDiff)
  obtain ⟨v, hv, hvξ⟩ :=
    exists_schwartzMap_exp_smul_constCoeffOp P θ τ (u := χ) w₀ fun _ ↦ rfl
  have hv' (y : CoordinateSpace d) : v y = Real.exp (τ * ℓ y) • constCoeffOp P χ y := hv y
  -- The test function `e^{-τ⟨·, θ⟩} ψ` is `e^{-τ⟨x, θ⟩} v(x - ·)`.
  set W : 𝓢(CoordinateSpace d, ℂ) :=
    (Real.exp (-(τ * ℓ x)) : ℂ) • reflectTranslateCLM ℂ x v
  have hW (y : CoordinateSpace d) : W y = Real.exp (-(τ * ℓ y)) • ψ y := by
    simp only [W, smul_apply, reflectTranslateCLM_apply, hv', hψ, hℓsub, Complex.real_smul,
      smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  rw [complexPairing_forwardFundamentalSolution hP h hτ ψ W hW]
  -- The symbol cancels, and Fourier inversion gives `w₀(x) = e^{τ⟨x, θ⟩} χ(x)`.
  have hint : (fun ξ ↦ (eval (fun j ↦ ((2 * π * ξ j : ℝ) : ℂ) + τ * Complex.I * θ j) P)⁻¹ *
      𝓕⁻ W ξ) = fun ξ ↦ (Real.exp (-(τ * ℓ x)) : ℂ) • (𝐞 ⟪ξ, x⟫ • 𝓕 w₀ ξ) := by
    funext ξ
    have hP0 : eval (fun j ↦ ((2 * π * ξ j : ℝ) : ℂ) + τ * Complex.I * θ j) P ≠ 0 :=
      h (fun j ↦ 2 * π * ξ j) τ hτ
    rw [FourierTransform.fourierInv_smul, smul_apply, fourierInv_reflectTranslateCLM_apply, hvξ]
    simp only [Circle.smul_def, smul_eq_mul]
    field_simp
  have hinv : ∫ ξ, 𝐞 ⟪ξ, x⟫ • 𝓕 w₀ ξ = w₀ x := by
    rw [← Real.fourierInv_eq, ← fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  rw [hint, integral_smul, hinv]
  simp [w₀, ← mul_assoc, ← Complex.exp_add]

end IsHyperbolicWrt

end MvPolynomial
