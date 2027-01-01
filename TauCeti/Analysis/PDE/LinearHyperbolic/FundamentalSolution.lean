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
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Analytic.ExponentialIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.ContinuousFamily
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Convergence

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

The definition involves a weight `τ < -τ₀`, but `E` does not depend on it
(`IsHyperbolicWrt.forwardFundamentalSolution_eq_forwardFundamentalSolution`). Its pairing with a
test function `ψ` is `∫ G(ξ, iτ) / P(2πξ + iτθ) dξ`, where
`G(ξ, z) = ∫ e^{izℓ(x)} 𝐞(⟨x, ξ⟩) ψ(x) dx` and `ℓ(x) = ⟨x, θ⟩`, and the integrand is holomorphic
in `z` below the line `Im z = -τ₀`. So the integral is unchanged when `τ` moves, by Cauchy's
theorem on rectangles together with the translation invariance of Lebesgue measure: a real shift
of `z` is a translation of `ξ`. That `E` is supported in the dual cone
`{x : ⟨x, y⟩ ≥ 0 for all y ∈ Γ}` of the Gårding cone `Γ` is not proved here.

## Main declarations

* `MvPolynomial.IsHyperbolicWrt.hasTemperateGrowth_inv_eval`: `ξ ↦ 1 / P(ξ + iτθ)` has temperate
  growth for `τ < -τ₀`.
* `MvPolynomial.forwardFundamentalSolution`: the distribution
  `E = e^{-τ⟨x, θ⟩} 𝓕⁻¹[1 / P(2πξ + iτθ)]`.
* `MvPolynomial.IsHyperbolicWrt.complexPairing_forwardFundamentalSolution`: the pairing of `E`
  with a complex test function.
* `IsHyperbolicWrt.complexPairing_forwardFundamentalSolution_reflectTranslate_constCoeffOp`:
  `E` is a fundamental solution of `P(D)`, in the form `E ∗ P(D)χ = χ`.
* `IsHyperbolicWrt.forwardFundamentalSolution_eq_forwardFundamentalSolution`: `E` does not
  depend on the weight `τ < -τ₀`.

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
(`IsHyperbolicWrt.complexPairing_forwardFundamentalSolution_reflectTranslate_constCoeffOp`)
that does not depend on `τ < -τ₀`
(`IsHyperbolicWrt.forwardFundamentalSolution_eq_forwardFundamentalSolution`).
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

/-! ### Independence of the weight

The pairing of `E` with a test function `ψ` at the weight `τ` is the integral over `ℝ^d` of
`ξ ↦ F(ξ, iτ)`, where `F(ξ, z) = G(ξ, z) / P(2πξ + zθ)`,
`G(ξ, z) = ∫ e^{izℓ(x)} 𝐞(⟨x, ξ⟩) ψ(x) dx` and `ℓ(x) = ⟨x, θ⟩`; `F(ξ, ·)` is holomorphic where
`Im z < -τ₀`. A real shift of `z` is a translation of `ξ` by a multiple of `θ / 2π`. Cauchy's
theorem for `z ↦ F(ξ, z)` on the rectangle with corners `iτ` and `1 + iτ'`, integrated over `ξ`,
then shows that the integrals at `τ` and `τ'` agree: each horizontal side integrates to the
integral at its height, by Fubini's theorem, and the two vertical sides are translates of each
other in `ξ`, so their integrals cancel. The integrals converge because `t ↦ e^{-tℓ} ψ` is
continuous into the test functions, so the inverse Fourier transforms of `e^{-tℓ} ψ` decay
uniformly for `t` in a compact interval, and `|P(2πξ + itθ)|` is bounded below by Gårding's lower
bound. -/

section Weight

open Complex

variable {P : MvPolynomial (Fin d) ℂ} {θ : Fin d → ℝ} {τ₀ τ τ' : ℝ}
  {ψ : 𝓓((⊤ : Opens (CoordinateSpace d)), ℂ)}

variable (θ) in
/-- The test function `x ↦ e^{-t⟨x, θ⟩} ψ(x)`. -/
private def weightedTestFunction (ψ : 𝓓((⊤ : Opens (CoordinateSpace d)), ℂ)) (t : ℝ) :
    𝓓((⊤ : Opens (CoordinateSpace d)), ℂ) :=
  TestFunction.smulLeftCLM ⊤ ℂ ⊤ (fun x : CoordinateSpace d ↦ Real.exp (-(t * ∑ i, x i * θ i))) ψ

private theorem weightedTestFunction_apply (t : ℝ) (x : CoordinateSpace d) :
    weightedTestFunction θ ψ t x = Real.exp (-(t * ∑ i, x i * θ i)) • ψ x := by
  rw [weightedTestFunction, TestFunction.smulLeftCLM_apply_apply (by fun_prop)]

variable (θ) in
/-- The inverse Fourier transform of `x ↦ e^{-t⟨x, θ⟩} ψ(x)`. -/
private def weightedFourierInv (ψ : 𝓓((⊤ : Opens (CoordinateSpace d)), ℂ)) (t : ℝ) :
    𝓢(CoordinateSpace d, ℂ) :=
  𝓕⁻ (TestFunction.toSchwartzMapCLM ℝ (weightedTestFunction θ ψ t))

/-- `t ↦ e^{-t⟨·, θ⟩} ψ` is continuous into the test functions, so its inverse Fourier transform
is continuous into the Schwartz space. -/
private theorem continuous_weightedFourierInv : Continuous (weightedFourierInv θ ψ) := by
  have hw : Continuous (weightedTestFunction θ ψ) := by
    refine TestFunction.continuous_of_contDiff_uncurry ψ.hasCompactSupport (by simp)
      (fun t ↦ (TestFunction.tsupport_smulLeftCLM_subset _ _).trans Set.inter_subset_right) ?_
    simp only [weightedTestFunction_apply]
    have := ψ.contDiff
    fun_prop
  exact (fourierInvCLM ℝ 𝓢(CoordinateSpace d, ℂ)).continuous.comp
    ((TestFunction.toSchwartzMapCLM ℝ).continuous.comp hw)

variable (θ) in
/-- The entire function `z ↦ ∫ e^{izℓ(x)} 𝐞(⟨x, ξ⟫) ψ(x) dx`, with `ℓ(x) = ⟨x, θ⟩`. At `z = it` it
is the inverse Fourier transform of `e^{-tℓ} ψ` at `ξ`. -/
private def fourierLaplace (ψ : 𝓓((⊤ : Opens (CoordinateSpace d)), ℂ)) (ξ : CoordinateSpace d)
    (z : ℂ) : ℂ :=
  ∫ x, cexp (z * (I * ∑ i, x i * θ i)) • (𝐞 ⟪x, ξ⟫ • ψ x)

private theorem differentiable_fourierLaplace (ξ : CoordinateSpace d) :
    Differentiable ℂ (fourierLaplace θ ψ ξ) := by
  have hc : Continuous fun x : CoordinateSpace d ↦ 𝐞 ⟪x, ξ⟫ • ψ x :=
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul ψ.continuous
  have hs : HasCompactSupport fun x : CoordinateSpace d ↦ 𝐞 ⟪x, ξ⟫ • ψ x :=
    ψ.hasCompactSupport.mono fun x hx hψ ↦ hx (by simp [hψ])
  have hℓ : Continuous fun x : CoordinateSpace d ↦ (I * ∑ i, x i * θ i : ℂ) := by
    fun_prop
  have := differentiable_integral_cexp_apply_smul_of_hasCompactSupport (W := ℂ) (μ := volume)
    ((ContinuousLinearMap.mul ℂ ℂ).continuous.comp hℓ) (hc.integrable_of_hasCompactSupport hs) hs
  convert this using 2
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [mul_comm]

variable (θ) in
/-- The vector `θ / 2π`: translating `ξ` by `s θ / 2π` shifts `2πξ + zθ` to `2πξ + (z + s)θ`. -/
private def fourierShift : CoordinateSpace d := (2 * π)⁻¹ • WithLp.toLp 2 θ

private theorem inner_fourierShift (x : CoordinateSpace d) :
    ⟪x, fourierShift θ⟫ = (2 * π)⁻¹ * ∑ i, x i * θ i := by
  simp [fourierShift, PiLp.inner_apply, inner_smul_right, mul_comm]

private theorem fourierLaplace_add_mul_I (ξ : CoordinateSpace d) (s t : ℝ) :
    fourierLaplace θ ψ ξ (s + t * I) = weightedFourierInv θ ψ t (ξ + s • fourierShift θ) := by
  rw [weightedFourierInv, fourierInv_coe, Real.fourierInv_eq, fourierLaplace]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [TestFunction.toSchwartzMapCLM_apply, weightedTestFunction_apply, inner_add_right,
    inner_smul_right, inner_fourierShift]
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.real_smul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [← mul_assoc, ← Complex.exp_add]
  conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  have h2 : ((2 : ℂ) * π) * ((2 : ℂ) * π)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero hπ)
  linear_combination (↑t * ∑ i, ↑(x.ofLp i) * (↑(θ i) : ℂ)) * I_sq -
    (↑s * I * ∑ i, ↑(x.ofLp i) * (↑(θ i) : ℂ)) * h2

variable (P θ) in
/-- The symbol `z ↦ P(2πξ + zθ)`. -/
private def shiftedSymbol (ξ : CoordinateSpace d) (z : ℂ) : ℂ :=
  eval (fun j ↦ ((2 * π * ξ j : ℝ) : ℂ) + z * θ j) P

private theorem shiftedSymbol_add_mul_I (ξ : CoordinateSpace d) (s t : ℝ) :
    shiftedSymbol P θ ξ (s + t * I) = shiftedSymbol P θ (ξ + s • fourierShift θ) (t * I) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [shiftedSymbol, fourierShift]
  refine congrArg (fun f ↦ eval f P) ?_
  funext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private theorem continuous_shiftedSymbol_mul_I :
    Continuous fun p : CoordinateSpace d × ℝ ↦ shiftedSymbol P θ p.1 (p.2 * I) :=
  (MvPolynomial.continuous_eval P).comp (by fun_prop)

variable (P θ) in
/-- The integrand `F(ξ, z) = G(ξ, z) / P(2πξ + zθ)` of the contour shift. -/
private def contourIntegrand (ψ : 𝓓((⊤ : Opens (CoordinateSpace d)), ℂ)) (ξ : CoordinateSpace d)
    (z : ℂ) : ℂ :=
  (shiftedSymbol P θ ξ z)⁻¹ * fourierLaplace θ ψ ξ z

variable (P θ) in
/-- The integrand `ξ ↦ F(ξ, it)` on the horizontal line `Im z = t`. -/
private def lineIntegrand (ψ : 𝓓((⊤ : Opens (CoordinateSpace d)), ℂ)) (t : ℝ)
    (ξ : CoordinateSpace d) : ℂ :=
  (shiftedSymbol P θ ξ (t * I))⁻¹ * weightedFourierInv θ ψ t ξ

private theorem contourIntegrand_add_mul_I (ξ : CoordinateSpace d) (s t : ℝ) :
    contourIntegrand P θ ψ ξ (s + t * I) = lineIntegrand P θ ψ t (ξ + s • fourierShift θ) := by
  rw [contourIntegrand, lineIntegrand, shiftedSymbol_add_mul_I, fourierLaplace_add_mul_I]

private theorem measurable_lineIntegrand_uncurry :
    Measurable fun p : CoordinateSpace d × ℝ ↦ lineIntegrand P θ ψ p.2 p.1 := by
  have h1 : Measurable fun p : CoordinateSpace d × ℝ ↦ (shiftedSymbol P θ p.1 (p.2 * I))⁻¹ :=
    measurable_inv.comp continuous_shiftedSymbol_mul_I.measurable
  exact h1.mul
    ((continuous_weightedFourierInv.comp continuous_snd).eval continuous_fst).measurable

private theorem measurable_lineIntegrand (t : ℝ) : Measurable (lineIntegrand P θ ψ t) := by
  have h1 : Measurable fun ξ : CoordinateSpace d ↦ (shiftedSymbol P θ ξ (t * I))⁻¹ :=
    measurable_inv.comp
      (continuous_shiftedSymbol_mul_I.comp (continuous_id.prodMk continuous_const)).measurable
  exact h1.mul (weightedFourierInv θ ψ t).continuous.measurable

namespace IsHyperbolicWrt

private theorem shiftedSymbol_ne_zero
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (ξ : CoordinateSpace d) {z : ℂ} (hz : z.im < -τ₀) : shiftedSymbol P θ ξ z ≠ 0 := by
  convert h (fun j ↦ 2 * π * ξ j + z.re * θ j) z.im hz using 1
  refine congrArg (fun f ↦ eval f P) ?_
  funext j
  push_cast
  conv_lhs => rw [← re_add_im z]
  ring

/-- On a strip `a ≤ t ≤ b < -τ₀`, the line integrands decay like `(1 + ‖ξ‖)^{-(d + 1)}`
uniformly in `t`. -/
private theorem exists_norm_lineIntegrand_le (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    {a b : ℝ} (hb : b < -τ₀) :
    ∃ C, ∀ t ∈ Set.Icc a b, ∀ ξ,
      ‖lineIntegrand P θ ψ t ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
  obtain ⟨C, -, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_pow_mul_norm_le_of_continuousOn
    (continuous_weightedFourierInv (θ := θ) (ψ := ψ)).continuousOn 0 (d + 1)
  set κ := ‖eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P)‖ *
    (-b - τ₀) ^ P.totalDegree
  have hκ : 0 < κ :=
    mul_pos (norm_pos_iff.2 hP.eval_homogeneousComponent_ne_zero) (pow_pos (by linarith) _)
  refine ⟨κ⁻¹ * C, fun t ht ξ ↦ ?_⟩
  -- Gårding's lower bound, `|P(2πξ + itθ)| ≥ |P_m(θ)| (-t - τ₀)^m ≥ κ`.
  have hsym : κ ≤ ‖shiftedSymbol P θ ξ (t * I)‖ := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (a := -b - τ₀) (b := -t - τ₀)
      (by linarith) (by linarith [ht.2]) _) (norm_nonneg _)).trans ?_
    simpa [shiftedSymbol] using norm_eval_homogeneousComponent_mul_pow_le h (fun j ↦ 2 * π * ξ j)
      (z := t * I) (by simpa using ht.2.trans_lt hb)
  have hfl := hC t ht ξ
  rw [pow_zero, one_mul] at hfl
  rw [lineIntegrand, norm_mul, norm_inv, mul_assoc]
  exact mul_le_mul (inv_anti₀ hκ hsym) hfl (norm_nonneg _) (inv_nonneg.2 hκ.le)

private theorem integrable_lineIntegrand (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    {σ : ℝ} (hσ : σ < -τ₀) : Integrable (lineIntegrand P θ ψ σ) := by
  obtain ⟨C, hC⟩ := hP.exists_norm_lineIntegrand_le (ψ := ψ) (a := σ) h hσ
  exact ((integrable_one_add_norm (by simp)).const_mul C).mono'
    (measurable_lineIntegrand σ).aestronglyMeasurable (ae_of_all _ fun ξ ↦ hC σ ⟨le_rfl, le_rfl⟩ ξ)

/-- The line integrands are integrable on `ℝ^d × (a, b]` for `b < -τ₀`. -/
private theorem integrable_lineIntegrand_prod (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    {a b : ℝ} (hb : b < -τ₀) :
    Integrable (fun p : CoordinateSpace d × ℝ ↦ lineIntegrand P θ ψ p.2 p.1)
      (volume.prod (volume.restrict (Set.Ioc a b))) := by
  obtain ⟨C, hC⟩ := hP.exists_norm_lineIntegrand_le (ψ := ψ) (a := a) h hb
  have hg : Integrable (fun p : CoordinateSpace d × ℝ ↦
      C * (1 + ‖p.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * 1) (volume.prod (volume.restrict (Set.Ioc a b))) :=
    ((integrable_one_add_norm (by simp)).const_mul C).mul_prod (integrable_const _)
  refine hg.mono' measurable_lineIntegrand_uncurry.aestronglyMeasurable ?_
  rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict,
    ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)]
  exact ae_of_all _ fun p hp ↦ by
    simpa using hC p.2 (Set.Ioc_subset_Icc_self hp.2) p.1

/-- The translates `ξ ↦ F(ξ + sθ / 2π, iσ)` are integrable on `ℝ^d × (a, b]`. -/
private theorem integrable_lineIntegrand_translate (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    {σ : ℝ} (hσ : σ < -τ₀) (a b : ℝ) :
    Integrable (fun p : CoordinateSpace d × ℝ ↦ lineIntegrand P θ ψ σ (p.1 + p.2 • fourierShift θ))
      (volume.prod (volume.restrict (Set.Ioc a b))) := by
  have hmap : Continuous fun p : CoordinateSpace d × ℝ ↦ p.1 + p.2 • fourierShift θ := by
    fun_prop
  have hm : AEStronglyMeasurable (fun p : CoordinateSpace d × ℝ ↦
      lineIntegrand P θ ψ σ (p.1 + p.2 • fourierShift θ))
      (volume.prod (volume.restrict (Set.Ioc a b))) :=
    ((measurable_lineIntegrand σ).comp hmap.measurable).aestronglyMeasurable
  refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun s ↦
    (hP.integrable_lineIntegrand (ψ := ψ) h hσ).comp_add_right (s • fourierShift θ), ?_⟩
  have he (s : ℝ) : ∫ ξ, ‖lineIntegrand P θ ψ σ (ξ + s • fourierShift θ)‖ =
      ∫ ξ, ‖lineIntegrand P θ ψ σ ξ‖ :=
    integral_add_right_eq_self (fun ξ ↦ ‖lineIntegrand P θ ψ σ ξ‖) _
  simp only [he]
  exact integrable_const _

/-- **Cauchy's theorem** for `z ↦ F(ξ, z)` on the rectangle with corners `iτ` and `1 + iτ'`,
written with the horizontal sides as translates in `ξ`. -/
private theorem integral_boundary_rect_contourIntegrand_eq_zero
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (hτ' : τ' < -τ₀) (hle : τ ≤ τ') (ξ : CoordinateSpace d) :
    (∫ s in (0 : ℝ)..1, lineIntegrand P θ ψ τ (ξ + s • fourierShift θ)) -
        (∫ s in (0 : ℝ)..1, lineIntegrand P θ ψ τ' (ξ + s • fourierShift θ)) +
      I • (∫ t in τ..τ', lineIntegrand P θ ψ t (ξ + fourierShift θ)) -
        I • (∫ t in τ..τ', lineIntegrand P θ ψ t ξ) = 0 := by
  have e1 : ((τ : ℂ) * I).re = 0 := by simp
  have e2 : ((τ : ℂ) * I).im = τ := by simp
  have e3 : (1 + (τ' : ℂ) * I).re = 1 := by simp
  have e4 : (1 + (τ' : ℂ) * I).im = τ' := by simp
  have H := integral_boundary_rect_eq_zero_of_differentiableOn (contourIntegrand P θ ψ ξ) (τ * I)
    (1 + τ' * I) (fun z hz ↦ ?_)
  · rw [e1, e2, e3, e4] at H
    have h1 (t : ℝ) : contourIntegrand P θ ψ ξ (((1 : ℝ) : ℂ) + t * I) =
        lineIntegrand P θ ψ t (ξ + fourierShift θ) := by
      rw [contourIntegrand_add_mul_I, one_smul]
    have h0 (t : ℝ) : contourIntegrand P θ ψ ξ (((0 : ℝ) : ℂ) + t * I) =
        lineIntegrand P θ ψ t ξ := by
      rw [contourIntegrand_add_mul_I, zero_smul, add_zero]
    simpa only [contourIntegrand_add_mul_I, h1, h0] using H
  · rw [e1, e2, e3, e4, mem_reProdIm, Set.uIcc_of_le hle] at hz
    have hsym : Differentiable ℂ (shiftedSymbol P θ ξ) := fun z ↦ by
      have := (AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (A := ℂ)
        (f := fun z : ℂ ↦ fun j ↦ ((2 * π * ξ j : ℝ) : ℂ) + z * θ j) (z := z)
        (fun i ↦ by fun_prop) P).differentiableAt
      simp only at this
      exact this
    exact (((hsym z).inv (shiftedSymbol_ne_zero h ξ (hz.2.2.trans_lt hτ'))).mul
      (differentiable_fourierLaplace ξ z)).differentiableWithinAt

private theorem integral_integral_lineIntegrand_translate (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    {σ : ℝ} (hσ : σ < -τ₀) :
    ∫ ξ, ∫ s in (0 : ℝ)..1, lineIntegrand P θ ψ σ (ξ + s • fourierShift θ) =
      ∫ ξ, lineIntegrand P θ ψ σ ξ := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap (hP.integrable_lineIntegrand_translate h hσ 0 1)]
  simp [integral_add_right_eq_self (fun ξ ↦ lineIntegrand P θ ψ σ ξ)]

/-- **The contour shift.** The integrals of `ξ ↦ F(ξ, iτ)` and `ξ ↦ F(ξ, iτ')` agree. -/
private theorem integral_lineIntegrand_eq_of_le (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (hτ : τ < -τ₀) (hτ' : τ' < -τ₀) (hle : τ ≤ τ') :
    ∫ ξ, lineIntegrand P θ ψ τ ξ = ∫ ξ, lineIntegrand P θ ψ τ' ξ := by
  have hA (σ : ℝ) (hσ : σ < -τ₀) :
      Integrable fun ξ ↦ ∫ s in (0 : ℝ)..1, lineIntegrand P θ ψ σ (ξ + s • fourierShift θ) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (hP.integrable_lineIntegrand_translate h hσ 0 1).integral_prod_left
  have hV : Integrable fun ξ ↦ ∫ t in τ..τ', lineIntegrand P θ ψ t ξ := by
    simp only [intervalIntegral.integral_of_le hle]
    exact (hP.integrable_lineIntegrand_prod (a := τ) h hτ').integral_prod_left
  -- Integrating the rectangle identity over `ξ`, the two vertical sides cancel by translation
  -- invariance of Lebesgue measure.
  have key (f₁ f₂ g : CoordinateSpace d → ℂ) (h₁ : Integrable f₁) (h₂ : Integrable f₂)
      (hg : Integrable g) (H : ∀ ξ, f₁ ξ - f₂ ξ + I • g (ξ + fourierShift θ) - I • g ξ = 0) :
      ∫ ξ, f₁ ξ = ∫ ξ, f₂ ξ := by
    have hsum := integral_congr_ae (μ := volume) (ae_of_all _ H)
    have hg' := (hg.comp_add_right (fourierShift θ)).smul I
    rw [integral_zero, integral_sub (by exact (h₁.sub h₂).add hg') (by exact hg.smul I),
      integral_add (by exact h₁.sub h₂) (by exact hg'), integral_sub h₁ h₂,
      integral_smul, integral_smul, integral_add_right_eq_self g] at hsum
    linear_combination hsum
  rw [← hP.integral_integral_lineIntegrand_translate h hτ,
    ← hP.integral_integral_lineIntegrand_translate h hτ']
  exact key _ _ _ (hA τ hτ) (hA τ' hτ') hV
    (integral_boundary_rect_contourIntegrand_eq_zero h hτ' hle)

private theorem complexPairing_forwardFundamentalSolution_eq_integral_lineIntegrand
    (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (hτ : τ < -τ₀) :
    (forwardFundamentalSolution P θ τ).complexPairing ψ = ∫ ξ, lineIntegrand P θ ψ τ ξ :=
  hP.complexPairing_forwardFundamentalSolution h hτ ψ _ fun x ↦ by
    rw [TestFunction.toSchwartzMapCLM_apply, weightedTestFunction_apply]

/-- **The forward fundamental solution does not depend on the weight.** If `P` is hyperbolic with
respect to `θ` and `P(ξ + iτθ) ≠ 0` for all real `ξ` and `τ < -τ₀`, then the distributions
`E = e^{-τ⟨x, θ⟩} 𝓕⁻¹[1 / P(2πξ + iτθ)]` are the same for all weights `τ < -τ₀`. -/
theorem forwardFundamentalSolution_eq_forwardFundamentalSolution (hP : IsHyperbolicWrt P θ)
    (h : ∀ (ξ : Fin d → ℝ) (τ : ℝ), τ < -τ₀ →
      eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (hτ : τ < -τ₀) (hτ' : τ' < -τ₀) :
    forwardFundamentalSolution P θ τ = forwardFundamentalSolution P θ τ' := by
  have key (ψ : 𝓓((⊤ : Opens (CoordinateSpace d)), ℂ)) :
      (forwardFundamentalSolution P θ τ).complexPairing ψ =
        (forwardFundamentalSolution P θ τ').complexPairing ψ := by
    rw [hP.complexPairing_forwardFundamentalSolution_eq_integral_lineIntegrand h hτ,
      hP.complexPairing_forwardFundamentalSolution_eq_integral_lineIntegrand h hτ']
    rcases le_total τ τ' with hle | hle
    · exact hP.integral_lineIntegrand_eq_of_le h hτ hτ' hle
    · exact (hP.integral_lineIntegrand_eq_of_le h hτ' hτ hle).symm
  ext φ
  rw [← Distribution.complexPairing_postcompCLM_ofRealCLM, key,
    Distribution.complexPairing_postcompCLM_ofRealCLM]

end IsHyperbolicWrt

end Weight

end MvPolynomial
