/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.PDE.PoissonIntegral.Euclidean
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Levy.Transforms

/-!
# The Fourier transform of `e^{-2πa‖x‖}` and the Poisson kernel

On a finite-dimensional real inner product space `V` of dimension `n`, with Mathlib's Fourier
transform `𝓕 f ξ = ∫ e^{-2πi⟪x, ξ⟫} f x dx`, the exponential `e^{-2πa‖x‖}`, `a > 0`, has
transform

`𝓕(e^{-2πa‖·‖})(ξ) = Γ((n + 1) / 2) / π ^ ((n + 1) / 2) · a / (a ^ 2 + ‖ξ‖ ^ 2) ^ ((n + 1) / 2)`,

the Poisson kernel `P_a(ξ)` (`TauCeti.euclideanPoissonKernel`) written on `V`. Fourier inversion
then gives `𝓕 P_t(ξ) = e^{-2πt‖ξ‖}` on `ℝⁿ` for `t > 0`, and the convolution theorem gives the
semigroup law `P_s ⋆ P_t = P_{s+t}` for `s, t > 0`, as an identity of functions.

## Main results

* `TauCeti.fourier_exp_neg_two_pi_mul_norm`: the transform of `e^{-2πa‖x‖}` for `a > 0`.
* `TauCeti.fourier_exp_neg_two_pi_norm`: its case `a = 1`,
  `Γ((n + 1) / 2) π^{-(n + 1) / 2} (1 + ‖ξ‖ ^ 2)^{-(n + 1) / 2}`.
* `TauCeti.fourier_euclideanPoissonKernel`: `𝓕 P_t(ξ) = e^{-2πt‖ξ‖}` for `t > 0`.
* `TauCeti.convolution_euclideanPoissonKernel`: `P_s ⋆ P_t = P_{s+t}` for `s, t > 0`.

## Implementation notes

Subordination writes `e^{-2πa‖x‖}` as an average of Gaussians: it is the Laplace transform
`∫₀^∞ ρ(u) e^{-‖x‖² u} du` of the Lévy density `ρ` with location `0` and scale `2π²a²`
(`TauCeti.Probability.integral_levyPDFReal_mul_exp`). Exchanging the two integrals
(`TauCeti.integral_smul_eq_setIntegral_Ioi_integral_smul`) and transforming the Gaussians
(`fourier_gaussian_innerProductSpace`) leaves an Euler integral in the inverted variable
(`TauCeti.integral_rpow_mul_exp_neg_div_Ioi`).

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer (2014), Exercise 2.2.11, p. 118, and Exercise 2.4.6, p. 144.
* E. M. Stein and R. Shakarchi, *Fourier Analysis: An Introduction*, Princeton University Press
  (2003), Chapter 5, Lemma 2.4, p. 150 (the case `n = 1`).
-/

public section

noncomputable section

open MeasureTheory Module Real
open scoped FourierTransform RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Subordination.** The Lévy density of scale `2π²a²` times `e^{-r²u}` is integrable on
`(0, ∞)` with integral `e^{-2πar}`, for `r ≥ 0`. -/
private theorem integrableOn_and_integral_levyPDFReal_mul_exp_neg {a r : ℝ} (ha : 0 < a)
    (hr : 0 ≤ r) :
    IntegrableOn (fun u ↦ Probability.levyPDFReal 0 (2 * π ^ 2 * a ^ 2) u *
        exp (-r ^ 2 * u)) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi 0, Probability.levyPDFReal 0 (2 * π ^ 2 * a ^ 2) u *
        exp (-r ^ 2 * u) = exp (-(2 * π * a * r)) := by
  have hint := Probability.integrable_levyPDFReal_mul_exp (c := 2 * π ^ 2 * a ^ 2) 0
    (neg_nonpos.2 (sq_nonneg r))
  refine ⟨hint.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
      rw [Probability.levyPDFReal_of_le (not_lt.1 hu), zero_mul],
    Probability.integral_levyPDFReal_mul_exp (by positivity) 0 (neg_nonpos.2 (sq_nonneg r))]
  have hsq : -2 * (2 * π ^ 2 * a ^ 2) * -r ^ 2 = (2 * π * a * r) ^ 2 := by ring
  rw [zero_mul, zero_sub, hsq, sqrt_sq (by positivity)]

/-- The Euler integral left after transforming the Gaussians of the subordination. -/
private theorem integral_levyPDFReal_mul_rpow_mul_exp {a d : ℝ} (ha : 0 < a) (hd : -1 < d)
    (r : ℝ) :
    ∫ u in Set.Ioi 0, Probability.levyPDFReal 0 (2 * π ^ 2 * a ^ 2) u *
        ((π / u) ^ (d / 2) * exp (-π ^ 2 * r ^ 2 / u)) =
      Real.Gamma ((d + 1) / 2) / π ^ ((d + 1) / 2) * a / (a ^ 2 + r ^ 2) ^ ((d + 1) / 2) := by
  set A : ℝ := (d + 1) / 2
  have hA : 0 < A := by simp only [A]; linarith
  have hr : 0 < π ^ 2 * (a ^ 2 + r ^ 2) := by positivity
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ), Probability.levyPDFReal 0 (2 * π ^ 2 * a ^ 2) u *
      ((π / u) ^ (d / 2) * exp (-π ^ 2 * r ^ 2 / u)) =
      (π ^ A * a) * (u ^ (-(A + 1)) * exp (-(π ^ 2 * (a ^ 2 + r ^ 2) / u))) := by
    intro u (hu : 0 < u)
    have hsqrt : √(2 * π ^ 2 * a ^ 2 / (2 * π)) = √π * a := by
      rw [show 2 * π ^ 2 * a ^ 2 / (2 * π) = π * a ^ 2 by field_simp, sqrt_mul pi_pos.le,
        sqrt_sq ha.le]
    have hpi : √π * π ^ (d / 2) = π ^ A := by
      rw [sqrt_eq_rpow, ← rpow_add pi_pos]
      congr 1
      ring
    have hu' : u ^ (-(3 / 2 : ℝ)) / u ^ (d / 2) = u ^ (-(A + 1)) := by
      rw [← rpow_sub hu]
      congr 1
      ring
    have hexp : exp (-(2 * π ^ 2 * a ^ 2) / (2 * u)) * exp (-π ^ 2 * r ^ 2 / u) =
        exp (-(π ^ 2 * (a ^ 2 + r ^ 2) / u)) := by
      rw [← exp_add]
      congr 1
      field_simp
      ring
    rw [Probability.levyPDFReal_of_lt hu, sub_zero, hsqrt, div_rpow pi_pos.le hu.le,
      ← hpi, ← hu', ← hexp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_rpow_mul_exp_neg_div_Ioi hA hr, one_div, inv_rpow hr.le,
    mul_rpow (by positivity) (by positivity), show π ^ 2 = π * π by ring,
    mul_rpow pi_pos.le pi_pos.le]
  have : 0 < π ^ A := rpow_pos_of_pos pi_pos A
  field_simp

/-- **The Fourier transform of `e^{-2πa‖x‖}`.** On a finite-dimensional real inner product space
`V` of dimension `n`, for `a > 0`,
`𝓕(e^{-2πa‖·‖})(ξ) = Γ((n + 1) / 2) / π ^ ((n + 1) / 2) · a / (a ^ 2 + ‖ξ‖ ^ 2) ^ ((n + 1) / 2)`.
-/
theorem fourier_exp_neg_two_pi_mul_norm {a : ℝ} (ha : 0 < a) (ξ : V) :
    𝓕 (fun x : V ↦ (exp (-(2 * π * a * ‖x‖)) : ℂ)) ξ =
      ((Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) / π ^ (((finrank ℝ V : ℝ) + 1) / 2) * a /
        (a ^ 2 + ‖ξ‖ ^ 2) ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) := by
  set K : V → ℝ → ℝ := fun x u ↦
    Probability.levyPDFReal 0 (2 * π ^ 2 * a ^ 2) u * exp (-‖x‖ ^ 2 * u)
  have hsub (x : V) := integrableOn_and_integral_levyPDFReal_mul_exp_neg ha (norm_nonneg x)
  have hK : Measurable (Function.uncurry K) := by
    have := Probability.measurable_levyPDFReal 0 (2 * π ^ 2 * a ^ 2)
    fun_prop
  have hK₀ : ∀ x, ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ K x u := fun x u _ ↦
    mul_nonneg (Probability.levyPDFReal_nonneg _ _ _) (exp_pos _).le
  have hkf : Integrable (fun x : V ↦ exp (-(2 * π * a * ‖x‖)) • (𝐞 (-⟪x, ξ⟫) : ℂ)) := by
    refine (integrable_exp_neg_mul_norm volume (by positivity : 0 < 2 * π * a)).mono'
      (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [norm_smul, Circle.norm_coe, mul_one, norm_of_nonneg (exp_pos _).le]
  have hF := integral_smul_eq_setIntegral_Ioi_integral_smul hK hK₀
    (.of_forall fun x ↦ (hsub x).1) (.of_forall fun x ↦ (hsub x).2) hkf
  -- The inner integral is a Gaussian Fourier transform.
  have hinner : ∀ u ∈ Set.Ioi (0 : ℝ), ∫ x, K x u • (𝐞 (-⟪x, ξ⟫) : ℂ) =
      ((Probability.levyPDFReal 0 (2 * π ^ 2 * a ^ 2) u *
        ((π / u) ^ ((finrank ℝ V : ℝ) / 2) * exp (-π ^ 2 * ‖ξ‖ ^ 2 / u)) : ℝ) : ℂ) := by
    intro u (hu : 0 < u)
    have hg := fourier_gaussian_innerProductSpace (V := V) (b := (u : ℂ)) (by simpa using hu) ξ
    rw [Real.fourier_eq] at hg
    have hgauss : ∫ x, exp (-‖x‖ ^ 2 * u) • (𝐞 (-⟪x, ξ⟫) : ℂ) =
        ∫ v : V, 𝐞 (-⟪v, ξ⟫) • Complex.exp (-u * ‖v‖ ^ 2) :=
      integral_congr_ae (.of_forall fun x ↦ by
        simp only [Circle.smul_def, Complex.real_smul, Complex.ofReal_exp]
        push_cast
        ring_nf)
    have hK (x : V) : K x u • (𝐞 (-⟪x, ξ⟫) : ℂ) = Probability.levyPDFReal 0
        (2 * π ^ 2 * a ^ 2) u • (exp (-‖x‖ ^ 2 * u) • (𝐞 (-⟪x, ξ⟫) : ℂ)) := mul_smul _ _ _
    rw [integral_congr_ae (.of_forall hK), integral_smul, hgauss, hg, Complex.real_smul]
    push_cast [Complex.ofReal_cpow (div_pos pi_pos hu).le]
    -- the two sides differ only in the elaboration of the casts
    ring
  have hcoe : ∫ v, 𝐞 (-⟪v, ξ⟫) • ((exp (-(2 * π * a * ‖v‖)) : ℝ) : ℂ) =
      ∫ x : V, exp (-(2 * π * a * ‖x‖)) • (𝐞 (-⟪x, ξ⟫) : ℂ) :=
    integral_congr_ae (.of_forall fun x ↦ by
      simp only [Circle.smul_def, Complex.real_smul, smul_eq_mul, mul_comm])
  rw [Real.fourier_eq, hcoe, hF, setIntegral_congr_fun measurableSet_Ioi hinner,
    integral_complex_ofReal, integral_levyPDFReal_mul_rpow_mul_exp ha
      (by linarith [(finrank ℝ V).cast_nonneg' (α := ℝ)])]

/-- **The Fourier transform of `e^{-2π‖x‖}`.** On a finite-dimensional real inner product space
`V` of dimension `n`,
`𝓕(e^{-2π‖·‖})(ξ) = Γ((n + 1) / 2) π^{-(n + 1) / 2} (1 + ‖ξ‖ ^ 2)^{-(n + 1) / 2}`. -/
theorem fourier_exp_neg_two_pi_norm (ξ : V) :
    𝓕 (fun x : V ↦ (exp (-(2 * π * ‖x‖)) : ℂ)) ξ =
      ((Real.Gamma ((finrank ℝ V + 1) / 2) * π ^ (-((finrank ℝ V + 1 : ℝ) / 2)) *
        (1 + ‖ξ‖ ^ 2) ^ (-((finrank ℝ V + 1 : ℝ) / 2)) : ℝ) : ℂ) := by
  have h := fourier_exp_neg_two_pi_mul_norm (V := V) one_pos ξ
  simp only [mul_one, one_pow] at h
  rw [h, rpow_neg pi_pos.le, rpow_neg (by positivity)]
  simp only [div_eq_mul_inv]

/-- **The Fourier transform of the Poisson kernel.** For `t > 0`, the Euclidean Poisson kernel
`P_t` on `ℝⁿ` has Fourier transform `𝓕 P_t(ξ) = e^{-2πt‖ξ‖}`. -/
theorem fourier_euclideanPoissonKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x ↦ (euclideanPoissonKernel t x : ℂ)) ξ = exp (-(2 * π * t * ‖ξ‖)) := by
  set g : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (exp (-(2 * π * t * ‖x‖)) : ℂ)
  -- `P_t` is the Fourier transform of `g`, so its own transform is `g` by Fourier inversion.
  have hg : 𝓕 g = fun ξ ↦ (euclideanPoissonKernel t ξ : ℂ) := funext fun ξ ↦ by
    rw [fourier_exp_neg_two_pi_mul_norm ht, finrank_euclideanSpace_fin,
      euclideanPoissonKernel_def]
  have hgi : Integrable g := (integrable_exp_neg_mul_norm volume (by positivity)).ofReal
  have hPi : Integrable (𝓕 g) := hg ▸ (integrable_euclideanPoissonKernel t).ofReal
  have hgc : Continuous g := by fun_prop
  rw [← hg, ← neg_neg ξ, ← Real.fourierInv_eq_fourier_neg, hgc.fourierInv_fourier_eq hgi hPi]
  simp only [g, norm_neg]

/-- **The semigroup law of the Poisson kernel.** For `s, t > 0`, the Euclidean Poisson kernels on
`ℝⁿ` satisfy `P_s ⋆ P_t = P_{s+t}`, as an identity of functions. -/
theorem convolution_euclideanPoissonKernel {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    convolution (euclideanPoissonKernel s : EuclideanSpace ℝ (Fin n) → ℝ)
      (euclideanPoissonKernel t) (ContinuousLinearMap.mul ℝ ℝ) volume =
      euclideanPoissonKernel (s + t) := by
  set F := convolution (euclideanPoissonKernel s : EuclideanSpace ℝ (Fin n) → ℝ)
    (euclideanPoissonKernel t) (ContinuousLinearMap.mul ℝ ℝ) volume
  have hbdd : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖euclideanPoissonKernel t x‖) := by
    refine ⟨euclideanPoissonKernel t (0 : EuclideanSpace ℝ (Fin n)), ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [norm_of_nonneg (euclideanPoissonKernel_nonneg ht.le x)]
    exact euclideanPoissonKernel_le_of_norm_le ht.le (by simp)
  have hFc : Continuous F := hbdd.continuous_convolution_right_of_integrable _
    (integrable_euclideanPoissonKernel s) (continuous_euclideanPoissonKernel t)
  -- The coercion of `F` to `ℂ` is the convolution of the coerced kernels.
  have hcoe : (fun x ↦ (F x : ℂ)) = convolution (fun x ↦ (euclideanPoissonKernel s x : ℂ))
      (fun x ↦ (euclideanPoissonKernel t x : ℂ)) (ContinuousLinearMap.mul ℂ ℂ) volume :=
    funext fun x ↦ by
      simp only [F, convolution_def, ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul,
        integral_complex_ofReal]
  have hs' : Integrable fun x : EuclideanSpace ℝ (Fin n) ↦ (euclideanPoissonKernel s x : ℂ) :=
    (integrable_euclideanPoissonKernel s).ofReal
  have ht' : Integrable fun x : EuclideanSpace ℝ (Fin n) ↦ (euclideanPoissonKernel t x : ℂ) :=
    (integrable_euclideanPoissonKernel t).ofReal
  have hFi : Integrable fun x ↦ (F x : ℂ) :=
    hcoe ▸ hs'.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) ht'
  have hfour : 𝓕 (fun x ↦ (F x : ℂ)) = 𝓕 fun x ↦ (euclideanPoissonKernel (s + t) x : ℂ) :=
    funext fun ξ ↦ by
      rw [hcoe, Real.fourier_mul_convolution_eq hs' ht', fourier_euclideanPoissonKernel hs,
        fourier_euclideanPoissonKernel ht, fourier_euclideanPoissonKernel (add_pos hs ht),
        ← Complex.ofReal_mul, ← exp_add]
      congr 2
      ring
  have hae : F =ᵐ[volume] euclideanPoissonKernel (s + t) :=
    (hFi.ae_eq_of_fourier_eq (integrable_euclideanPoissonKernel (s + t)).ofReal hfour).mono
      fun x hx ↦ Complex.ofReal_injective hx
  exact (hFc.ae_eq_iff_eq volume (continuous_euclideanPoissonKernel _)).1 hae

end TauCeti
