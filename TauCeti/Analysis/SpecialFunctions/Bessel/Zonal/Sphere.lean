/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.VonMisesFisher.Normalizer
import TauCeti.Probability.Moments.ComplexMGF

/-!
# The zonal Bessel functions as sphere means

On a real inner product space `E` of finite dimension `n ≥ 1`, the zonal Bessel function
`Ω_n(λ, |a|)` (`TauCeti.besselZonal`) is the mean of the plane wave `e^{iλ⟨a, ξ⟩}` over the unit
sphere, against the uniform probability `Probability.uniformSphereMeasure E`
(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2, §9.3.2 (8)–(10),
p. 48). In dimension `0` the sphere is empty, so the integral is `0`, and so is `Ω_0`, because
`Γ(0) = 0` in Mathlib's totalized Gamma function; the identity therefore holds for every `n`.

## Main results

* `TauCeti.besselZonal_finrank_eq_integral_uniformSphereMeasure`: `Ω_n(λ, |a|)` is the mean of
  `e^{iλ⟨a, ξ⟩}` against the uniform sphere probability, for every complex `λ`.
* `TauCeti.besselZonal_eq_integral_sphere`: the same for `ℝⁿ`, against the surface measure
  divided by its total mass.
* `TauCeti.integral_toSphere_exp_inner`: the surface integral of `e^{iλ⟨a, ξ⟩}` over the unit
  sphere is `|S^{n-1}| Ω_n(λ, |a|)`.

## Implementation notes

Both sides are entire functions of `z = iλ`. On the real axis the mean of `exp (t ⟨a, ξ⟩)` is the
von Mises–Fisher normalizer
`TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_eq_regularizedHGFun`, and the moment
generating function of `⟨a, ξ⟩` extends to the complex plane by
`TauCeti.eqOn_complexMGF_of_eqOn_mgf`.

The proof is adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/MotionGroups/Spherical.lean` (`besselZonal_eq_integral_sphere`).
-/

public section

open Complex MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Integral over the sphere**: on a real inner product space `E` of dimension `n`,
`Ω_n(λ, |a|)` is the mean of `e^{iλ⟨a, ξ⟩}` against the uniform sphere probability, for every
complex `λ`. For `n ≥ 1` this is a probability mean; for `n = 0` both sides are `0` (the sphere
is empty, and `Γ(0) = 0` in Mathlib's totalized Gamma function). -/
theorem besselZonal_finrank_eq_integral_uniformSphereMeasure (lam : ℂ) (a : E) :
    besselZonal (Module.finrank ℝ E) lam ‖a‖ =
      ∫ ξ : Metric.sphere (0 : E) 1, cexp (I * lam * (⟪a, (ξ : E)⟫_ℝ : ℝ))
        ∂Probability.uniformSphereMeasure E := by
  set n := Module.finrank ℝ E
  set X : Metric.sphere (0 : E) 1 → ℝ := fun ξ ↦ ⟪a, (ξ : E)⟫_ℝ
  -- the entire function of `z` that agrees with the moment generating function of `X`
  set G : ℂ → ℂ := fun z ↦ Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} ((z * ‖a‖) ^ 2 / 4)
  have hG : AnalyticOnNhd ℂ G {z : ℂ | z.re ∈ univ} := fun z _ ↦
    analyticAt_const.mul ((analyticAt_regularizedHGFun_zero _).comp (by fun_prop))
  have hsub : univ ⊆ integrableExpSet X (Probability.uniformSphereMeasure E) := fun t _ ↦ by
    simpa only [X, integrableExpSet, mem_ofPred_eq, real_inner_smul_left] using
      Probability.integrable_exp_inner_uniformSphereMeasure (t • a)
  have hmgf : ∀ t ∈ (univ : Set ℝ), G t = mgf X (Probability.uniformSphereMeasure E) t := by
    intro t _
    have him := regularizedHGFun_zero_singleton_ofReal_im ((n : ℝ) / 2) (‖t • a‖ ^ 2 / 4)
    -- the hypergeometric value at a real point is real
    have hre : (((regularizedHGFun 0 {(((n : ℝ) / 2 : ℝ) : ℂ)} ((‖t • a‖ ^ 2 / 4 : ℝ) : ℂ)).re :
        ℝ) : ℂ) = regularizedHGFun 0 {(((n : ℝ) / 2 : ℝ) : ℂ)} ((‖t • a‖ ^ 2 / 4 : ℝ) : ℂ) := by
      conv_rhs => rw [← re_add_im (regularizedHGFun _ _ _), him, ofReal_zero, zero_mul, add_zero]
    have hnorm : ((‖t • a‖ ^ 2 / 4 : ℝ) : ℂ) = ((t : ℂ) * ‖a‖) ^ 2 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast
      ring
    simp only [mgf, X, ← real_inner_smul_left]
    rw [Probability.integral_exp_inner_uniformSphereMeasure_eq_regularizedHGFun, ofReal_mul,
      ← Gamma_ofReal, hre, hnorm]
    simp only [G, n]
    -- the real half-dimension `((finrank : ℝ) / 2 : ℂ)` is the complex `(finrank : ℂ) / 2`
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  have h := eqOn_complexMGF_of_eqOn_mgf isOpen_univ convex_univ hsub hG hmgf
    (x := I * lam) (mem_univ _)
  rw [complexMGF] at h
  refine Eq.trans ?_ h.symm
  rw [besselZonal_eq_gamma_mul_regularizedHGFun_mul_I]
  simp only [G]
  rw [mul_comm I lam, mul_right_comm lam I]

/-- **Integral over the sphere**: `Ω_n(λ, |a|)` is the mean of `e^{iλ⟨a, ξ⟩}` over the unit
sphere of `ℝⁿ`, for every complex `λ`: the surface integral divided by the total mass. For
`n = 0` both sides are `0` (the sphere is empty, and `Γ(0) = 0` in Mathlib's totalized Gamma
function). -/
theorem besselZonal_eq_integral_sphere {n : ℕ} (lam : ℂ) (a : EuclideanSpace ℝ (Fin n)) :
    besselZonal n lam ‖a‖ =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal⁻¹ *
        ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Complex.exp (I * lam * (⟪a, (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have h := besselZonal_finrank_eq_integral_uniformSphereMeasure lam a
  rw [finrank_euclideanSpace_fin] at h
  rw [h, Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    real_smul]

/-- **Plane waves over the sphere.** On a real inner product space `E` of dimension `n`, the
integral of `e^{iλ⟨a, ξ⟩}` over the unit sphere against the surface measure is
`|S^{n-1}| Ω_n(λ, |a|)`, for every complex `λ`. In dimension `0` both sides are `0`. -/
theorem integral_toSphere_exp_inner (lam : ℂ) (a : E) :
    ∫ ξ : Metric.sphere (0 : E) 1, cexp (I * lam * (⟪a, (ξ : E)⟫_ℝ : ℝ))
        ∂(volume : Measure E).toSphere =
      ((volume : Measure E).toSphere univ).toReal * besselZonal (Module.finrank ℝ E) lam ‖a‖ := by
  set σ := (volume : Measure E).toSphere
  rcases eq_or_ne (σ univ) 0 with h | h
  · rw [Measure.measure_univ_eq_zero.mp h, integral_zero_measure, FunLike.coe_zero, Pi.zero_apply,
      ENNReal.toReal_zero, ofReal_zero, zero_mul]
  rw [besselZonal_finrank_eq_integral_uniformSphereMeasure, Probability.uniformSphereMeasure_def,
    integral_smul_measure, ENNReal.toReal_inv, real_smul, ← mul_assoc, ← ofReal_mul,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h, measure_ne_top σ univ⟩), ofReal_one, one_mul]

end TauCeti
