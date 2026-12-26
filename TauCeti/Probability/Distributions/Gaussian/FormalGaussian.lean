/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.RingTheory.MvPolynomial.FormalGaussian.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Analysis.SpecialFunctions.Gaussian.QuadraticForm
import TauCeti.Probability.Distributions.Gaussian.Coordinate
import TauCeti.Probability.Distributions.Gaussian.Wick

/-!
# Gaussian integrals of polynomials and the formal Gaussian functional

The formal Gaussian functional `Matrix.formalGaussian C` is defined algebraically, by contraction of
pairs of variables. This file identifies it with integration against a Gaussian measure when the
covariance is real and positive semidefinite, and with a normalised Lebesgue integral when it is the
inverse of a positive definite matrix `M`:

`⟨P⟩ = (∫ P(v) exp (-vᵀ M v / 2) dv) / (∫ exp (-vᵀ M v / 2) dv)`, of covariance `M⁻¹`.

The comparison goes through Wick's formula, which both sides satisfy. It turns the Gaussian
integrals that occur in Laplace's method into finite algebraic expressions in the entries of `M⁻¹`
and the coefficients of `P`.

## Main results

* `Matrix.PosSemidef.integral_eval_multivariateGaussian`: the expectation of a polynomial under the
  centred Gaussian measure with covariance `S`.
* `Matrix.PosDef.formalGaussian_inv_eq_integral_div`: the normalised integral.
* `Matrix.PosDef.integral_eval_mul_cexp_neg_half_quadratic`: the integral itself, with the factor
  `(2π) ^ (N / 2) det M ^ (-1 / 2)`.

## References

* S. Garoufalidis, D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55 (2021),
  equations (13)–(14).
-/

public section

open Finset MeasureTheory MvPolynomial ProbabilityTheory TauCeti.Probability
open scoped Matrix

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

omit [DecidableEq ι] in
/-- A monomial as a product of variables, one factor for each unit of the exponents. -/
private theorem monomial_eq_prod_X (s : ι →₀ ℕ) :
    (monomial s 1 : MvPolynomial ι 𝕜) = ∏ a : (Σ i, Fin (s i)), X a.1 := by
  rw [Fintype.prod_sigma]
  simp [prod_univ_X_pow_eq_monomial]

/-- **The expectation of a polynomial** under the centred Gaussian measure with covariance `S` is
the value of the formal Gaussian functional of covariance `S`. The coefficients may be real or
complex, and `S` may be singular. -/
theorem PosSemidef.integral_eval_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (P : MvPolynomial ι 𝕜) :
    ∫ x, eval (fun i ↦ algebraMap ℝ 𝕜 (x i)) P ∂multivariateGaussian 0 S =
      (S.map (algebraMap ℝ 𝕜)).formalGaussian P := by
  have hmon (s : ι →₀ ℕ) (c : 𝕜) : (monomial s c : MvPolynomial ι 𝕜) = c • monomial s 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have heval (s : ι →₀ ℕ) (c : 𝕜) (x : EuclideanSpace ℝ ι) :
      eval (fun i ↦ algebraMap ℝ 𝕜 (x i)) (monomial s c) =
        c * algebraMap ℝ 𝕜 (∏ a : (Σ i, Fin (s i)), x a.1) := by
    rw [hmon, monomial_eq_prod_X, smul_eval, map_prod, map_prod]
    simp only [eval_X]
  have hint (P : MvPolynomial ι 𝕜) : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ eval (fun i ↦ algebraMap ℝ 𝕜 (x i)) P)
      (multivariateGaussian 0 S) := by
    induction P using MvPolynomial.induction_on' with
    | monomial s c =>
      simp only [heval]
      simpa using ((IsGaussian.integrable_prod_clm (multivariateGaussian 0 S) univ
        (fun a : (Σ i, Fin (s i)) ↦ (EuclideanSpace.proj a.1 : EuclideanSpace ℝ ι →L[ℝ] ℝ))
        0).ofReal (𝕜 := 𝕜)).const_mul c
    | add P Q hP hQ => exact (hP.add hQ).congr (.of_forall fun x ↦ by simp)
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    have hsymm : (S.map (algebraMap ℝ 𝕜)).IsSymm := hS.isHermitian.isSymm.map _
    have h := integral_prod_multivariateGaussian_eq_sum_perfectMatching hS
      (fun a : (Σ i, Fin (s i)) ↦ a.1)
    simp only [heval, RCLike.algebraMap_eq_ofReal]
    rw [integral_const_mul, integral_ofReal, h, hmon, map_smul, monomial_eq_prod_X,
      hsymm.formalGaussian_prod_X, smul_eq_mul]
    push_cast
    congr 1
    refine sum_congr rfl fun D _ ↦ prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.inductionOn with
    | _ a b => simp
  | add P Q hP hQ => simp only [map_add, ← hP, ← hQ, integral_add (hint P) (hint Q)]

/-- **The formal Gaussian functional as a normalised integral.** For positive definite `M`, the
value of the functional of covariance `M⁻¹` on a complex polynomial `P` is the integral of
`P(v) exp (-vᵀ M v / 2)` divided by the integral of `exp (-vᵀ M v / 2)`. -/
theorem PosDef.formalGaussian_inv_eq_integral_div {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (P : MvPolynomial ι ℂ) :
    (M⁻¹.map ((↑) : ℝ → ℂ)).formalGaussian P =
      (∫ v : ι → ℝ, eval (fun i ↦ (v i : ℂ)) P *
          Complex.exp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2)) /
        ∫ v : ι → ℝ, Complex.exp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2) := by
  -- Up to a constant, the integral is an expectation. The case `P = 1` determines the constant.
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ P : MvPolynomial ι ℂ,
      (M⁻¹.map ((↑) : ℝ → ℂ)).formalGaussian P = c * ∫ v : ι → ℝ, eval (fun i ↦ (v i : ℂ)) P *
        Complex.exp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2) := by
    refine ⟨(((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * M⁻¹.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ),
      fun P ↦ ?_⟩
    have h1 := hM.inv.posSemidef.integral_eval_multivariateGaussian P
    simp only [Complex.coe_algebraMap] at h1
    have h2 : ∫ x, eval (fun i ↦ (x i : ℂ)) P ∂multivariateGaussian 0 M⁻¹ =
        ∫ v, eval (fun i ↦ (v i : ℂ)) P ∂gaussianLaw 0 M⁻¹ := by
      have hP : Continuous fun v : ι → ℝ ↦ eval (fun i ↦ (v i : ℂ)) P :=
        (MvPolynomial.continuous_eval P).comp (by fun_prop)
      rw [gaussianLaw_def, integral_map (by fun_prop) hP.aestronglyMeasurable, WithLp.toLp_zero]
    have hdet : 0 < M⁻¹.det := hM.inv.det_pos
    rw [← h1, h2, gaussianLaw_eq_withDensity 0 hM.inv,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [sub_zero, nonsing_inv_nonsing_inv M hM.det_pos.ne'.isUnit]
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    push_cast
    ring
  have h1 := hc 1
  simp only [formalGaussian_one, map_one, one_mul] at h1
  rw [hc P, eq_div_iff (right_ne_zero_of_mul_eq_one h1.symm), mul_right_comm, ← h1, one_mul]

/-- **Gaussian integrals of polynomials.** For positive definite `M` of size `N`,
`∫ P(v) exp (-vᵀ M v / 2) dv = (2π) ^ (N / 2) det M ^ (-1 / 2) ⟨P⟩`, with the formal Gaussian
functional of covariance `M⁻¹`. -/
theorem PosDef.integral_eval_mul_cexp_neg_half_quadratic {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (P : MvPolynomial ι ℂ) :
    ∫ v : ι → ℝ, eval (fun i ↦ (v i : ℂ)) P * Complex.exp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2) =
      (((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * M.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (M⁻¹.map ((↑) : ℝ → ℂ)).formalGaussian P := by
  have h : ∫ v : ι → ℝ, Complex.exp (-((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) / 2) =
      (((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * M.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    simpa using hM.integral_cexp_neg_half_quadratic 0
  have hdet := hM.det_pos
  have h0 : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * M.det ^ (-(1 / 2 : ℝ)) ≠ 0 := by
    positivity
  rw [hM.formalGaussian_inv_eq_integral_div, h, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0)]

end Matrix
