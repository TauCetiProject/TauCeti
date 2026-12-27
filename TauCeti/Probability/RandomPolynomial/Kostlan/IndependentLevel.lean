/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.RandomPolynomial.Kostlan
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Wishart.AbsDet
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Pi
import TauCeti.Statistics.Bayes.LinearGaussian.Evidence

/-!
# Kostlan systems at an independent Gaussian level

Let `X₁, …, Xₘ` be independent Kostlan polynomials in `m` variables, of degrees `d₁, …, dₘ`:
`Xᵢ t = ∑ⱼ aᵢⱼ tʲ` over the multi-indices `|j| ≤ dᵢ`, with independent centred Gaussian
coefficients of variance `TauCeti.kostlanWeight j`. The constant coefficients `aᵢ₀` have variance
`1` and are independent of the others. So the common zeros of the system are the solutions of
`F t = ξ`, where `F` is the nonconstant part of the system, `ξ = -(aᵢ₀)ᵢ` is a standard Gaussian
vector, and `F` and `ξ` are independent. No condition on the critical points of the system is needed
to count such solutions by a Kac–Rice formula, whose integrand at `t` is `E[|det DF(t)| p(F t)]`
with `p` the density of `ξ`.

This file proves that reduction and computes the integrand. Weighting the law of the coefficients of
`Xᵢ` by the density of `-aᵢ₀` at `Fᵢ t` is Bayes' formula for one real observation
(`Matrix.PosSemidef.withDensity_gaussianPDF_inner_multivariateGaussian`). It gives the factor
`(2π qᵢ)^(-1/2)`, `qᵢ = (1 + ‖t‖²)^(dᵢ)`, times a Gaussian law under which `∇Fᵢ t` has covariance
`qᵢ dᵢ M(t)`, with `M(t) = TauCeti.fubiniStudyMetric t`. The rows of `DF(t)` therefore have
proportional covariance matrices, and the mean absolute determinant of a Gaussian matrix gives

`E[|det DF(t)| p(F t)] = π^(-(m+1)/2) Γ((m+1)/2) √(d₁ ⋯ dₘ) (1 + ‖t‖²)^(-(m+1)/2)`.

The degrees may be zero, in which case both sides vanish, and so may the number of variables.

## Main definitions

* `EuclideanSpace.kostlanNonconstantPart t x`: the value at `t` of the system of polynomials without
  constant term whose coefficients are `x`.

## Main results

* `TauCeti.forall_sum_mul_monomial_eq_zero_iff`: the common zeros of a system of polynomials are the
  points where its nonconstant part is minus the vector of constant coefficients.
* `TauCeti.hasLaw_nonconstantCoeff_kostlan`, `TauCeti.hasLaw_neg_constantCoeff_kostlan` and
  `TauCeti.indepFun_nonconstantCoeff_neg_constantCoeff_kostlan`: the laws of the nonconstant
  coefficients and of the level, and their independence.
* `TauCeti.lintegral_abs_det_fderiv_mul_multivariateGaussianPDF_kostlan`: the value of the Kac–Rice
  integrand.

## References

* M. Shub and S. Smale, *Complexity of Bezout's theorem II: volumes and probabilities*, in
  Computational Algebraic Geometry, Progr. Math. 109, Birkhäuser, 1993, 267–285.
* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer.
  Math. Soc. 32 (1995), §7.2.
* J.-M. Azaïs and M. Wschebor, *On the roots of a random system of equations. The theorem of
  Shub and Smale and some extensions*, Found. Comput. Math. 5 (2005), Theorem 3 and §5.1.
-/

public section

noncomputable section

open EuclideanSpace Matrix MeasureTheory ProbabilityTheory Real TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {m : ℕ} {d : Fin m → ℕ}

/-- The value at `t` of the system of `m` polynomials in `m` variables without constant term whose
`i`-th member has degree at most `d i` and coefficients `x i j`, `j ≠ 0`. -/
def _root_.EuclideanSpace.kostlanNonconstantPart (t : EuclideanSpace ℝ (Fin m))
    (x : (i : Fin m) → EuclideanSpace ℝ {j : MultiIndex m (d i) // j ≠ 0}) :
    EuclideanSpace ℝ (Fin m) :=
  toLp 2 fun i ↦ ∑ j, x i j * j.val.monomial t

@[simp]
theorem _root_.EuclideanSpace.kostlanNonconstantPart_apply (t : EuclideanSpace ℝ (Fin m))
    (x : (i : Fin m) → EuclideanSpace ℝ {j : MultiIndex m (d i) // j ≠ 0}) (i : Fin m) :
    kostlanNonconstantPart t x i = ∑ j, x i j * j.val.monomial t := (rfl)

/-- The polynomials with coefficients `a i` all vanish at `t` if and only if the nonconstant part
of the system takes the value `-(a i 0)ᵢ` at `t`. -/
theorem forall_sum_mul_monomial_eq_zero_iff
    (a : (i : Fin m) → EuclideanSpace ℝ (MultiIndex m (d i))) (t : EuclideanSpace ℝ (Fin m)) :
    (∀ i, ∑ j, a i j * j.monomial t = 0) ↔
      kostlanNonconstantPart t (fun i ↦ toLp 2 fun j ↦ a i j.val) = toLp 2 fun i ↦ -a i 0 := by
  simp only [PiLp.ext_iff, kostlanNonconstantPart_apply]
  refine forall_congr' fun i ↦ ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, eq_neg_iff_add_eq_zero, add_comm]
  simp

/-- The nonconstant part is jointly measurable in the point and the coefficients. -/
@[fun_prop]
theorem measurable_uncurry_kostlanNonconstantPart :
    Measurable (Function.uncurry (kostlanNonconstantPart (d := d))) := by
  unfold kostlanNonconstantPart Function.uncurry
  have h (i) (j : {j : MultiIndex m (d i) // j ≠ 0}) : Continuous j.val.monomial :=
    j.val.differentiable_monomial.continuous
  fun_prop

/-- The nonconstant part is differentiable in the point. -/
theorem differentiable_kostlanNonconstantPart
    (x : (i : Fin m) → EuclideanSpace ℝ {j : MultiIndex m (d i) // j ≠ 0}) :
    Differentiable ℝ fun t ↦ kostlanNonconstantPart t x := by
  simp only [differentiable_euclidean, kostlanNonconstantPart_apply]
  fun_prop

/-- The matrix of partial derivatives of the nonconstant monomials. -/
private def gradMatrix (k : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) {j : MultiIndex m k // j ≠ 0} ℝ :=
  of fun l j ↦ fderiv ℝ j.val.monomial t (EuclideanSpace.single l 1)

/-- The rows of the derivative matrix depend measurably on the coefficients. -/
private theorem measurable_gradMatrix (t : EuclideanSpace ℝ (Fin m)) :
    Measurable fun (x : (i : Fin m) → EuclideanSpace ℝ {j : MultiIndex m (d i) // j ≠ 0}) i ↦
      (gradMatrix (d i) t).toEuclideanLin (x i) :=
  Measurable.of_eval fun i ↦
    (LinearMap.continuous_of_finiteDimensional (gradMatrix (d i) t).toEuclideanLin).measurable.comp
      (measurable_pi_apply i)

/-- The determinant of the derivative of the nonconstant part is that of the matrix whose rows are
the gradients of the polynomials. -/
private theorem det_fderiv_kostlanNonconstantPart (t : EuclideanSpace ℝ (Fin m))
    (x : (i : Fin m) → EuclideanSpace ℝ {j : MultiIndex m (d i) // j ≠ 0}) :
    (fderiv ℝ (fun s ↦ kostlanNonconstantPart s x) t).det =
      (of fun i l ↦ (gradMatrix (d i) t).toEuclideanLin (x i) l).det := by
  rw [← det_derivMatrix]
  congr 1
  ext i l
  rw [of_apply, derivMatrix_apply,
    ← DifferentiableAt.fderiv_piLp_apply (differentiable_kostlanNonconstantPart x t)]
  simp only [kostlanNonconstantPart_apply]
  rw [fderiv_fun_sum fun j _ ↦ by fun_prop]
  simp only [fderiv_const_mul (MultiIndex.differentiable_monomial _ t)]
  simp [gradMatrix, toLpLin_apply, mulVec, dotProduct, mul_comm]

/-- The variance of the nonconstant part of a Kostlan polynomial is `(1 + ‖t‖²)^k - 1`. -/
private theorem dotProduct_mulVec_monomial (k : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    (fun j : {j : MultiIndex m k // j ≠ 0} ↦ j.val.monomial t) ⬝ᵥ
        (diagonal fun j : {j : MultiIndex m k // j ≠ 0} ↦ kostlanWeight j.val) *ᵥ
          (fun j ↦ j.val.monomial t) = (1 + ‖t‖ ^ 2) ^ k - 1 := by
  have h := sum_kostlanWeight_mul_monomial_mul_monomial (d := k) t t
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, real_inner_self_eq_norm_sq] at h
  simp only [kostlanWeight_zero, MultiIndex.monomial_zero, Pi.one_apply, mul_one] at h
  rw [← h, add_sub_cancel_left]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The covariance matrix of the gradient of a Kostlan polynomial, conditioned on the value being
`0`, is a multiple of the Fubini–Study metric. -/
private theorem gradMatrix_mul_sub_mul_transpose (k : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    let C := diagonal fun j : {j : MultiIndex m k // j ≠ 0} ↦ kostlanWeight j.val
    let v := C *ᵥ fun j ↦ j.val.monomial t
    gradMatrix k t * (C - ((1 + ‖t‖ ^ 2) ^ k)⁻¹ • vecMulVec v v) * (gradMatrix k t)ᵀ =
      ((1 + ‖t‖ ^ 2) ^ k * k) • fubiniStudyMetric t := by
  intro C v
  have hv (l : Fin m) : (gradMatrix k t *ᵥ v) l = ∑ j : MultiIndex m k,
      kostlanWeight j * j.monomial t * fderiv ℝ j.monomial t (EuclideanSpace.single l 1) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ 0]
    simp only [v, C, gradMatrix, mulVec, dotProduct, of_apply, mulVec_diagonal]
    simp [mul_comm]
  have hC (l l' : Fin m) : (gradMatrix k t * C * (gradMatrix k t)ᵀ) l l' = ∑ j : MultiIndex m k,
      kostlanWeight j * fderiv ℝ j.monomial t (EuclideanSpace.single l 1) *
        fderiv ℝ j.monomial t (EuclideanSpace.single l' 1) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, Matrix.mul_apply]
    simp only [C, mul_diagonal, gradMatrix, of_apply, transpose_apply]
    simp [mul_comm]
  have hmat : gradMatrix k t * (C - ((1 + ‖t‖ ^ 2) ^ k)⁻¹ • vecMulVec v v) * (gradMatrix k t)ᵀ =
      gradMatrix k t * C * (gradMatrix k t)ᵀ -
        ((1 + ‖t‖ ^ 2) ^ k)⁻¹ • vecMulVec (gradMatrix k t *ᵥ v) (gradMatrix k t *ᵥ v) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
      vecMulVec_mul, vecMul_transpose]
  ext l l'
  have hcov := sum_kostlanWeight_mul_fderiv_mul_fderiv_sub_div (d := k) t l l'
  simp only [← hC, ← hv, sum_kostlanWeight_mul_monomial_mul_monomial,
    real_inner_self_eq_norm_sq] at hcov
  simp only [hmat, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ← hcov]
  ring

/-- The law of the gradient of one polynomial, weighted by the density of its constant coefficient
at minus the nonconstant part: a multiple of a Gaussian law with covariance matrix the Fubini–Study
metric, rescaled by `√(qₖ k)` with `qₖ = (1 + ‖t‖²)^k`. -/
private theorem map_withDensity_gradMatrix (k : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    ((multivariateGaussian 0 (diagonal fun j : {j : MultiIndex m k // j ≠ 0} ↦
        kostlanWeight j.val)).withDensity
        fun x ↦ gaussianPDF 0 1 (∑ j, x j * j.val.monomial t)).map (gradMatrix k t).toEuclideanLin =
      ENNReal.ofReal (√(2 * π * (1 + ‖t‖ ^ 2) ^ k))⁻¹ •
        (multivariateGaussian 0 (fubiniStudyMetric t)).map
          fun z ↦ √((1 + ‖t‖ ^ 2) ^ k * k) • z := by
  set C := diagonal fun j : {j : MultiIndex m k // j ≠ 0} ↦ kostlanWeight j.val
  set e : EuclideanSpace ℝ {j : MultiIndex m k // j ≠ 0} := toLp 2 fun j ↦ j.val.monomial t
  have hC : C.PosSemidef := PosSemidef.diagonal fun j ↦ (kostlanWeight_pos j.val).le
  have hq : 1 ≤ (1 + ‖t‖ ^ 2) ^ k := one_le_pow₀ (by simp)
  have he : e ⬝ᵥ C *ᵥ e = (1 + ‖t‖ ^ 2) ^ k - 1 := dotProduct_mulVec_monomial k t
  have hdens : (fun x : EuclideanSpace ℝ {j : MultiIndex m k // j ≠ 0} ↦
      gaussianPDF 0 1 (∑ j, x j * j.val.monomial t)) = fun x ↦ gaussianPDF ⟪e, x⟫ 1 0 := by
    funext x
    rw [gaussianPDF, gaussianPDF, gaussianPDFReal_comm]
    simp [e, PiLp.inner_apply]
  have h := hC.withDensity_gaussianPDF_inner_multivariateGaussian 0 e one_ne_zero 0
  have hmap := map_affine_multivariateGaussian 0
    (S := C - ((1 + ‖t‖ ^ 2) ^ k)⁻¹ • vecMulVec (C *ᵥ e) (C *ᵥ e)) ?_ (gradMatrix k t) 0
  · have hscale := map_add_smul_multivariateGaussian 0 (fubiniStudyMetric t) 0
      √((1 + ‖t‖ ^ 2) ^ k * k)
    simp only [zero_add, smul_zero, sq_sqrt (show 0 ≤ (1 + ‖t‖ ^ 2) ^ k * k by positivity)]
      at hscale
    simp only [map_zero, add_zero] at hmap
    rw [hdens, h, he]
    simp only [inner_zero_right, sub_zero, zero_div, zero_smul, add_zero, NNReal.coe_one,
      add_sub_cancel]
    rw [Measure.map_smul _ (LinearMap.continuous_of_finiteDimensional _).aemeasurable, hmap,
      gradMatrix_mul_sub_mul_transpose, hscale]
    congr 1
    simp [gaussianPDF, gaussianPDFReal, hq]
  · have h1 := hC.sub_inv_smul_vecMulVec_mulVec e zero_le_one
    rwa [he, add_sub_cancel] at h1

/-- The mean absolute determinant of the derivative matrix under the weighted law of the
coefficients: its `i`-th row is `√(qᵢ dᵢ)`, `qᵢ = (1 + ‖t‖²)^(dᵢ)`, times a Gaussian vector with
covariance matrix the Fubini–Study metric. -/
private theorem lintegral_abs_det_smul_fubiniStudyMetric (d : Fin m → ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    ∫⁻ z, ENNReal.ofReal |(of fun i l ↦ z i l).det|
        ∂((Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 (fubiniStudyMetric t)).map
          fun z i ↦ √((1 + ‖t‖ ^ 2) ^ d i * d i) • z i) =
      ENNReal.ofReal ((∏ i, √((1 + ‖t‖ ^ 2) ^ d i * d i)) *
        (√(2 ^ m * ((1 + ‖t‖ ^ 2) ^ (m + 1))⁻¹) * Gamma (((m : ℝ) + 1) / 2) / √π)) := by
  have hp : 0 ≤ ∏ i, √((1 + ‖t‖ ^ 2) ^ d i * d i) := Finset.prod_nonneg fun i _ ↦ sqrt_nonneg _
  have h := lintegral_abs_det_gaussian
    (P := Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 (fubiniStudyMetric t))
    (X := fun i z ↦ z i) (posDef_fubiniStudyMetric t).posSemidef
    (fun i ↦ (measurePreserving_eval (fun _ ↦ multivariateGaussian 0 _) i).hasLaw)
    (iIndepFun_pi (X := fun _ z ↦ z) fun _ ↦ aemeasurable_id)
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hdet (z : Fin m → EuclideanSpace ℝ (Fin m)) :
      (of fun i l ↦ √((1 + ‖t‖ ^ 2) ^ d i * d i) * z i l).det =
        (∏ i, √((1 + ‖t‖ ^ 2) ^ d i * d i)) * (of fun i l ↦ z i l).det :=
    det_mul_column _ (of fun i l ↦ z i l)
  simp only [hdet, abs_mul, abs_of_nonneg hp, ENNReal.ofReal_mul hp]
  rw [lintegral_const_mul _ (by fun_prop), h, det_fubiniStudyMetric, Fintype.card_fin]

/-- The product of the constants that arise in the computation of the Kac–Rice integrand. -/
private theorem prod_inv_sqrt_mul_eq (d : Fin m → ℕ) {q : ℝ} (hq : 0 < q) (G : ℝ) :
    (∏ i, (√(2 * π * q ^ d i))⁻¹) * ((∏ i, √(q ^ d i * d i)) *
        (√(2 ^ m * (q ^ (m + 1))⁻¹) * G / √π)) =
      π ^ (-((m : ℝ) + 1) / 2) * G * √(∏ i, (d i : ℝ)) * q ^ (-((m : ℝ) + 1) / 2) := by
  have h1 (i) : (√(2 * π * q ^ d i))⁻¹ * √(q ^ d i * d i) = (√(2 * π))⁻¹ * √(d i : ℝ) := by
    rw [sqrt_mul (by positivity), sqrt_mul (pow_nonneg hq.le _)]
    field_simp
  have h2 {x : ℝ} (hx : 0 < x) : x ^ (-((m : ℝ) + 1) / 2) = (√x ^ (m + 1))⁻¹ := by
    rw [← inv_pow, inv_sqrt_pow_eq_rpow hx.le, Nat.cast_add_one]
  have hprod : (∏ i, (√(2 * π * q ^ d i))⁻¹) * ∏ i, √(q ^ d i * d i) =
      (√(2 * π))⁻¹ ^ m * √(∏ i, (d i : ℝ)) := by
    rw [← Finset.prod_mul_distrib, sqrt_prod _ fun i _ ↦ by positivity]
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet : √(2 ^ m * (q ^ (m + 1))⁻¹) = √2 ^ m * (√q ^ (m + 1))⁻¹ := by
    rw [sqrt_mul (by positivity), sqrt_inv, sqrt_pow zero_le_two, sqrt_pow hq.le]
  rw [← mul_assoc, hprod, hdet, h2 pi_pos, h2 hq, sqrt_mul zero_le_two π]
  simp only [mul_inv, mul_pow, inv_pow, pow_succ]
  field_simp

/-- The law of the derivative matrix, weighted by the density of the level at the value. -/
private theorem map_withDensity_kostlanNonconstantPart (d : Fin m → ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    ((Measure.pi fun i ↦ multivariateGaussian 0
        (diagonal fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦ kostlanWeight j.val)).withDensity
        fun x ↦ multivariateGaussianPDF 0 1 (kostlanNonconstantPart t x)).map
          (fun x i ↦ (gradMatrix (d i) t).toEuclideanLin (x i)) =
      ENNReal.ofReal (∏ i, (√(2 * π * (1 + ‖t‖ ^ 2) ^ d i))⁻¹) •
        (Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 (fubiniStudyMetric t)).map
          fun z i ↦ √((1 + ‖t‖ ^ 2) ^ d i * d i) • z i := by
  simp only [EuclideanSpace.multivariateGaussianPDF_zero_one_eq_prod, kostlanNonconstantPart_apply]
  have (i : Fin m) : SigmaFinite ((multivariateGaussian 0
      (diagonal fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦ kostlanWeight j.val)).withDensity
        fun x ↦ gaussianPDF 0 1 (∑ j, x j * j.val.monomial t)) :=
    SigmaFinite.withDensity_ofReal _
  rw [← pi_withDensity (fun i ↦ multivariateGaussian 0
      (diagonal fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦ kostlanWeight j.val))
      (f := fun i x ↦ gaussianPDF 0 1 (∑ j, x j * j.val.monomial t)) fun i ↦ by fun_prop]
  have (i : Fin m) : SigmaFinite (((multivariateGaussian 0
      (diagonal fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦ kostlanWeight j.val)).withDensity
        fun x ↦ gaussianPDF 0 1 (∑ j, x j * j.val.monomial t)).map
          (gradMatrix (d i) t).toEuclideanLin) := by
    rw [map_withDensity_gradMatrix]
    have := Measure.smul_finite ((multivariateGaussian 0 (fubiniStudyMetric t)).map
      fun z ↦ √((1 + ‖t‖ ^ 2) ^ d i * d i) • z)
        (ENNReal.ofReal_ne_top (r := (√(2 * π * (1 + ‖t‖ ^ 2) ^ d i))⁻¹))
    infer_instance
  rw [Measure.pi_map_pi fun i ↦ (LinearMap.continuous_of_finiteDimensional _).aemeasurable]
  simp_rw [map_withDensity_gradMatrix]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
  rw [Measure.pi_map_pi fun i ↦ by fun_prop]
  simp only [ENNReal.ofReal, ← ENNReal.ofNNReal_finsetProd, Measure.coe_nnreal_smul]
  exact Measure.pi_smul _ _

/-- The Kac–Rice integrand, as an integral over the law of the nonconstant coefficients. -/
private theorem lintegral_abs_det_fderiv_kostlanNonconstantPart (d : Fin m → ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    ∫⁻ x, ENNReal.ofReal |(fderiv ℝ (fun s ↦ kostlanNonconstantPart s x) t).det| *
        multivariateGaussianPDF 0 1 (kostlanNonconstantPart t x)
      ∂(Measure.pi fun i ↦ multivariateGaussian 0
        (diagonal fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦ kostlanWeight j.val)) =
      ENNReal.ofReal (π ^ (-((m : ℝ) + 1) / 2) * Gamma (((m : ℝ) + 1) / 2) *
        √(∏ i, (d i : ℝ)) * (1 + ‖t‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) := by
  have hlin := measurable_gradMatrix (d := d) t
  simp_rw [det_fderiv_kostlanNonconstantPart, mul_comm (ENNReal.ofReal _)]
  have h := lintegral_withDensity_eq_lintegral_mul (Measure.pi fun i ↦ multivariateGaussian 0
      (diagonal fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦ kostlanWeight j.val))
    (f := fun x ↦ multivariateGaussianPDF 0 1 (kostlanNonconstantPart t x)) (by fun_prop)
    (g := fun x ↦ ENNReal.ofReal |(of fun i l ↦ (gradMatrix (d i) t).toEuclideanLin (x i) l).det|)
    (by fun_prop)
  simp only [Pi.mul_apply] at h
  -- Change variables to the rows of the derivative matrix.
  have hmap := lintegral_map (μ := (Measure.pi fun i ↦ multivariateGaussian 0
      (diagonal fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦ kostlanWeight j.val)).withDensity
        fun x ↦ multivariateGaussianPDF 0 1 (kostlanNonconstantPart t x))
    (f := fun z : Fin m → EuclideanSpace ℝ (Fin m) ↦ ENNReal.ofReal |(of fun i l ↦ z i l).det|)
    (by fun_prop) hlin
  rw [map_withDensity_kostlanNonconstantPart, lintegral_smul_measure, smul_eq_mul,
    lintegral_abs_det_smul_fubiniStudyMetric] at hmap
  rw [← h, ← hmap, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ by positivity)]
  -- What remains is an identity between the real constants.
  rw [prod_inv_sqrt_mul_eq d (by positivity : 0 < 1 + ‖t‖ ^ 2)]

section RandomCoefficients

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {a : (i : Fin m) → Ω → EuclideanSpace ℝ (MultiIndex m (d i))}

/-- The coefficients of one Kostlan polynomial are independent, with their weights as variances. -/
private theorem hasLaw_coeff {k : ℕ} {b : Ω → EuclideanSpace ℝ (MultiIndex m k)}
    (hb : HasLaw b (multivariateGaussian 0 (diagonal kostlanWeight)) P) :
    iIndepFun (fun j ω ↦ b ω j) P ∧
      ∀ j, HasLaw (fun ω ↦ b ω j) (gaussianReal 0 (kostlanWeight j).toNNReal) P := by
  have h : diagonal (kostlanWeight (m := m) (d := k)) =
      diagonal fun j ↦ ((kostlanWeight j).toNNReal : ℝ) := by
    simp only [coe_toNNReal _ (kostlanWeight_pos _).le]
  rw [h] at hb
  simpa using hasLaw_multivariateGaussian_diagonal_iff.1 hb

/-- The nonconstant coefficients of a system of independent Kostlan polynomials are independent
centred Gaussian vectors, with the Kostlan weights as variances. -/
theorem hasLaw_nonconstantCoeff_kostlan
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian 0 (diagonal kostlanWeight)) P)
    (hind : iIndepFun a P) :
    HasLaw (fun ω i ↦
        (toLp 2 fun j ↦ a i ω j.val : EuclideanSpace ℝ {j : MultiIndex m (d i) // j ≠ 0}))
      (Measure.pi fun i ↦ multivariateGaussian 0
        (diagonal fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦ kostlanWeight j.val)) P := by
  refine (hind.comp (fun i x ↦ toLp 2 fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦ x j.val)
    fun i ↦ by fun_prop).hasLaw_pi fun i ↦ ?_
  have h := (ha i).comp_multivariateGaussian (PosSemidef.diagonal fun j ↦ (kostlanWeight_pos j).le)
    (Subtype.val : {j : MultiIndex m (d i) // j ≠ 0} → _)
  rw [submatrix_diagonal _ _ Subtype.val_injective] at h
  simpa only [PiLp.zero_apply, ← Pi.zero_def, WithLp.toLp_zero, Function.comp_def] using h

/-- For independent Kostlan polynomials, minus the vector of constant coefficients is standard
Gaussian: it has density `multivariateGaussianPDF 0 1`. -/
theorem hasLaw_neg_constantCoeff_kostlan
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian 0 (diagonal kostlanWeight)) P)
    (hind : iIndepFun a P) :
    HasLaw (fun ω ↦ (toLp 2 fun i ↦ -a i ω 0 : EuclideanSpace ℝ (Fin m)))
      (volume.withDensity (multivariateGaussianPDF 0 1)) P := by
  rw [← multivariateGaussian_eq_withDensity PosDef.one, ← diagonal_one]
  have h := hasLaw_multivariateGaussian_diagonal_iff (P := P) (m := 0) (v := fun _ : Fin m ↦ 1)
    (X := fun ω ↦ toLp 2 fun i ↦ -a i ω 0)
  simp only [NNReal.coe_one] at h
  refine h.2 ⟨hind.comp (fun i x ↦ -x 0) fun i ↦ by fun_prop, fun i ↦ ?_⟩
  simpa [Pi.neg_def] using gaussianReal_neg ((hasLaw_coeff (ha i)).2 0)

/-- For independent Kostlan polynomials, the nonconstant coefficients are independent of the
constant ones. -/
theorem indepFun_nonconstantCoeff_neg_constantCoeff_kostlan
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian 0 (diagonal kostlanWeight)) P)
    (hind : iIndepFun a P) :
    IndepFun (fun ω i ↦
        (toLp 2 fun j ↦ a i ω j.val : EuclideanSpace ℝ {j : MultiIndex m (d i) // j ≠ 0}))
      (fun ω ↦ (toLp 2 fun i ↦ -a i ω 0 : EuclideanSpace ℝ (Fin m))) P := by
  have h i : IndepFun (fun ω (j : {j : MultiIndex m (d i) // j ≠ 0}) ↦ a i ω j.val)
      (fun ω ↦ a i ω 0) P :=
    (hasLaw_coeff (ha i)).1.indepFun_compl_singleton
      (fun j ↦ ((hasLaw_coeff (ha i)).2 j).aemeasurable) 0
  exact (iIndepFun.indepFun_pi_of_indepFun
    (fun i ↦ AEMeasurable.of_eval fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦
      ((hasLaw_coeff (ha i)).2 j.val).aemeasurable)
    (fun i ↦ ((hasLaw_coeff (ha i)).2 0).aemeasurable)
    (hind.comp (fun i x ↦ (fun j : {j : MultiIndex m (d i) // j ≠ 0} ↦ x j.val, x 0))
      fun i ↦ by fun_prop) h).comp
    (φ := fun x i ↦ toLp 2 (x i)) (ψ := fun y ↦ toLp 2 fun i ↦ -y i) (by fun_prop) (by fun_prop)

/-- **The Kac–Rice integrand of a Kostlan system at its independent level.** Let `F` be the
nonconstant part of a system of `m` independent Kostlan polynomials in `m` variables, of degrees
`d i`, and `p` the density of the standard Gaussian vector `-(a i 0)ᵢ`. Then
`E[|det DF(t)| p(F t)] = π^(-(m+1)/2) Γ((m+1)/2) √(∏ i, d i) (1 + ‖t‖²)^(-(m+1)/2)` at every point
`t`. The degrees may be zero. -/
theorem lintegral_abs_det_fderiv_mul_multivariateGaussianPDF_kostlan
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian 0 (diagonal kostlanWeight)) P)
    (hind : iIndepFun a P) (t : EuclideanSpace ℝ (Fin m)) :
    ∫⁻ ω, ENNReal.ofReal
          |(fderiv ℝ (fun s ↦ kostlanNonconstantPart s fun i ↦ toLp 2 fun j ↦ a i ω j.val) t).det| *
        multivariateGaussianPDF 0 1
          (kostlanNonconstantPart t fun i ↦ toLp 2 fun j ↦ a i ω j.val) ∂P =
      ENNReal.ofReal (π ^ (-((m : ℝ) + 1) / 2) * Gamma (((m : ℝ) + 1) / 2) *
        √(∏ i, (d i : ℝ)) * (1 + ‖t‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) := by
  rw [← lintegral_abs_det_fderiv_kostlanNonconstantPart]
  refine (hasLaw_nonconstantCoeff_kostlan ha hind).lintegral_comp
    (f := fun x ↦ ENNReal.ofReal |(fderiv ℝ (fun s ↦ kostlanNonconstantPart s x) t).det| *
        multivariateGaussianPDF 0 1 (kostlanNonconstantPart t x)) ?_
  simp_rw [det_fderiv_kostlanNonconstantPart]
  exact Measurable.aemeasurable (by fun_prop)

end RandomCoefficients

end TauCeti
