/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Pi

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The density of a multivariate Gaussian measure

A multivariate Gaussian law with positive-definite covariance `S` is Lebesgue measure on
`EuclideanSpace ℝ ι` weighted by the classical density

`(2π)^(-d/2) * (det S)^(-1/2) * exp (-⟪x - m, S⁻¹ (x - m)⟫ / 2)`,

where `d` is the dimension. Every other covariance parameter gives a law carried by a proper
affine subspace, so it is singular with respect to Lebesgue measure and has no density against
it.

The nondegenerate case comes from the isotropic product density
(`TauCeti.Probability.pi_gaussianReal_eq_withDensity`) by an affine change of variables along the
square root
of the covariance, which contributes the Jacobian `√(det S)` and turns the isotropic quadratic
form into the one of `S⁻¹`.

The real-valued density is continuous in the observation
(`continuous_multivariateGaussianPDFReal`). For a positive semidefinite covariance parameter it is
at most its value at the mean (`multivariateGaussianPDFReal_le_apply_mean`, and
`multivariateGaussianPDFReal_le` for the explicit bound). For a positive covariance determinant
the shifted and scaled density has a positive lower bound on each ball
(`exists_pos_le_multivariateGaussianPDFReal_of_norm_le`), so a measure that integrates it is
finite on balls (`measure_norm_le_lt_top_of_integrable_multivariateGaussianPDFReal`).

## Main definitions

* `TauCeti.Probability.multivariateGaussianPDFReal` — the real-valued density;
* `TauCeti.Probability.multivariateGaussianPDF` — its `ℝ≥0∞`-valued companion.

## Main results

* `TauCeti.Probability.multivariateGaussianPDFReal_smul` — a scaling formula for the density
  expression at `c • S`, for every real `c` and every `S`; it is a Lebesgue density of
  `multivariateGaussian m (c • S)` only when `(c • S).PosDef`;
* `TauCeti.Probability.multivariateGaussianPDFReal_mul_mul_transpose` and
  `TauCeti.Probability.multivariateGaussianPDF_mul_mul_transpose` — the change of the density
  expression under an invertible linear map `B`, for every matrix `S`: at the parameters `B m`,
  `B S Bᵀ` and the point `B x` it is `|det B|⁻¹` times its value at `m`, `S` and `x`;
* `TauCeti.Probability.multivariateGaussianPDFReal_le_apply_mean` and
  `TauCeti.Probability.multivariateGaussianPDF_le_apply_mean` — for positive-semidefinite `S`, the
  density expression is largest at the mean;
* `TauCeti.Probability.log_multivariateGaussianPDFReal_smul` — for `c > 0` and `det S > 0`, the
  logarithm of the density expression at `c • S` (the log-density of
  `multivariateGaussian m (c • S)` when `S.PosDef`);
* `TauCeti.Probability.multivariateGaussianPDFReal_sub_smul` — the centered isotropic likelihood
  `φ_v(y - c • x)` is a constant multiple of the density of `N(c⁻¹ • y, (v / c ^ 2) • 1)` at `x`;
* `EuclideanSpace.multivariateGaussianPDF_diagonal_eq_prod` — for a diagonal covariance matrix the
  density is the product of the real densities of the coordinates;
* `EuclideanSpace.multivariateGaussianPDF_zero_one_eq_prod` — the case of the standard density;
* `EuclideanSpace.multivariateGaussianPDF_of_unique` — in dimension one the density is the real
  Gaussian density;
* `TauCeti.Probability.hasGradientAt_multivariateGaussianPDFReal` and
  `TauCeti.Probability.hasGradientAt_log_multivariateGaussianPDFReal` — for symmetric `S`, the
  gradient `-φ(y) S⁻¹ (y - m)` of the density expression `φ`, and for positive definite `S` the
  score `-S⁻¹ (y - m)` of the law;
* `TauCeti.Probability.stdGaussian_eq_withDensity` — the standard Gaussian on `EuclideanSpace ℝ ι`
  is Lebesgue
  measure weighted by `(2π)^(-d/2) * exp (-‖x‖² / 2)`;
* `TauCeti.Probability.stdGaussian_eq_withDensity_norm` — the same density on any
  finite-dimensional real inner product space, and
  `TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm` for a nonzero scalar multiple;
* `TauCeti.Probability.map_add_right_stdGaussian_eq_withDensity` — the **Cameron–Martin formula**
  in finite dimension: the translate of the standard Gaussian by `δ` is the standard Gaussian
  weighted by `exp (⟪z, δ⟫ - ‖δ‖² / 2)`, with the integral form
  `TauCeti.Probability.integral_comp_add_right_stdGaussian` and the integrability of the weight
  `TauCeti.Probability.integrable_exp_inner_sub_stdGaussian`;
* `TauCeti.Probability.support_multivariateGaussian` — the support at a positive-semidefinite
  covariance is the affine range `m + range S`;
* `TauCeti.Probability.ae_mem_affineRange_multivariateGaussian` — the law is almost surely in
  `m + range S`, for every matrix `S`;
* `TauCeti.Probability.ae_exists_sub_eq_mul_multivariateGaussian_vecMulVec_self` — at a rank-one
  covariance `c cᵀ` the law is almost surely on the line through `m` in the direction `c`;
* `TauCeti.Probability.multivariateGaussian_eq_withDensity` — the density presentation of the law;
* `TauCeti.Probability.integral_multivariateGaussianPDFReal_eq_one` — the density integrates to
  `1`, and `TauCeti.Probability.integral_exp_neg_inner_div_two` gives the normalizing constant;
* `TauCeti.Probability.multivariateGaussian_eq_tilted` — the law is Lebesgue measure tilted by
  `x ↦ -⟪x - m, S⁻¹ (x - m)⟫ / 2`, the Gibbs-measure presentation through which entropies and
  divergences relative to a Gaussian reduce to entropies relative to Lebesgue measure;
* `TauCeti.Probability.hasPDF_of_hasLaw_multivariateGaussian` and
  `TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian` — the `HasPDF`
  bridge
  and the identification of `MeasureTheory.pdf`;
* `ProbabilityTheory.iIndepFun.hasLaw_eval_withDensity_multivariateGaussianPDF` — one coordinate of
  nonzero variance from each of finitely many independent Gaussian vectors: their joint law has the
  Gaussian density with diagonal covariance;
* `TauCeti.Probability.rnDeriv_multivariateGaussian` — the Radon–Nikodym derivative;
* `TauCeti.Probability.multivariateGaussian_absolutelyContinuous` — absolute continuity with
  respect to Lebesgue measure, and `TauCeti.Probability.multivariateGaussian_absolutelyContinuous'`
  for the converse;
* `TauCeti.Probability.multivariateGaussian_absolutelyContinuous_multivariateGaussian` — hence
  any two such laws are absolutely continuous with respect to each other;
* `TauCeti.Probability.ae_ne_zero_multivariateGaussian` — hence, in positive dimension, the law is
  almost surely nonzero;
* `TauCeti.Probability.mutuallySingular_multivariateGaussian_volume` — singularity at every
  covariance
  parameter that is not positive definite.

## References

* M. L. Eaton, *Multivariate Statistics: A Vector Space Approach*.
* R. H. Cameron and W. T. Martin, *Transformations of Wiener integrals under translations*,
  Ann. of Math. 45 (1944), 386–396.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **density of the multivariate Gaussian law** with mean `m` and covariance `S`, as a real
number. It is the density of `multivariateGaussian m S` when `S` is positive definite
(`TauCeti.Probability.multivariateGaussian_eq_withDensity`); at every other `S` that law has no
density with
respect to Lebesgue measure (`TauCeti.Probability.mutuallySingular_multivariateGaussian_volume`). -/
def multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
    exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)

/-- The `ℝ≥0∞`-valued companion to `TauCeti.Probability.multivariateGaussianPDFReal`. -/
def multivariateGaussianPDF (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (multivariateGaussianPDFReal m S x)

variable {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}

/-- The defining formula of the real-valued density. -/
theorem multivariateGaussianPDFReal_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussianPDFReal m S = fun x => (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
      S.det ^ (-(1 : ℝ) / 2) * exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) := (rfl)

/-- On the zero-dimensional Euclidean space, the real Gaussian density is identically one. -/
@[simp]
theorem multivariateGaussianPDFReal_of_isEmpty [IsEmpty ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x = 1 := by
  have hx : x - m = 0 := Subsingleton.elim _ _
  simp [multivariateGaussianPDFReal_def, Matrix.det_isEmpty, hx]

/-- In positive dimension, the real Gaussian density at zero covariance is identically zero. -/
@[simp]
theorem multivariateGaussianPDFReal_zero_covariance [Nonempty ι]
    (m x : EuclideanSpace ℝ ι) : multivariateGaussianPDFReal m (0 : Matrix ι ι ℝ) x = 0 := by
  rw [multivariateGaussianPDFReal_def, Matrix.det_zero, Real.zero_rpow (by norm_num)]
  ring

/-- The `ℝ≥0∞`-valued density is the `ENNReal.ofReal` lift of the real-valued one. -/
theorem multivariateGaussianPDF_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussianPDF m S =
      fun x => ENNReal.ofReal (multivariateGaussianPDFReal m S x) := (rfl)

/-- Subtracting `a` from the argument of the real Gaussian density shifts the mean by `a`. -/
theorem multivariateGaussianPDFReal_sub (m a : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S (x - a) = multivariateGaussianPDFReal (m + a) S x := by
  simp only [multivariateGaussianPDFReal_def, sub_add_eq_sub_sub_swap]

/-- Subtracting `a` from the argument of the `ℝ≥0∞`-valued density shifts the mean by `a`. -/
theorem multivariateGaussianPDF_sub (m a : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDF m S (x - a) = multivariateGaussianPDF (m + a) S x :=
  congrArg ENNReal.ofReal (multivariateGaussianPDFReal_sub m a S x)

/-- **Scaling formula for the density expression.** For every real scalar `c` and every square
matrix `S`, `multivariateGaussianPDFReal m (c • S) x` equals
`(2π)^(-d/2) * (c^d * det S)^(-1/2) * exp (-(c⁻¹ * ⟪x - m, S⁻¹ (x - m)⟫) / 2)`, under Lean's
conventions `0⁻¹ = 0` for scalars and matrices. It is a Lebesgue density of
`multivariateGaussian m (c • S)` only when `(c • S).PosDef`
(`TauCeti.Probability.multivariateGaussian_eq_withDensity`). -/
theorem multivariateGaussianPDFReal_smul (c : ℝ) (m x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m (c • S) x =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (c ^ Fintype.card ι * S.det) ^ (-(1 : ℝ) / 2) *
        exp (-(c⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) / 2) := by
  rw [multivariateGaussianPDFReal_def, Matrix.det_smul, Matrix.nonsing_inv_smul]
  simp [inner_smul_right]

open scoped Matrix in
/-- **The density expression under an invertible linear map.** For `det B ≠ 0` and every square
matrix `S`, the density expression with parameters `B m` and `B S Bᵀ` at the point `B x`, times
`|det B|`, is the density expression with parameters `m` and `S` at `x`. For positive definite `S`
this is the change of variables between the densities of `N(m, S)` and of its image under `B`. -/
theorem multivariateGaussianPDFReal_mul_mul_transpose {B : Matrix ι ι ℝ} (hB : B.det ≠ 0)
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal (B.toEuclideanLin m) (B * S * Bᵀ) (B.toEuclideanLin x) * |B.det| =
      multivariateGaussianPDFReal m S x := by
  have hroot : (B.det ^ 2) ^ (-(1 : ℝ) / 2) * |B.det| = 1 := by
    rw [← sq_abs, sq_rpow_div_two (abs_nonneg _), rpow_neg_one,
      inv_mul_cancel₀ (abs_ne_zero.2 hB)]
  have hdet : (B * S * Bᵀ).det = B.det ^ 2 * S.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hquad (z : EuclideanSpace ℝ ι) :
      ⟪B.toEuclideanLin z, (B * S * Bᵀ)⁻¹.toEuclideanLin (B.toEuclideanLin z)⟫ =
        ⟪z, S⁻¹.toEuclideanLin z⟫ := by
    have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
    have hB' : Bᵀ * ((B * S * Bᵀ)⁻¹ * B) = S⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hu, Matrix.mul_one,
        Matrix.mul_nonsing_inv_cancel_left _ _ (by rwa [Matrix.det_transpose])]
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc, hB']
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  simp only [← map_sub, hquad, hdet, mul_rpow_of_nonneg_left (sq_nonneg _)]
  linear_combination ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
    exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)) * hroot

/-- **The log-density in a scale family.** For `c > 0` and `det S > 0`, the logarithm of the
density expression at `c • S` is
`log φ_{m, c S}(x) = −(n/2) log 2π − (log det S)/2 − (n/2) log c − ⟪x − m, S⁻¹(x − m)⟫/(2c)`,
where `n` is the dimension. It is the log-density of `multivariateGaussian m (c • S)` when
`S.PosDef`. -/
theorem log_multivariateGaussianPDFReal_smul {c : ℝ} (hc : 0 < c) (hS : 0 < S.det)
    (m x : EuclideanSpace ℝ ι) :
    Real.log (multivariateGaussianPDFReal m (c • S) x) =
      -(Fintype.card ι / 2) * Real.log (2 * Real.pi) - Real.log S.det / 2 -
        Fintype.card ι * Real.log c / 2 - ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / (2 * c) := by
  have hcn : 0 < c ^ Fintype.card ι * S.det := by positivity
  rw [multivariateGaussianPDFReal_smul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow (by positivity),
    Real.log_rpow hcn, Real.log_mul (by positivity) hS.ne', Real.log_pow]
  field_simp
  ring

/-- **The Gaussian likelihood as a density in the signal.** For `c ≠ 0` and `0 < v`, the
likelihood `φ_v(y - c • x)` of the centered isotropic density, as a function of `x`, is a
constant multiple of the density of `N(c⁻¹ • y, (v / c ^ 2) • 1)` at `x`. -/
theorem multivariateGaussianPDFReal_sub_smul {c v : ℝ} (hc : c ≠ 0) (hv : 0 < v)
    (y x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal 0 (v • 1) (y - c • x) =
      ((v / c ^ 2) ^ Fintype.card ι / v ^ Fintype.card ι) ^ ((1 : ℝ) / 2) *
        multivariateGaussianPDFReal (c⁻¹ • y) ((v / c ^ 2) • 1) x := by
  have hL (z : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin z = z := by simp
  rw [multivariateGaussianPDFReal_smul, multivariateGaussianPDFReal_smul]
  simp only [Matrix.det_one, mul_one, inv_one, hL, sub_zero, real_inner_self_eq_norm_sq]
  have hnorm : ‖y - c • x‖ ^ 2 = c ^ 2 * ‖x - c⁻¹ • y‖ ^ 2 := by
    rw [show y - c • x = (-c) • (x - c⁻¹ • y) by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hc]; module]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  have hexp : v⁻¹ * (c ^ 2 * ‖x - c⁻¹ • y‖ ^ 2) = (v / c ^ 2)⁻¹ * ‖x - c⁻¹ • y‖ ^ 2 := by
    field_simp
  have hconst : ((v / c ^ 2) ^ Fintype.card ι / v ^ Fintype.card ι) ^ ((1 : ℝ) / 2) *
      ((v / c ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) =
        (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.div_rpow (by positivity) (by positivity)]
    field_simp
  rw [hnorm, hexp, ← hconst]
  ring

/-- The density is positive wherever the determinant is, in particular at a positive-definite
covariance, where `Matrix.PosDef.det_pos` supplies the hypothesis. -/
theorem multivariateGaussianPDFReal_pos (hdet : 0 < S.det) (m : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : 0 < multivariateGaussianPDFReal m S x := by
  rw [multivariateGaussianPDFReal]
  positivity

/-- The real-valued Gaussian density is continuous in the observation for every mean and
covariance parameter. -/
@[fun_prop]
theorem continuous_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Continuous (multivariateGaussianPDFReal m S) := by
  rw [multivariateGaussianPDFReal_def]
  have hlin := S⁻¹.toEuclideanLin.continuous_of_finiteDimensional
  fun_prop

/-- The Gaussian likelihood at `y` is bounded below by a positive constant on a ball of
data points when the covariance determinant is positive. -/
theorem exists_pos_le_multivariateGaussianPDFReal_of_norm_le
    (hdet : 0 < S.det) (c R : ℝ) (m y : EuclideanSpace ℝ ι) :
    ∃ ε > 0, ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ R →
      ε ≤ multivariateGaussianPDFReal m S (y - c • x) := by
  let p (x : EuclideanSpace ℝ ι) := multivariateGaussianPDFReal m S (y - c • x)
  have harg : Continuous (fun x : EuclideanSpace ℝ ι ↦ y - c • x) := by fun_prop
  obtain ⟨a, _, ha⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (max R 0)).exists_isMinOn
      (Metric.nonempty_closedBall.mpr (le_max_right R 0))
      ((continuous_multivariateGaussianPDFReal m S).comp harg).continuousOn
  refine ⟨p a, multivariateGaussianPDFReal_pos hdet _ _, ?_⟩
  intro x hx
  exact isMinOn_iff.mp ha x
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.trans (le_max_left R 0))

/-- When the covariance determinant is positive, a measure against which the Gaussian likelihood
`x ↦ φ(y - c • x)` is integrable is finite on every ball. -/
theorem measure_norm_le_lt_top_of_integrable_multivariateGaussianPDFReal
    {μ : Measure (EuclideanSpace ℝ ι)} (hdet : 0 < S.det) {c : ℝ} {m y : EuclideanSpace ℝ ι}
    (hint : Integrable (fun x ↦ multivariateGaussianPDFReal m S (y - c • x)) μ) (R : ℝ) :
    μ {x | ‖x‖ ≤ R} < ∞ := by
  obtain ⟨ε, hε, hle⟩ := exists_pos_le_multivariateGaussianPDFReal_of_norm_le hdet c R m y
  exact (measure_mono fun x hx ↦ hle x hx).trans_lt (hint.measure_ge_lt_top hε)

/-- The real-valued density is nonnegative at every covariance parameter. At a negative
determinant the real power `S.det ^ (-1/2)` vanishes, so the density is `0` there. -/
theorem multivariateGaussianPDFReal_nonneg (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ multivariateGaussianPDFReal m S x := by
  have hdet : 0 ≤ S.det ^ (-(1 : ℝ) / 2) := by
    rcases le_or_gt 0 S.det with h | h
    · exact Real.rpow_nonneg h _
    -- at a negative base the real power is `exp (log · * y) * cos (y * π)`, which vanishes at
    -- the exponent `y = -1/2`
    · have harg : -(1 : ℝ) / 2 * π = -(π / 2) := by ring
      rw [Real.rpow_def_of_neg h, harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have hπ : (0 : ℝ) ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  rw [multivariateGaussianPDFReal]
  exact mul_nonneg (mul_nonneg hπ hdet) (Real.exp_nonneg _)

/-- For a positive-semidefinite `S` the density expression is largest at the mean `m`. -/
theorem multivariateGaussianPDFReal_le_apply_mean (hS : S.PosSemidef) (m x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x ≤ multivariateGaussianPDFReal m S m := by
  have hquad (z : EuclideanSpace ℝ ι) : 0 ≤ ⟪z, S⁻¹.toEuclideanLin z⟫ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hS.inv.dotProduct_mulVec_nonneg z.ofLp
  have := hS.det_nonneg
  simp only [multivariateGaussianPDFReal_def]
  gcongr
  simpa using hquad (x - m)

/-- For a positive semidefinite covariance parameter the density expression is at most
`(2π)^(-d/2) * (det S)^(-1/2)`, its value at the mean. This is the explicit form of
`multivariateGaussianPDFReal_le_apply_mean`. -/
theorem multivariateGaussianPDFReal_le (hS : S.PosSemidef) (m x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x ≤
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) :=
  (multivariateGaussianPDFReal_le_apply_mean hS m x).trans_eq
    (by simp [multivariateGaussianPDFReal_def])

/-- The `ℝ≥0∞`-valued form of `multivariateGaussianPDFReal_le_apply_mean`. -/
theorem multivariateGaussianPDF_le_apply_mean (hS : S.PosSemidef) (m x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDF m S x ≤ multivariateGaussianPDF m S m :=
  ENNReal.ofReal_le_ofReal (multivariateGaussianPDFReal_le_apply_mean hS m x)

open scoped Matrix in
/-- The `ℝ≥0∞`-valued form of `multivariateGaussianPDFReal_mul_mul_transpose`. -/
theorem multivariateGaussianPDF_mul_mul_transpose {B : Matrix ι ι ℝ} (hB : B.det ≠ 0)
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDF (B.toEuclideanLin m) (B * S * Bᵀ) (B.toEuclideanLin x) *
        ENNReal.ofReal |B.det| = multivariateGaussianPDF m S x := by
  rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
    multivariateGaussianPDFReal_mul_mul_transpose hB]

/-- The `ℝ≥0∞`-valued density is positive wherever the determinant is. -/
theorem multivariateGaussianPDF_pos (hdet : 0 < S.det) (m : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : 0 < multivariateGaussianPDF m S x :=
  ENNReal.ofReal_pos.mpr (multivariateGaussianPDFReal_pos hdet m x)

/-- The `ℝ≥0∞`-valued density is finite at every covariance parameter. -/
@[simp]
theorem multivariateGaussianPDF_ne_top (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : multivariateGaussianPDF m S x ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- The `ℝ≥0∞`-valued density is finite at every covariance parameter. -/
theorem multivariateGaussianPDF_lt_top (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : multivariateGaussianPDF m S x < ⊤ :=
  ENNReal.ofReal_lt_top

/-- The `ℝ≥0∞`-valued density carries the real-valued one back through `ENNReal.toReal`. -/
@[simp]
theorem toReal_multivariateGaussianPDF (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    (multivariateGaussianPDF m S x).toReal = multivariateGaussianPDFReal m S x := by
  rw [multivariateGaussianPDF, ENNReal.toReal_ofReal (multivariateGaussianPDFReal_nonneg m S x)]

/-- For a diagonal covariance matrix the multivariate Gaussian density is the product of the real
Gaussian densities of the coordinates. If some variance is `0`, both sides are `0`. -/
theorem _root_.EuclideanSpace.multivariateGaussianPDF_diagonal_eq_prod (m y : EuclideanSpace ℝ ι)
    (v : ι → ℝ≥0) :
    multivariateGaussianPDF m (Matrix.diagonal fun i ↦ (v i : ℝ)) y =
      ∏ i, gaussianPDF (m i) (v i) (y i) := by
  simp only [multivariateGaussianPDF_def, gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _]
  congr 1
  rw [multivariateGaussianPDFReal_def, Matrix.det_diagonal]
  by_cases h : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), Real.zero_rpow (by norm_num)]
    simp
  have hv (i : ι) : (v i : ℝ) ≠ 0 := by exact_mod_cast fun hi ↦ h ⟨i, hi⟩
  have hinv : (Matrix.diagonal fun i ↦ (v i : ℝ))⁻¹ = Matrix.diagonal fun i ↦ (v i : ℝ)⁻¹ :=
    Matrix.inv_eq_right_inv (by simp [Matrix.diagonal_mul_diagonal, hv])
  simp only [gaussianPDFReal_def, Finset.prod_mul_distrib, ← Real.exp_sum, hinv]
  congr 2
  · have hsqrt (i : ι) : (√(2 * π * v i))⁻¹ = (2 * π * v i) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div]
    simp only [hsqrt]
    rw [Real.finsetProd_rpow _ _ fun i _ ↦ by positivity, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ,
      Real.mul_rpow (x := (2 * π) ^ Fintype.card ι) (by positivity) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  · simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, neg_div,
      Finset.sum_neg_distrib, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
    ring

/-- The standard Gaussian density is the product of the real standard Gaussian densities of the
coordinates. -/
theorem _root_.EuclideanSpace.multivariateGaussianPDF_zero_one_eq_prod (y : EuclideanSpace ℝ ι) :
    multivariateGaussianPDF 0 1 y = ∏ i, gaussianPDF 0 1 (y i) := by
  simpa using EuclideanSpace.multivariateGaussianPDF_diagonal_eq_prod 0 y fun _ ↦ 1

/-- Over an index type with one element the multivariate Gaussian density is the real one. -/
theorem _root_.EuclideanSpace.multivariateGaussianPDF_of_unique [Unique ι]
    (m y : EuclideanSpace ℝ ι) (v : ℝ≥0) :
    multivariateGaussianPDF m (Matrix.of fun _ _ ↦ (v : ℝ)) y =
      gaussianPDF (m default) v (y default) := by
  rw [← Matrix.diagonal_unique fun _ : ι ↦ (v : ℝ),
    EuclideanSpace.multivariateGaussianPDF_diagonal_eq_prod m y fun _ ↦ v, Fintype.prod_unique]

/-- The real-valued density is measurable. -/
@[fun_prop]
theorem measurable_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (multivariateGaussianPDFReal m S) :=
  (continuous_multivariateGaussianPDFReal m S).measurable

/-- The density expression is jointly measurable in the mean, the covariance parameter and the
point, over all square matrices. -/
theorem measurable_uncurry_multivariateGaussianPDFReal :
    Measurable fun p : EuclideanSpace ℝ ι × Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.1 p.2.1 p.2.2 := by
  simp only [multivariateGaussianPDFReal_def, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toLpLin, star_trivial, dotProduct, Matrix.mulVec]
  fun_prop

/-- The density expression at the covariance `v • S` is jointly measurable in the scale `v` and
the point, over all real `v`; it is a Gaussian density only for those `v` with `(v • S).PosDef`. -/
theorem _root_.EuclideanSpace.measurable_multivariateGaussianPDFReal_smul (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    Measurable fun p : ℝ × EuclideanSpace ℝ ι ↦ multivariateGaussianPDFReal m (p.1 • S) p.2 :=
  measurable_uncurry_multivariateGaussianPDFReal.comp
    (f := fun p : ℝ × EuclideanSpace ℝ ι ↦ (m, p.1 • S, p.2)) (by fun_prop)

/-- The `ℝ≥0∞`-valued density is measurable. -/
@[fun_prop]
theorem measurable_multivariateGaussianPDF (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (multivariateGaussianPDF m S) :=
  (measurable_multivariateGaussianPDFReal m S).ennreal_ofReal

/-- **The gradient of the Gaussian density.** For a symmetric `S`, the density expression
`φ = multivariateGaussianPDFReal m S` (the Lebesgue density of `N(m, S)` when `S` is positive
definite) has gradient `-φ(y) S⁻¹ (y - m)` at `y`. -/
theorem hasGradientAt_multivariateGaussianPDFReal (hS : S.IsHermitian)
    (m y : EuclideanSpace ℝ ι) :
    HasGradientAt (multivariateGaussianPDFReal m S)
      (-multivariateGaussianPDFReal m S y • S⁻¹.toEuclideanLin (y - m)) y := by
  have hTx (x : EuclideanSpace ℝ ι) :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S⁻¹ x = S⁻¹.toEuclideanLin x := by
    rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S⁻¹
  have hT : (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isSymmetric_toEuclideanLin_iff]
    exact hS.inv
  set C := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  -- The density is `C exp(-q / 2)` for the quadratic form `q(x) = ⟪T (x - m), x - m⟫`.
  have hφ : multivariateGaussianPDFReal m S = fun x ↦ C * exp (-1 / 2 * ⟪T (x - m), x - m⟫) := by
    funext x
    rw [multivariateGaussianPDFReal_def]
    beta_reduce
    rw [hTx, real_inner_comm]
    congr 2
    ring
  have hq := (hT.hasGradientAt_inner_apply_self (y - m)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).sub_const m)
  have h := ((hq.const_mul (-1 / 2 : ℝ)).exp).const_mul C
  rw [hasGradientAt_iff_hasFDerivAt, hφ, ← hTx]
  refine h.congr_fderiv ?_
  ext v
  simp only [Function.comp_apply, id_eq, neg_smul, map_neg, map_smul, smul_apply, neg_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_id, smul_eq_mul]
  ring

/-- The density expression `multivariateGaussianPDFReal m S` is differentiable at every
covariance parameter `S`. -/
@[fun_prop]
theorem differentiable_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Differentiable ℝ (multivariateGaussianPDFReal m S) := by
  have hx : Differentiable ℝ fun x : EuclideanSpace ℝ ι ↦ x - m := differentiable_id.sub_const m
  have hT : Differentiable ℝ fun x : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin x := by
    simpa only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S⁻¹).differentiable
  have hq : Differentiable ℝ fun x ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
    hx.inner ℝ (hT.comp hx)
  rw [multivariateGaussianPDFReal_def]
  fun_prop

/-- **The score of a nondegenerate Gaussian law.** For a positive definite `S`, the logarithm of
the density of `N(m, S)` has gradient `-S⁻¹ (y - m)` at `y`. -/
theorem hasGradientAt_log_multivariateGaussianPDFReal (hS : S.PosDef)
    (m y : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (multivariateGaussianPDFReal m S y))
      (-S⁻¹.toEuclideanLin (y - m)) y := by
  have hpos := multivariateGaussianPDFReal_pos hS.det_pos m y
  have h := (hasGradientAt_multivariateGaussianPDFReal hS.isHermitian m y).hasFDerivAt.log
    hpos.ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  rw [← map_smul, smul_smul, mul_neg, inv_mul_cancel₀ hpos.ne', neg_smul, one_smul]

omit [DecidableEq ι] in
/-- **The standard Gaussian on `EuclideanSpace ℝ ι` has the isotropic Gaussian density.** -/
theorem stdGaussian_eq_withDensity :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity fun x =>
        ENNReal.ofReal ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖x‖ ^ 2 / 2)) := by
  have hvol : (volume : Measure (ι → ℝ)).map ⇑(MeasurableEquiv.toLp 2 (ι → ℝ)) = volume :=
    (PiLp.volume_preserving_toLp ι).map_eq
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_eq_withDensity,
    ← MeasurableEquiv.coe_toLp 2 (ι → ℝ), MeasurableEquiv.map_withDensity, ← volume_pi, hvol]
  refine withDensity_congr_ae (.of_forall fun y => congrArg ENNReal.ofReal ?_)
  rw [prod_gaussianPDFReal_zero_one, MeasurableEquiv.coe_toLp_symm,
    ← EuclideanSpace.real_norm_sq_eq]

/-- **The standard Gaussian on a finite-dimensional real inner product space has the isotropic
Gaussian density** `(2π)^(-d/2) * exp (-‖x‖² / 2)`, where `d` is the dimension. -/
theorem stdGaussian_eq_withDensity_norm (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    stdGaussian E =
      volume.withDensity fun x =>
        ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / 2)) := by
  -- Transport the Euclidean density along an orthonormal basis, which preserves volume and norms.
  let b := (stdOrthonormalBasis ℝ E).repr
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).map b.symm =
      volume :=
    b.symm.measurePreserving.map_eq
  have htransport : ∀ g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ≥0∞,
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).withDensity g).map
          b.symm =
        (volume : Measure E).withDensity fun x => g (b x) := fun g => by
    simpa [hvol] using b.symm.toMeasurableEquiv.map_withDensity volume g
  rw [← stdGaussian_map b.symm, stdGaussian_eq_withDensity, htransport]
  congr 1
  funext x
  simp

/-- Rescaling `ProbabilityTheory.stdGaussian` on a finite-dimensional real inner product space `E`
by a nonzero scalar `c` yields Lebesgue measure weighted by
`(2π * c ^ 2) ^ (-d / 2) * exp (-‖x‖ ^ 2 / (2 * c ^ 2))`, where `d = Module.finrank ℝ E`. -/
theorem map_smul_stdGaussian_eq_withDensity_norm (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : ℝ} (hc : c ≠ 0) :
    (stdGaussian E).map (c • ·) =
      volume.withDensity fun x =>
        ENNReal.ofReal
          ((2 * π * c ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            exp (-‖x‖ ^ 2 / (2 * c ^ 2))) := by
  let u : ℝˣ := Units.mk0 c hc
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft u
  have hc_abs : 0 < |c| := abs_pos.2 hc
  have hAlin : (A : E →ₗ[ℝ] E) = c • LinearMap.id := LinearMap.ext fun x => by simp [A, u]
  have hAsymm : ∀ z : E, A.symm z = c⁻¹ • z := fun z =>
    A.symm_apply_eq.mpr <| by simp [A, u, smul_smul, hc]
  have hAfun : (c • · : E → E) = fun x => 0 + A x :=
    funext fun x => by simp [A, u]
  rw [stdGaussian_eq_withDensity_norm E, hAfun, Measure.map_affine_withDensity volume A 0]
  refine withDensity_congr_ae (.of_forall fun y => ?_)
  have hdet : |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| =
      (c ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [hAlin, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_inv, abs_pow,
      ← Real.rpow_natCast |c|, ← Real.rpow_neg hc_abs.le, ← sq_abs c,
      ← Real.rpow_natCast |c| 2, ← Real.rpow_mul hc_abs.le]
    exact congrArg _ (by ring)
  have hnorm : -‖A.symm (y - 0)‖ ^ 2 / 2 = -‖y‖ ^ 2 / (2 * c ^ 2) := by
    rw [sub_zero, hAsymm, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs]
    field_simp
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet, hnorm, ← mul_assoc, mul_comm ((c ^ 2) ^ _),
    ← Real.mul_rpow (by positivity) (sq_nonneg c)]

section Translation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Cameron–Martin formula in finite dimension.** The translate of the standard Gaussian by
`δ` is the standard Gaussian weighted by `exp (⟪z, δ⟫ - ‖δ‖² / 2)`. -/
theorem map_add_right_stdGaussian_eq_withDensity (δ : E) :
    (stdGaussian E).map (· + δ) =
      (stdGaussian E).withDensity fun z => ENNReal.ofReal (exp (⟪z, δ⟫ - ‖δ‖ ^ 2 / 2)) := by
  set C : ℝ := (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  -- The isotropic exponent at `z - δ` is the one at `z` plus the Cameron–Martin exponent.
  have hexp : ∀ z : E, -‖z - δ‖ ^ 2 / 2 = -‖z‖ ^ 2 / 2 + (⟪z, δ⟫ - ‖δ‖ ^ 2 / 2) := fun z => by
    rw [norm_sub_sq_real]
    ring
  rw [stdGaussian_eq_withDensity_norm E, Measure.map_add_right_withDensity,
    ← withDensity_mul volume (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae (.of_forall fun z => ?_)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity), hexp, exp_add, mul_assoc]

/-- **Cameron–Martin formula in finite dimension, integral form.** For every function `g` with
values in a real normed space, the Bochner integral of `g` under the standard Gaussian translated
by `δ` is that of `g` weighted by `exp (⟪z, δ⟫ - ‖δ‖² / 2)`. This is an identity of Lean's
totalized integrals: it needs no measurability or integrability of `g`, and when one side is not
integrable both sides are `0`. -/
theorem integral_comp_add_right_stdGaussian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (δ : E) :
    ∫ z, g (z + δ) ∂stdGaussian E =
      ∫ z, exp (⟪z, δ⟫ - ‖δ‖ ^ 2 / 2) • g z ∂stdGaussian E := by
  have hmap := (MeasurableEquiv.addRight δ).measurableEmbedding.integral_map
    (μ := stdGaussian E) g
  rw [MeasurableEquiv.coe_addRight] at hmap
  rw [← hmap, map_add_right_stdGaussian_eq_withDensity,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
      (.of_forall fun _ => exp_nonneg _)]

/-- The Cameron–Martin density `exp (⟪z, δ⟫ - ‖δ‖² / 2)` is integrable for the standard
Gaussian. -/
theorem integrable_exp_inner_sub_stdGaussian (δ : E) :
    Integrable (fun z => exp (⟪z, δ⟫ - ‖δ‖ ^ 2 / 2)) (stdGaussian E) :=
  TauCeti.MeasureTheory.integrable_of_eq_withDensity
    (map_add_right_stdGaussian_eq_withDensity δ) (by fun_prop)
    (.of_forall fun _ => exp_nonneg _)

end Translation

/-- The standard Gaussian measure on a finite-dimensional real inner product space has full
support. -/
@[simp]
theorem support_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).support = Set.univ := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] E :=
    (stdOrthonormalBasis ℝ E).repr.symm
  have hsupport : (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).support =
      Set.univ := by
    rw [stdGaussian_eq_withDensity]
    let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ≥0∞ := fun x =>
      ENNReal.ofReal
        ((2 * π) ^ (-(Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) / 2) * exp (-‖x‖ ^ 2 / 2))
    have hf : Measurable f := by
      fun_prop
    have hsupp : Function.support f = Set.univ := by
      ext x
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero,
        not_le, f]
      positivity
    simpa only [f, closure_univ] using
      (Measure.support_withDensity_eq_closure (μ := volume) hf isOpen_univ hsupp)
  rw [← stdGaussian_map e]
  rw [← e.coe_toHomeomorph]
  rw [Measure.support_map_homeomorph, hsupport]
  exact Set.image_univ_of_surjective e.surjective

/-- The standard Gaussian measure on a finite-dimensional real inner product space is positive on
nonempty open sets. -/
instance isOpenPosMeasure_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsOpenPosMeasure where
  open_pos U hU := fun ⟨z, hz⟩ =>
    ((Measure.mem_support_iff_forall z).1 (by simp) U (hU.mem_nhds hz)).ne'

/-- The support of a multivariate Gaussian measure with positive-semidefinite covariance is the
affine range of its covariance. -/
@[simp]
theorem support_multivariateGaussian (hS : S.PosSemidef) (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m S).support =
      (AffineSubspace.mk' m (LinearMap.range (Matrix.toEuclideanLin S)) :
        Set (EuclideanSpace ℝ ι)) := by
  rw [multivariateGaussian,
    Measure.support_map_eq_closure_range _ (support_stdGaussian (EuclideanSpace ℝ ι))
      (by fun_prop),
    ← hS.range_toEuclideanLin_sqrt]
  let A : AffineSubspace ℝ (EuclideanSpace ℝ ι) :=
    AffineSubspace.mk' m (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt S)))
  have hAclosed : IsClosed (A : Set (EuclideanSpace ℝ ι)) := A.isClosed_of_finiteDimensional
  have hrange : Set.range (fun x => m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) =
      (A : Set (EuclideanSpace ℝ ι)) := by
    ext y
    simp only [Set.mem_range, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, A]
    constructor
    · rintro ⟨x, rfl⟩
      rw [Matrix.toEuclideanCLM_apply, add_sub_cancel_left]
      exact LinearMap.mem_range_self _ x
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [Matrix.toEuclideanCLM_apply, hx]
      abel
  rw [hrange, hAclosed.closure_eq]

/-- A multivariate Gaussian measure is almost surely in the affine range of its covariance, for
every matrix `S`: if `S` is not positive semidefinite, the law is the point mass at the mean. -/
theorem ae_mem_affineRange_multivariateGaussian (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    ∀ᵐ x ∂multivariateGaussian m S,
      x ∈ (AffineSubspace.mk' m (LinearMap.range (Matrix.toEuclideanLin S)) :
        Set (EuclideanSpace ℝ ι)) := by
  by_cases hS : S.PosSemidef
  · exact Filter.eventually_mem_set.mpr <|
      support_multivariateGaussian hS m ▸ (multivariateGaussian m S).support_mem_ae
  · rw [multivariateGaussian_of_not_posSemidef m hS, ae_dirac_eq, Filter.eventually_pure]
    exact AffineSubspace.self_mem_mk' _ _

open Matrix in
/-- A Gaussian vector with rank-one covariance `c cᵀ` lies almost surely on the line through
its mean in the direction `c`. -/
theorem ae_exists_sub_eq_mul_multivariateGaussian_vecMulVec_self (m : EuclideanSpace ℝ ι)
    (c : ι → ℝ) :
    ∀ᵐ x ∂multivariateGaussian m (vecMulVec c c), ∃ t : ℝ, ∀ j, x j - m j = t * c j := by
  filter_upwards [ae_mem_affineRange_multivariateGaussian m (vecMulVec c c)] with x hx
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_range] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨c ⬝ᵥ y, fun j ↦ ?_⟩
  have hj := congrArg (fun z : EuclideanSpace ℝ ι ↦ z j) hy
  simp only [Matrix.toLpLin_apply, vecMulVec_mulVec, PiLp.sub_apply] at hj
  rw [← hj]
  simp [MulOpposite.smul_eq_mul_unop, mul_comm]

/-- **A nondegenerate multivariate Gaussian law is Lebesgue measure with the Gaussian density.** -/
theorem multivariateGaussian_eq_withDensity (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m S = volume.withDensity (multivariateGaussianPDF m S) := by
  -- The square root of `S` gives the affine substitution `x ↦ m + √S x` carrying the standard
  -- Gaussian to this one; `Measure.map_affine_withDensity` transports the density along it, and
  -- the inverse square root turns the isotropic quadratic form into the one of `S⁻¹`.
  have hdetS : 0 < S.det := hS.det_pos
  have hdetR : (CFC.sqrt S).det = √S.det := by simpa using hS.posSemidef.det_sqrt
  have hdetRpos : 0 < (CFC.sqrt S).det := by rw [hdetR]; positivity
  have hRunit : (CFC.sqrt S).det ≠ 0 := hdetRpos.ne'
  -- the square root is invertible, so it induces a continuous linear equivalence
  have hAfun : (fun x : EuclideanSpace ℝ ι => m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x)
      = fun x => m + Matrix.toEuclideanCLE (CFC.sqrt S) hRunit x :=
    funext fun x => by rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLE_apply]
  have hrpow : S.det ^ (-(1 : ℝ) / 2) = (√S.det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdetS.le]
    congr 1
    ring
  rw [multivariateGaussian, stdGaussian_eq_withDensity, hAfun, Measure.map_affine_withDensity,
    Matrix.det_toEuclideanCLE]
  refine withDensity_congr_ae (.of_forall fun y => ?_)
  simp only [multivariateGaussianPDF, multivariateGaussianPDFReal,
    Matrix.toEuclideanCLE_symm_apply]
  have hnorm : ‖(CFC.sqrt S)⁻¹.toEuclideanLin (y - m)‖ ^ 2 =
      ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫ := by
    simpa using hS.posSemidef.norm_sq_toEuclideanLin_inv_sqrt (y - m)
  rw [← ENNReal.ofReal_mul (by positivity), hnorm, abs_of_pos (by positivity), hdetR, hrpow]
  congr 1
  ring

/-- The density of a nondegenerate multivariate Gaussian law has total mass `1`. -/
@[simp]
theorem lintegral_multivariateGaussianPDF_eq_one (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    ∫⁻ x, multivariateGaussianPDF m S x = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← multivariateGaussian_eq_withDensity hS, measure_univ]

/-- The real density of a nondegenerate multivariate Gaussian law is integrable. -/
theorem integrable_multivariateGaussianPDFReal (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    Integrable (multivariateGaussianPDFReal m S) := by
  simpa using integrable_toReal_of_lintegral_ne_top (μ := volume)
    (measurable_multivariateGaussianPDF m S).aemeasurable
    (by simp [lintegral_multivariateGaussianPDF_eq_one hS m])

/-- The real density of a nondegenerate multivariate Gaussian law integrates to `1`. -/
theorem integral_multivariateGaussianPDFReal_eq_one (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    ∫ x, multivariateGaussianPDFReal m S x = 1 := by
  simp_rw [← toReal_multivariateGaussianPDF]
  rw [integral_toReal (measurable_multivariateGaussianPDF m S).aemeasurable
    (.of_forall fun x ↦ multivariateGaussianPDF_lt_top m S x),
    lintegral_multivariateGaussianPDF_eq_one hS m, ENNReal.toReal_one]

/-- **The Gaussian normalizing constant.** For positive definite `S`, the integral of
`exp (-⟪x - m, S⁻¹ (x - m)⟫ / 2)` is the reciprocal of the prefactor
`(2π)^(-d/2) (det S)^(-1/2)` of the density. -/
theorem integral_exp_neg_inner_div_two (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    ∫ x, exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) =
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by
    simpa only [multivariateGaussianPDFReal_def, integral_const_mul] using
      integral_multivariateGaussianPDFReal_eq_one hS m

/-- For positive definite `S`, `exp (-⟪x - m, S⁻¹ (x - m)⟫ / 2)` is integrable. -/
theorem integrable_exp_neg_inner_div_two (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    Integrable fun x ↦ exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_inner_div_two hS m]
  have := hS.det_pos
  positivity

/-- **A nondegenerate Gaussian law is a Gibbs measure.** For positive definite `S`,
`N(m, S)` is Lebesgue measure tilted by `x ↦ -⟪x - m, S⁻¹ (x - m)⟫ / 2`, whose normalizing
constant is `TauCeti.Probability.integral_exp_neg_inner_div_two`. -/
theorem multivariateGaussian_eq_tilted (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m S =
      volume.tilted fun x ↦ -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2 := by
  rw [multivariateGaussian_eq_withDensity hS, Measure.tilted, integral_exp_neg_inner_div_two hS m,
    multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}

/-- A random vector with a nondegenerate multivariate Gaussian law has a density. -/
theorem hasPDF_of_hasLaw_multivariateGaussian (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian m S) P) : HasPDF X P :=
  HasLaw.hasPDF (by rwa [← multivariateGaussian_eq_withDensity hS])
    (measurable_multivariateGaussianPDF m S).aemeasurable

/-- The density of a nondegenerate multivariate Gaussian law is `multivariateGaussianPDF`. -/
theorem pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian m S) P) :
    pdf X P =ᵐ[volume] multivariateGaussianPDF m S :=
  HasLaw.pdf_eq (by rwa [← multivariateGaussian_eq_withDensity hS])
    (measurable_multivariateGaussianPDF m S).aemeasurable

/-- **The joint density of selected coordinates of independent Gaussian vectors.** Let `X i` be
finitely many independent Gaussian vectors, possibly of different dimensions, and choose a
coordinate `k i` of nonzero variance of each. Then the vector `(X i (k i))ᵢ` has the Gaussian
density whose mean and diagonal covariance are given by the means and variances of these
coordinates. The covariances `S i` may be singular. -/
theorem _root_.ProbabilityTheory.iIndepFun.hasLaw_eval_withDensity_multivariateGaussianPDF
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {X : ∀ i, Ω → EuclideanSpace ℝ (κ i)} {m : ∀ i, EuclideanSpace ℝ (κ i)}
    {S : ∀ i, Matrix (κ i) (κ i) ℝ} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (multivariateGaussian (m i) (S i)) P) (hS : ∀ i, (S i).PosSemidef)
    {k : ∀ i, κ i} (hk : ∀ i, S i (k i) (k i) ≠ 0) :
    HasLaw (fun ω ↦ (WithLp.toLp 2 fun i ↦ X i ω (k i) : EuclideanSpace ℝ ι))
      (volume.withDensity (multivariateGaussianPDF (WithLp.toLp 2 fun i ↦ m i (k i))
        (Matrix.diagonal fun i ↦ S i (k i) (k i)))) P := by
  rw [← multivariateGaussian_eq_withDensity
    (.diagonal fun i ↦ (hS i).diag_nonneg.lt_of_ne' (hk i))]
  simpa [EuclideanSpace.inner_single_left] using
    hind.hasLaw_inner_multivariateGaussian hX hS fun i ↦ EuclideanSpace.single (k i) 1

/-- **The Radon–Nikodym derivative of a nondegenerate multivariate Gaussian law.** -/
theorem rnDeriv_multivariateGaussian (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m S).rnDeriv volume =ᵐ[volume] multivariateGaussianPDF m S := by
  rw [multivariateGaussian_eq_withDensity hS]
  exact Measure.rnDeriv_withDensity _ (measurable_multivariateGaussianPDF m S)

/-- A nondegenerate multivariate Gaussian law is absolutely continuous with respect to Lebesgue
measure. -/
theorem multivariateGaussian_absolutelyContinuous (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m S ≪ volume := by
  rw [multivariateGaussian_eq_withDensity hS]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure is absolutely continuous with respect to a nondegenerate multivariate Gaussian
law, whose density is positive everywhere. -/
theorem multivariateGaussian_absolutelyContinuous' (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    volume ≪ multivariateGaussian m S := by
  rw [multivariateGaussian_eq_withDensity hS]
  exact withDensity_absolutelyContinuous' (measurable_multivariateGaussianPDF m S).aemeasurable
    (.of_forall fun x ↦ (multivariateGaussianPDF_pos hS.det_pos m x).ne')

/-- Two nondegenerate multivariate Gaussian laws are absolutely continuous with respect to each
other. -/
theorem multivariateGaussian_absolutelyContinuous_multivariateGaussian {S' : Matrix ι ι ℝ}
    (hS : S.PosDef) (hS' : S'.PosDef) (m m' : EuclideanSpace ℝ ι) :
    multivariateGaussian m S ≪ multivariateGaussian m' S' :=
  (multivariateGaussian_absolutelyContinuous hS m).trans
    (multivariateGaussian_absolutelyContinuous' hS' m')

/-- In positive dimension, a multivariate Gaussian vector with positive-definite covariance is
almost surely nonzero. -/
theorem ae_ne_zero_multivariateGaussian [Nonempty ι] (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    ∀ᵐ x ∂multivariateGaussian m S, x ≠ 0 :=
  multivariateGaussian_absolutelyContinuous hS m (by simp)

/-- **Every degenerate multivariate Gaussian law is singular.** A positive-semidefinite but
singular covariance carries the law on the proper affine subspace `m + range (CFC.sqrt S)`; any
other covariance makes the law a point mass. -/
theorem mutuallySingular_multivariateGaussian_volume (hS : ¬ S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m S ⟂ₘ (volume : Measure (EuclideanSpace ℝ ι)) := by
  -- over an empty index type every matrix is positive definite, so the index type is nonempty
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hS ⟨by ext i; exact isEmptyElim i,
      fun x hx => absurd (Finsupp.ext fun i => isEmptyElim i) hx⟩
  by_cases hSS : S.PosSemidef
  · have hdet0 : S.det = 0 := by
      by_contra hd
      exact hS (hSS.posDef_iff_det_ne_zero.mpr hd)
    set p : Submodule ℝ (EuclideanSpace ℝ ι) :=
      LinearMap.range (Matrix.toEuclideanLin S) with hp
    have hptop : p ≠ ⊤ :=
      (LinearMap.range_lt_top_of_det_eq_zero (by rw [LinearMap.det_toLpLin]; exact hdet0)).ne
    -- the law is carried by the proper affine subspace through `m` with direction `p`
    set A : AffineSubspace ℝ (EuclideanSpace ℝ ι) := AffineSubspace.mk' m p with hA
    have hAtop : A ≠ ⊤ := fun h => hptop <| by
      rw [← AffineSubspace.direction_mk' m p, ← hA, h, AffineSubspace.direction_top]
    have hAc : MeasurableSet (A : Set (EuclideanSpace ℝ ι))ᶜ :=
      A.isClosed_of_finiteDimensional.measurableSet.compl
    refine ⟨(A : Set (EuclideanSpace ℝ ι))ᶜ, hAc, ?_, ?_⟩
    · simpa only [hA, hp] using
        mem_ae_iff.mp (Filter.eventually_mem_set.mp (ae_mem_affineRange_multivariateGaussian m S))
    · rw [compl_compl]
      exact Measure.addHaar_affineSubspace volume A hAtop
  · rw [multivariateGaussian_of_not_posSemidef m hSS]
    exact mutuallySingular_dirac m volume

/-- A multivariate Gaussian law is absolutely continuous with respect to Lebesgue measure exactly
when its covariance is positive definite. -/
theorem multivariateGaussian_absolutelyContinuous_volume_iff {m : EuclideanSpace ℝ ι} :
    multivariateGaussian m S ≪ volume ↔ S.PosDef := by
  refine ⟨fun h ↦ ?_, fun hS ↦ multivariateGaussian_absolutelyContinuous hS m⟩
  by_contra hS
  exact IsProbabilityMeasure.ne_zero _ (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    h (mutuallySingular_multivariateGaussian_volume hS m))

/-- A degenerate multivariate Gaussian law has vanishing Radon–Nikodym derivative. -/
theorem rnDeriv_multivariateGaussian_of_not_posDef (hS : ¬ S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m S).rnDeriv volume =ᵐ[volume] 0 :=
  Measure.MutuallySingular.rnDeriv_ae_eq_zero
    (mutuallySingular_multivariateGaussian_volume hS m)

end TauCeti.Probability
