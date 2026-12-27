/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OwensT
public import TauCeti.Probability.Distributions.Gaussian.Sheppard

import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.Probability.Distributions.Affine
import TauCeti.Data.Fin.VecNotation
import TauCeti.Probability.Concentration.WeightedEventCount
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Standard bivariate normal laws and their distribution functions

A centred normal pair with unit variances and correlation `ρ` has the law
`multivariateGaussian 0 (corrMatrix2 ρ)` on `EuclideanSpace ℝ (Fin 2)`, where
`corrMatrix2 ρ = !![1, ρ; ρ, 1]` is the `2 × 2` correlation matrix. This matrix is positive
semidefinite exactly when `|ρ| ≤ 1`; otherwise Mathlib's `multivariateGaussian` is the point mass
at the mean, so every statement about the law assumes `|ρ| ≤ 1`.

For `|ρ| ≤ 1` and `s = √(1 - ρ ^ 2)`, the law is the image of the standard Gaussian of the plane
under `(x, z) ↦ (x, ρ x + s z)`, because `!![1, 0; ρ, s]` times its transpose is `corrMatrix2 ρ`.
Under this representation the two coordinates are the inner products of a standard Gaussian
vector with two unit vectors at inner product `ρ`. Tau Ceti's random-hyperplane formula
(`TauCeti.Probability.measureReal_stdGaussian_inner_neg_and_inner_nonneg`) then evaluates the
probability of each quadrant. This gives Sheppard's quadrant formula: both coordinates are
positive with probability `1/4 + arcsin ρ / (2π)`.

The bivariate normal distribution function `Φ₂(h, k; ρ) = P(X₀ ≤ h, X₁ ≤ k)` is
`bivariateNormalCdf ρ h k`. Write `φ` and `Φ` for the standard normal density and distribution
function. For `|ρ| < 1` the same representation, with independent coordinates `X` and `Z`,
conditions on `X = x`: the event `ρ x + s Z ≤ k` has probability `Φ((k - ρ x) / s)`, and Fubini's
theorem gives `Φ₂(h, k; ρ) = ∫_(-∞)^h φ(x) Φ((k - ρ x) / s) dx`. At `k = 0` the integrand is a
multiple of the standard skew-normal density with shape `-ρ / s`, whose distribution function is
given by Owen's `T` function
(`TauCeti.Probability.integral_Iic_two_mul_gaussianPDFReal_mul_cdf_gaussianReal`).
This gives Owen's formula `Φ₂(h, 0; ρ) = Φ(h) / 2 - T(h, -ρ / s)`.

At correlations `1` and `-1`, the second coordinate is `X` and `-X`, respectively.
The lower rectangle then reduces to `X ≤ min h k` or `-k ≤ X ≤ h`. These probabilities
attain the upper and lower Fréchet bounds, including when the interval is empty.

## Main definitions

* `TauCeti.Probability.corrMatrix2`: the correlation matrix `!![1, ρ; ρ, 1]`.
* `TauCeti.Probability.bivariateNormalCdf`: the bivariate normal distribution function
  `Φ₂(h, k; ρ)`.

## Main results

* `TauCeti.Probability.posSemidef_corrMatrix2_iff`: `corrMatrix2 ρ` is positive semidefinite
  if and only if `|ρ| ≤ 1`.
* `TauCeti.Probability.map_stdGaussian_eq_multivariateGaussian_corrMatrix2`: the standard
  bivariate normal law with correlation `ρ` is the image of the standard Gaussian of the plane
  under `(x, z) ↦ (x, ρ x + √(1 - ρ ^ 2) z)`.
* `TauCeti.Probability.map_prod_gaussianReal_eq_multivariateGaussian_corrMatrix2`: the same
  representation with `(x, z)` distributed as the product of two standard normal laws on `ℝ × ℝ`.
* `TauCeti.Probability.map_pair_multivariateGaussian`: for a positive semidefinite `C` with
  `C i i = C j j = 1`, the coordinates `(xᵢ, xⱼ)` of `multivariateGaussian 0 C` form a standard
  bivariate normal pair with correlation `C i j`.
* `TauCeti.Probability.measureReal_neg_pos_multivariateGaussian`: for such `C`,
  `P(xᵢ < 0 < xⱼ) = 1/4 - arcsin (C i j) / (2π)`.
* `TauCeti.Probability.integral_sum_indicator_neg_pos_multivariateGaussian`: for a positive
  semidefinite `C` with unit diagonal, the expected number of ordered pairs `(i, j)` with
  `xᵢ < 0 < xⱼ` is `∑ i, ∑ j, (1/4 - arcsin (C i j) / (2π))`.
* `TauCeti.Probability.measureReal_quadrant_multivariateGaussian`: Sheppard's quadrant formula
  `P(X₀ > 0, X₁ > 0) = 1/4 + arcsin ρ / (2π)`.
* `TauCeti.Probability.measureReal_neg_pos_quadrant_multivariateGaussian`: the mixed quadrant
  `P(X₀ < 0 < X₁) = 1/4 - arcsin ρ / (2π)`.
* `TauCeti.Probability.bivariateNormalCdf_zero_zero` gives Sheppard's formula for the closed
  lower quadrant at `|ρ| ≤ 1` by negation symmetry and the nullity of both axes.
* `TauCeti.Probability.bivariateNormalCdf_eq_integral`: for `|ρ| < 1`,
  `Φ₂(h, k; ρ) = ∫_(-∞)^h φ(x) Φ((k - ρ x) / √(1 - ρ ^ 2)) dx`.
* `TauCeti.Probability.bivariateNormalCdf_zero_right_eq_owensT`: Owen's formula
  `Φ₂(h, 0; ρ) = Φ(h) / 2 - T(h, -ρ / √(1 - ρ ^ 2))` for `|ρ| < 1`.
* `TauCeti.Probability.bivariateNormalCdf_zero`: at correlation `0`, `Φ₂(h, k; 0) = Φ(h) Φ(k)`.
* `TauCeti.Probability.bivariateNormalCdf_one` gives `Φ₂(h, k; 1) = Φ(min h k)`.
* `TauCeti.Probability.bivariateNormalCdf_neg_one` gives
  `Φ₂(h, k; -1) = max(Φ(h) + Φ(k) - 1, 0)`.

## References

* W. F. Sheppard, *On the calculation of the double integral expressing normal correlation*,
  Trans. Cambridge Philos. Soc. **19** (1900), 23–66.
* T. Koch and A. Lapidoth, *Increased capacity per unit-cost by oversampling*,
  arXiv:1008.5393v2, 2010, Proposition 2, eq. (11).
* C. Meyer, *The bivariate normal copula*, arXiv:0912.2816v1, 2009, eqs. (2.2)–(2.3) for the
  endpoint limits, (2.10) for the quadrant formula and (3.14) for Owen's formula.
* D. B. Owen, *Tables for computing bivariate normal probabilities*, Ann. Math. Statist. **27**
  (1956), 1075–1090.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The `2 × 2` correlation matrix `!![1, ρ; ρ, 1]` with off-diagonal entry `ρ`. It is positive
semidefinite exactly when `|ρ| ≤ 1` (`TauCeti.Probability.posSemidef_corrMatrix2_iff`). -/
def corrMatrix2 (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, ρ; ρ, 1]

/-- `corrMatrix2 ρ` as a matrix literal. -/
theorem corrMatrix2_def (ρ : ℝ) : corrMatrix2 ρ = !![1, ρ; ρ, 1] := (rfl)

/-- The diagonal entries of `corrMatrix2 ρ` are `1`. -/
@[simp]
theorem corrMatrix2_apply_self (ρ : ℝ) (i : Fin 2) : corrMatrix2 ρ i i = 1 := by
  fin_cases i <;> simp [corrMatrix2_def]

/-- The off-diagonal entries of `corrMatrix2 ρ` are `ρ`. -/
@[simp]
theorem corrMatrix2_apply_of_ne (ρ : ℝ) {i j : Fin 2} (hij : i ≠ j) : corrMatrix2 ρ i j = ρ := by
  fin_cases i <;> fin_cases j <;> simp_all [corrMatrix2_def]

/-- For `|ρ| ≤ 1`, the lower-triangular matrix `!![1, 0; ρ, √(1 - ρ ^ 2)]` is a square root
factor of `corrMatrix2 ρ`. -/
private theorem corrFactor_mul_transpose {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    !![1, 0; ρ, √(1 - ρ ^ 2)] * (!![1, 0; ρ, √(1 - ρ ^ 2)] : Matrix (Fin 2) (Fin 2) ℝ).transpose =
      corrMatrix2 ρ := by
  have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
    sq_sqrt (by nlinarith [abs_le.1 hρ])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, hs]

/-- The correlation matrix `corrMatrix2 ρ` is positive semidefinite if and only if `|ρ| ≤ 1`. -/
theorem posSemidef_corrMatrix2_iff {ρ : ℝ} : (corrMatrix2 ρ).PosSemidef ↔ |ρ| ≤ 1 := by
  have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) 1 ρ 1
  simp only [RCLike.ofReal_real_eq_id, id_eq, zero_le_one, mul_one, true_and] at h
  rw [corrMatrix2_def, h, sq_le_one_iff_abs_le_one]

/-- **The standard bivariate normal law as an image of the standard Gaussian.** For `|ρ| ≤ 1`,
if `(X, Z)` is a standard Gaussian vector of the plane, then `(X, ρ X + √(1 - ρ ^ 2) Z)` has the
law `multivariateGaussian 0 (corrMatrix2 ρ)`. -/
theorem map_stdGaussian_eq_multivariateGaussian_corrMatrix2 {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (fun x ↦ !₂[x 0, ρ * x 0 + √(1 - ρ ^ 2) * x 1]) =
      multivariateGaussian 0 (corrMatrix2 ρ) := by
  have h := map_affine_multivariateGaussian 0 Matrix.PosSemidef.one
    !![1, 0; ρ, √(1 - ρ ^ 2)] 0
  rw [multivariateGaussian_zero_one, Matrix.mul_one, corrFactor_mul_transpose hρ] at h
  convert h using 2
  · ext x i
    fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  · simp

/-- The principal `2 × 2` submatrix on the indices `i, j` of a positive semidefinite matrix with
`C i i = C j j = 1` is `corrMatrix2 (C i j)`. -/
private theorem submatrix_pair_eq_corrMatrix2 {ι : Type*} {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {i j : ι} (hi : C i i = 1) (hj : C j j = 1) :
    C.submatrix ![i, j] ![i, j] = corrMatrix2 (C i j) := by
  have hji : C j i = C i j := hC.isHermitian.isSymm.apply i j
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hi, hj, hji]

/-- **Pairs of coordinates of a Gaussian vector with unit variances.** If `C` is positive
semidefinite with `C i i = C j j = 1`, then under `multivariateGaussian 0 C` the pair of
coordinates `(x i, x j)` is a centred normal pair with unit variances and correlation `C i j`. The
indices may coincide: the pair `(x i, x i)` has correlation `1`. -/
theorem map_pair_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {i j : ι} (hi : C i i = 1) (hj : C j j = 1) :
    (multivariateGaussian 0 C).map (fun x ↦ !₂[x i, x j]) =
      multivariateGaussian 0 (corrMatrix2 (C i j)) := by
  have h := map_comp_multivariateGaussian 0 hC ![i, j]
  rw [submatrix_pair_eq_corrMatrix2 hC hi hj] at h
  convert h using 2
  · funext x
    exact congrArg (WithLp.toLp 2) (Matrix.comp_vec2 x.ofLp i j).symm
  · ext
    simp

/-- Under the standard bivariate normal law with correlation `ρ`, `|ρ| ≤ 1`, the line
`{x₁ = 0}` is null, so the events `p x ∧ 0 < x₁` and `p x ∧ 0 ≤ x₁` have the same probability. -/
private theorem measureReal_and_pos_eq_and_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2) → Prop) :
    (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | p x ∧ 0 < x 1} =
      (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | p x ∧ 0 ≤ x 1} := by
  have hae := ae_eval_ne_multivariateGaussian (posSemidef_corrMatrix2_iff.2 hρ) 0
    (i := 1) (by simp) 0
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hae.mono fun x hx ↦ ?_))
  simp only [mem_ofPred_eq]
  exact and_congr_right fun _ ↦ hx.symm.le_iff_lt.symm

/-- For `|ρ| ≤ 1` and `c = ±1`, the standard bivariate normal law with correlation `ρ` gives the
event `c X₀ < 0 ≤ X₁` the probability `arccos (c ρ) / (2π)`. This is the random-hyperplane formula
for the unit vectors `c e₀` and `ρ e₀ + √(1 - ρ ^ 2) e₁`. -/
private theorem measureReal_mul_neg_and_nonneg_multivariateGaussian {ρ c : ℝ} (hρ : |ρ| ≤ 1)
    (hc : |c| = 1) :
    (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | c * x 0 < 0 ∧ 0 ≤ x 1} =
      arccos (c * ρ) / (2 * π) := by
  have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt (by nlinarith [abs_le.1 hρ])
  have hc2 : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
  have hu : ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp [Fin.sum_univ_two, hc2]
  have hv : ‖(!₂[ρ, √(1 - ρ ^ 2)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp [hs]
  have h := measureReal_stdGaussian_inner_neg_and_inner_nonneg hu hv
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | c * x 0 < 0 ∧ 0 ≤ x 1} :=
    (measurableSet_lt (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x 0)
      measurable_const).inter
      (measurableSet_le measurable_const
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1))
  rw [← map_stdGaussian_eq_multivariateGaussian_corrMatrix2 hρ,
    map_measureReal_apply (by fun_prop) hmeas]
  convert h using 2
  · ext x
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  · simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- **The mixed quadrant of a standard bivariate normal law.** For `|ρ| ≤ 1`, a centred normal
pair `(X₀, X₁)` with unit variances and correlation `ρ` satisfies
`P(X₀ < 0 < X₁) = 1/4 - arcsin ρ / (2π)`. -/
theorem measureReal_neg_pos_quadrant_multivariateGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | x 0 < 0 ∧ 0 < x 1} =
      1 / 4 - arcsin ρ / (2 * π) := by
  have h := measureReal_mul_neg_and_nonneg_multivariateGaussian hρ (c := 1) abs_one
  simp only [one_mul] at h
  rw [measureReal_and_pos_eq_and_nonneg hρ, h, arccos_eq_pi_div_two_sub_arcsin]
  field_simp
  ring

/-- **The mixed quadrant for a pair of coordinates.** If `C` is positive semidefinite with
`C i i = C j j = 1`, then under `multivariateGaussian 0 C` the coordinates `i` and `j` satisfy
`P(xᵢ < 0 < xⱼ) = 1/4 - arcsin (C i j) / (2π)`. For `i = j` both sides vanish. -/
theorem measureReal_neg_pos_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {i j : ι} (hi : C i i = 1) (hj : C j j = 1) :
    (multivariateGaussian 0 C).real {x | x i < 0 ∧ 0 < x j} =
      1 / 4 - arcsin (C i j) / (2 * π) := by
  have hρ : |C i j| ≤ 1 := by simpa using hC.norm_le_one_of_apply_self_eq_one hi hj
  rw [← measureReal_neg_pos_quadrant_multivariateGaussian hρ,
    ← map_pair_multivariateGaussian hC hi hj,
    map_measureReal_apply (by fun_prop) (EuclideanSpace.measurableSet_setOf_neg_and_pos 0 1)]
  simp

/-- **The expected number of mixed-sign pairs.** If `C` is positive semidefinite with unit
diagonal, then under `multivariateGaussian 0 C` the expected number of ordered pairs `(i, j)` of
coordinates with `xᵢ < 0 < xⱼ` is given by the mixed quadrant formula for each pair,
`∑ i, ∑ j, (1/4 - arcsin (C i j) / (2π))`. -/
theorem integral_sum_indicator_neg_pos_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hdiag : ∀ i, C i i = 1) :
    ∫ x, ∑ i, ∑ j, {y : EuclideanSpace ℝ ι | y i < 0 ∧ 0 < y j}.indicator 1 x
      ∂multivariateGaussian 0 C = ∑ i, ∑ j, (1 / 4 - arcsin (C i j) / (2 * π)) := by
  have h := Finset.univ.integral_weightedEventCount Finset.univ (fun _ ↦ (1 : ℝ))
    (μ := multivariateGaussian 0 C) (E := fun i j ↦ {y : EuclideanSpace ℝ ι | y i < 0 ∧ 0 < y j})
    fun i _ j _ ↦ (EuclideanSpace.measurableSet_setOf_neg_and_pos i j).nullMeasurableSet
  simp only [Finset.weightedEventCount_eq_sum_indicator, one_mul] at h
  rw [Pi.one_def, h]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    measureReal_neg_pos_multivariateGaussian hC (hdiag i) (hdiag j)

/-- **Sheppard's quadrant formula.** For `|ρ| ≤ 1`, a centred normal pair `(X₀, X₁)` with unit
variances and correlation `ρ` has both coordinates positive with probability
`1/4 + arcsin ρ / (2π)`. -/
theorem measureReal_quadrant_multivariateGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | 0 < x 0 ∧ 0 < x 1} =
      1 / 4 + arcsin ρ / (2 * π) := by
  have h := measureReal_mul_neg_and_nonneg_multivariateGaussian hρ (c := -1) (by simp)
  simp only [neg_mul, one_mul, neg_lt_zero] at h
  rw [measureReal_and_pos_eq_and_nonneg hρ, h, arccos_neg, arccos_eq_pi_div_two_sub_arcsin]
  field_simp
  ring

/-! ### The bivariate normal distribution function -/

/-- The **bivariate normal distribution function** `Φ₂(h, k; ρ) = P(X₀ ≤ h, X₁ ≤ k)` for a
centred normal pair `(X₀, X₁)` with unit variances and correlation `ρ`, that is, under
`multivariateGaussian 0 (corrMatrix2 ρ)`. It is meaningful for `|ρ| ≤ 1`; for `|ρ| > 1`, Mathlib's
convention makes the law the point mass at `0`. -/
def bivariateNormalCdf (ρ h k : ℝ) : ℝ :=
  (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | x 0 ≤ h ∧ x 1 ≤ k}

/-- `bivariateNormalCdf ρ h k` as a probability under `multivariateGaussian 0 (corrMatrix2 ρ)`. -/
theorem bivariateNormalCdf_def (ρ h k : ℝ) :
    bivariateNormalCdf ρ h k =
      (multivariateGaussian 0 (corrMatrix2 ρ)).real {x | x 0 ≤ h ∧ x 1 ≤ k} := (rfl)

/-- For `|ρ| ≤ 1`, the lower closed quadrant has Sheppard's upper open quadrant probability. -/
theorem bivariateNormalCdf_zero_zero {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateNormalCdf ρ 0 0 = 1 / 4 + arcsin ρ / (2 * π) := by
  rw [bivariateNormalCdf_def, ← measureReal_quadrant_multivariateGaussian hρ]
  conv_rhs =>
    rw [← Measure.map_neg_eq_self (multivariateGaussian 0 (corrMatrix2 ρ)),
      map_measureReal_apply measurable_neg (by measurability)]
  have hC := posSemidef_corrMatrix2_iff.mpr hρ
  refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
  filter_upwards [ae_eval_ne_multivariateGaussian hC 0 (i := 0) (by simp) 0,
    ae_eval_ne_multivariateGaussian hC 0 (i := 1) (by simp) 0] with x hx hy
  simp [hx.le_iff_lt, hy.le_iff_lt]

/-- **The standard bivariate normal law from two independent standard normals.** For `|ρ| ≤ 1`,
if `X` and `Z` are independent standard normal variables, then `(X, ρ X + √(1 - ρ ^ 2) Z)` has the
law `multivariateGaussian 0 (corrMatrix2 ρ)`. -/
theorem map_prod_gaussianReal_eq_multivariateGaussian_corrMatrix2 {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ !₂[p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2]) =
      multivariateGaussian 0 (corrMatrix2 ρ) := by
  rw [← map_stdGaussian_eq_multivariateGaussian_corrMatrix2 hρ, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop),
    ← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f ↦ Measure.map f _) (funext fun p ↦ ?_)
  ext i
  fin_cases i <;> simp

/-- **The bivariate normal distribution function as a one-dimensional integral.** For
`|ρ| < 1`, `Φ₂(h, k; ρ) = ∫_(-∞)^h φ(x) Φ((k - ρ x) / √(1 - ρ ^ 2)) dx`, where `φ` and `Φ` are the
standard normal density and distribution function. -/
theorem bivariateNormalCdf_eq_integral {ρ : ℝ} (hρ : |ρ| < 1) (h k : ℝ) :
    bivariateNormalCdf ρ h k =
      ∫ x in Iic h, gaussianPDFReal 0 1 x *
        cdf (gaussianReal 0 1) ((k - ρ * x) / √(1 - ρ ^ 2)) := by
  set s := √(1 - ρ ^ 2) with hs_def
  have hs : 0 < s := sqrt_pos.2 (by nlinarith [abs_lt.1 hρ])
  have hA : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ h ∧ x 1 ≤ k} :=
    (measurableSet_le (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
        measurable_const)
  -- In the coordinates `(x, z)` of two independent standard normals, the event becomes
  -- `B = {x ≤ h, ρ x + s z ≤ k}`.
  set B : Set (ℝ × ℝ) := {p | p.1 ≤ h ∧ ρ * p.1 + s * p.2 ≤ k}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ρ * p.1 + s * p.2)
        measurable_const)
  have hpre : (fun p : ℝ × ℝ ↦ !₂[p.1, ρ * p.1 + s * p.2]) ⁻¹'
      {x | x 0 ≤ h ∧ x 1 ≤ k} = B := by
    ext p
    simp [B]
  -- The section of `B` over `x` is `{z ≤ (k - ρ x) / s}` when `x ≤ h`, and empty otherwise.
  set g : ℝ → ℝ := (Iic h).indicator fun x ↦ cdf (gaussianReal 0 1) ((k - ρ * x) / s)
  have hslice (x : ℝ) : (gaussianReal 0 1).real (Prod.mk x ⁻¹' B) = g x := by
    by_cases hx : x ≤ h
    · have hBx : Prod.mk x ⁻¹' B = (fun z ↦ ρ * x + s * z) ⁻¹' Iic k := by
        ext z
        simp [B, hx]
      rw [hBx, ← Measure.cdf_map _ _ (by fun_prop), cdf_map_affine_of_pos hs]
      simp [g, hx]
    · have hBx : Prod.mk x ⁻¹' B = ∅ := by
        ext z
        simp [B, hx]
      simp [g, hx, hBx]
  rw [bivariateNormalCdf_def, ← map_prod_gaussianReal_eq_multivariateGaussian_corrMatrix2 hρ.le,
    map_measureReal_apply (by fun_prop) hA, ← hs_def, hpre, measureReal_def,
    Measure.prod_apply hB, ← integral_toReal (measurable_measure_prodMk_left hB).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  simp_rw [← measureReal_def, hslice, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator measurableSet_Iic]
  simp [g, indicator_mul_right]

/-- **Owen's formula on the line `k = 0`.** For `|ρ| < 1` and real `h`,
`Φ₂(h, 0; ρ) = Φ(h) / 2 - T(h, -ρ / √(1 - ρ ^ 2))`, where `T` is Owen's `T` function. -/
theorem bivariateNormalCdf_zero_right_eq_owensT {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCdf ρ h 0 =
      cdf (gaussianReal 0 1) h / 2 - Real.owensT h (-ρ / √(1 - ρ ^ 2)) := by
  have hint : (fun x ↦ gaussianPDFReal 0 1 x *
      cdf (gaussianReal 0 1) ((0 - ρ * x) / √(1 - ρ ^ 2))) = fun x ↦
      2⁻¹ * (2 * gaussianPDFReal 0 1 x * cdf (gaussianReal 0 1) (-ρ / √(1 - ρ ^ 2) * x)) := by
    funext x
    have harg : (0 - ρ * x) / √(1 - ρ ^ 2) = -ρ / √(1 - ρ ^ 2) * x := by ring
    rw [harg]
    ring
  rw [bivariateNormalCdf_eq_integral hρ, hint, integral_const_mul,
    integral_Iic_two_mul_gaussianPDFReal_mul_cdf_gaussianReal]
  ring

/-- **Independence at correlation zero.** `Φ₂(h, k; 0) = Φ(h) Φ(k)`. -/
@[simp]
theorem bivariateNormalCdf_zero (h k : ℝ) :
    bivariateNormalCdf 0 h k = cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) k := by
  rw [bivariateNormalCdf_eq_integral (by simp), cdf_eq_real (gaussianReal 0 1) h,
    measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero, ← integral_mul_const]
  simp

/-- At `|ρ| = 1`, the lower rectangle has probability `P(X ≤ h ∧ ρ X ≤ k)` for a
standard normal variable `X`. -/
private theorem bivariateNormalCdf_of_abs_eq_one {ρ : ℝ} (hρ : |ρ| = 1) (h k : ℝ) :
    bivariateNormalCdf ρ h k = (gaussianReal 0 1).real {x | x ≤ h ∧ ρ * x ≤ k} := by
  have hs : ρ ^ 2 = 1 := by rw [← sq_abs, hρ, one_pow]
  -- The coefficient of the independent second normal vanishes.
  rw [bivariateNormalCdf_def, ← map_prod_gaussianReal_eq_multivariateGaussian_corrMatrix2 hρ.le,
    map_measureReal_apply (by fun_prop) (by measurability),
    ← (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).measureReal_preimage
      (MeasurableSet.nullMeasurableSet (by measurability))]
  refine congrArg (Measure.real _) (Set.ext fun p ↦ ?_)
  simp [hs]

/-- Perfect positive correlation gives the upper Fréchet bound. -/
@[simp]
theorem bivariateNormalCdf_one (h k : ℝ) :
    bivariateNormalCdf 1 h k = cdf (gaussianReal 0 1) (min h k) := by
  rw [bivariateNormalCdf_of_abs_eq_one abs_one, cdf_eq_real]
  exact congrArg (Measure.real _) (Set.ext fun x ↦ by simp [le_min_iff])

/-- Perfect negative correlation gives the lower Fréchet bound. -/
@[simp]
theorem bivariateNormalCdf_neg_one (h k : ℝ) :
    bivariateNormalCdf (-1) h k =
      max (cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) k - 1) 0 := by
  have he : {x : ℝ | x ≤ h ∧ -1 * x ≤ k} = Icc (-k) h := by
    ext x
    simp [neg_le, and_comm]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [bivariateNormalCdf_of_abs_eq_one (by simp), he, measureReal_congr Ioc_ae_eq_Icc.symm,
    measureReal_def]
  -- The Stieltjes formula also handles an empty interval by taking the positive part.
  conv_lhs => rw [← measure_cdf (gaussianReal 0 1), StieltjesFunction.measure_Ioc]
  rw [ENNReal.toReal_ofReal', cdf_gaussianReal_zero_one_neg, sub_sub_eq_add_sub]

end TauCeti.Probability
