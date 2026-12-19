/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Coordinate
public import TauCeti.Probability.GaussianMarkov.Improper
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Gaussian conditional specifications

A Gaussian conditional autoregression on a finite set of sites `S` prescribes the full
conditionals `x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C_{ij} (x_j - μ_j), κ_i)` with regression
coefficients `C` (zero diagonal) and conditional variances `κ`. With `M = diag(κ)` and the
precision matrix `Q = M⁻¹ (1 - C)`, the joint law `N(μ, (1 - C)⁻¹ M)` has exactly these full
conditionals whenever `Q` is positive definite: then `(1 - C)⁻¹ M = Q⁻¹`, and completing the
square in `x_i` gives conditional precision `Q_{ii} = κ_i⁻¹` and conditional mean
`μ_i - Q_{ii}⁻¹ ∑_{j ≠ i} Q_{ij} (x_j - μ_j)`. The completion of the square is
`TauCeti.fullConditional_improperDensity`, since for positive definite `Q` the improper density
of `Q` is the Gaussian density of covariance `Q⁻¹`.

## Main definitions

* `TauCeti.gaussianDensity μ V`: the density of `N(μ, V)` on `S → ℝ`, as a function with values
  in `ℝ≥0`.
* `TauCeti.HasGaussianFullConditionals π μ C κ`: the full conditionals of `π` with respect to
  Lebesgue measure are `N(μ_i + ∑_{j ≠ i} C_{ij} (x_j - μ_j), κ_i)`.

## Main results

* `TauCeti.gaussianDensity_inv_eq_improperDensity`: for invertible `Q`, the Gaussian
  density of covariance `Q⁻¹` is the improper density of precision `Q`.
* `TauCeti.withDensity_gaussianDensity`: for positive definite `V`, Lebesgue measure with density
  `gaussianDensity μ V` is the Gaussian law `N(μ, V)`.
* `TauCeti.hasGaussianFullConditionals_gaussianDensity`: **conditional autoregression**; if
  `C` has zero diagonal and `diag(κ)⁻¹ (1 - C)` is positive definite, then `N(μ, (1 - C)⁻¹ diag(κ))`
  has the Gaussian full conditionals with coefficients `C` and variances `κ`, and its density is
  that of Mathlib's `multivariateGaussian` read in coordinates.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, (4.9)–(4.11), p. 201.
* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.6, pp. 28–29.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, (1.25)–(1.26),
  pp. 35–36.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The density of the Gaussian law `N(μ, V)` on `S → ℝ` with respect to Lebesgue measure: Tau
Ceti's multivariate Gaussian density read in coordinates. It is a density of `N(μ, V)` only for
positive definite `V` (`TauCeti.withDensity_gaussianDensity`). -/
def gaussianDensity (μ : S → ℝ) (V : Matrix S S ℝ) (x : S → ℝ) : ℝ≥0 :=
  (Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) V (WithLp.toLp 2 x)).toNNReal

/-- Unfolding `gaussianDensity`. -/
theorem gaussianDensity_def (μ : S → ℝ) (V : Matrix S S ℝ) (x : S → ℝ) :
    gaussianDensity μ V x =
      (Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) V (WithLp.toLp 2 x)).toNNReal :=
  (rfl)

/-- For invertible `Q`, the Gaussian density of covariance `Q⁻¹` is the improper density of
precision `Q`: the rank of `Q` is the number of sites and its generalized determinant is its
determinant. If `det Q < 0`, both sides are zero, since `√(det Q)` and the real power
`(det Q⁻¹)^{-1/2}` are zero by convention. -/
theorem gaussianDensity_inv_eq_improperDensity (μ : S → ℝ) {Q : Matrix S S ℝ}
    (hQ : Q.det ≠ 0) : gaussianDensity μ Q⁻¹ = improperDensity μ Q := by
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have hrank : Q.rank = Fintype.card S := rank_of_isUnit Q ((isUnit_iff_isUnit_det Q).2 hunit)
  -- `(det Q⁻¹)^{-1/2} = (det Q)^{1/2}`, both sides vanishing when `det Q < 0`
  have hpow : Q⁻¹.det ^ (-(1 : ℝ) / 2) = Real.sqrt (pseudoDet Q) := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', pseudoDet_eq_det hQ]
    rcases hQ.lt_or_gt with hneg | hpos
    · -- for `t < 0`, `t ^ y = exp (log t * y) cos (y π)`, and `cos (-π / 2) = 0`
      have hcos : Real.cos (-(1 : ℝ) / 2 * Real.pi) = 0 := by
        rw [show -(1 : ℝ) / 2 * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg,
          Real.cos_pi_div_two]
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le, Real.rpow_def_of_neg (inv_lt_zero.2 hneg), hcos,
        mul_zero]
    · rw [Real.inv_rpow hpos.le, neg_div, Real.rpow_neg hpos.le, inv_inv, Real.sqrt_eq_rpow,
        one_div]
  funext x
  rw [gaussianDensity_def, improperDensity_def, Probability.multivariateGaussianPDFReal_toLp,
    nonsing_inv_nonsing_inv Q hunit, hrank, hpow]

/-- For positive definite `V`, Lebesgue measure on `S → ℝ` with density `gaussianDensity μ V` is
the Gaussian law `N(μ, V)`, Mathlib's `multivariateGaussian` read in coordinates. -/
theorem withDensity_gaussianDensity (μ : S → ℝ) {V : Matrix S S ℝ} (hV : V.PosDef) :
    (volume : Measure (S → ℝ)).withDensity (fun x ↦ (gaussianDensity μ V x : ℝ≥0∞)) =
      Probability.gaussianLaw μ V := by
  simp_rw [Probability.gaussianLaw_eq_withDensity μ hV, gaussianDensity_def,
    ENNReal.ofNNReal_toNNReal, Probability.multivariateGaussianPDFReal_toLp]

/-- `π` has the **Gaussian full conditionals**
`x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C_{ij} (x_j - μ_j), κ_i)` with respect to Lebesgue measure. -/
def HasGaussianFullConditionals (π : (S → ℝ) → ℝ≥0) (μ : S → ℝ) (C : Matrix S S ℝ)
    (κ : S → ℝ≥0) : Prop :=
  ∀ i x, fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume) π i x =
    gaussianPDF (μ i + ∑ j ∈ univ.erase i, C i j * (x j - μ j)) (κ i)

/-- Unfolding `HasGaussianFullConditionals`. -/
theorem hasGaussianFullConditionals_iff {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ} {C : Matrix S S ℝ}
    {κ : S → ℝ≥0} :
    HasGaussianFullConditionals π μ C κ ↔ ∀ i x,
      fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume) π i x =
        gaussianPDF (μ i + ∑ j ∈ univ.erase i, C i j * (x j - μ j)) (κ i) :=
  Iff.rfl

/-- **Conditional autoregression.** If `C` has zero diagonal and the precision matrix
`diag(κ)⁻¹ (1 - C)` is positive definite, then the law `N(μ, (1 - C)⁻¹ diag(κ))` has the Gaussian
full conditionals with coefficients `C` and variances `κ`, and Lebesgue measure with its density
is the image of Mathlib's `multivariateGaussian` under `WithLp.ofLp`. Positive definiteness forces
every `κ i` to be positive. -/
theorem hasGaussianFullConditionals_gaussianDensity (μ : S → ℝ) {C : Matrix S S ℝ}
    {κ : S → ℝ≥0} (hC : ∀ i, C i i = 0)
    (hQ : ((diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)).PosDef) :
    HasGaussianFullConditionals
        (gaussianDensity μ ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ))) μ C κ ∧
      (volume : Measure (S → ℝ)).withDensity
          (fun x ↦ (gaussianDensity μ ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ)) x : ℝ≥0∞)) =
        (multivariateGaussian (WithLp.toLp 2 μ)
          ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ))).map WithLp.ofLp := by
  set Q := (diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C) with hQdef
  -- A zero variance would make `diag(κ)` singular, its inverse zero, and `Q` zero.
  have hκ (i : S) : (κ i : ℝ) ≠ 0 := by
    intro h0
    have hsing : ¬IsUnit (diagonal fun i ↦ (κ i : ℝ)).det := by
      rw [det_diagonal, isUnit_iff_ne_zero, not_not]
      exact Finset.prod_eq_zero (mem_univ i) h0
    simpa [hQdef, nonsing_inv_apply_not_isUnit _ hsing] using hQ.diag_pos (i := i)
  have hMunit : IsUnit (diagonal fun i ↦ (κ i : ℝ)).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hκ i
  have hV : (1 - C)⁻¹ * diagonal (fun i ↦ (κ i : ℝ)) = Q⁻¹ := by
    rw [hQdef, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hMunit]
  have hentry (i j : S) : Q i j = (κ i : ℝ)⁻¹ * (1 - C) i j := by
    rw [hQdef, inv_diagonal_of_ne_zero hκ, diagonal_mul, Pi.inv_apply]
  rw [hV]
  refine ⟨fun i x ↦ ?_, by rw [withDensity_gaussianDensity μ hQ.inv, Probability.gaussianLaw_def]⟩
  rw [gaussianDensity_inv_eq_improperDensity μ hQ.det_pos.ne',
    fullConditional_improperDensity μ hQ.posSemidef, hentry, Matrix.sub_apply, one_apply_eq, hC,
    sub_zero, mul_one, inv_inv, Real.toNNReal_coe]
  congr 1
  rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hentry, Matrix.sub_apply, one_apply_ne (Finset.ne_of_mem_erase hj).symm]
  field_simp [hκ i]
  ring

end TauCeti
