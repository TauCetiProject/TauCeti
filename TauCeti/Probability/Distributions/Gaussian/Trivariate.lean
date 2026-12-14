/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Bivariate

import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The trivariate normal orthant probability

Let `C` be a positive semidefinite `3 × 3` matrix with unit diagonal, so that
`multivariateGaussian 0 C` is the law of a centred normal vector `(X₀, X₁, X₂)` with unit
variances and correlations `C i j`. This file proves the classical closed form of its orthant
probability,

  `P(X₀ > 0, X₁ > 0, X₂ > 0) = 1/8 + (arcsin C₀₁ + arcsin C₀₂ + arcsin C₁₂) / (4π)`.

The matrix `C` may be singular.

The proof reduces to Sheppard's quadrant formula for pairs of coordinates
(`TauCeti.Probability.measureReal_neg_pos_multivariateGaussian`). Almost surely no coordinate
vanishes. Off that null set, if `N` coordinates are negative and `3 - N` are positive, then
exactly `N (3 - N)` ordered pairs `(i, j)` satisfy `Xᵢ < 0 < Xⱼ`. This count is `0` when all
signs agree and `2` otherwise. Taking expectations gives the probability that all signs agree,
and the law is invariant under negation, so the events "all positive" and "all negative" have
the same probability.

## Main results

* `TauCeti.Probability.measureReal_orthant_multivariateGaussian_fin_three`: the trivariate
  orthant formula.

## References

* F. N. David, *A note on the evaluation of the multivariate normal integral*, Biometrika **40**
  (1953), 458–459.
* T. Koch and A. Lapidoth, *Increased capacity per unit-cost by oversampling*,
  arXiv:1008.5393v2, 2010, Proposition 3, eq. (12).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

/-- If no coordinate of `x : ℝ³` vanishes, then `x` has all coordinates positive or all negative
exactly when no ordered pair `(i, j)` has `xᵢ < 0 < xⱼ`; otherwise exactly two such pairs exist.
In indicator form: the indicators of the two orthants add up to one minus half the number of
such pairs. -/
private theorem indicator_orthant_add_indicator_orthant_neg (x : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ i, x i ≠ 0) :
    {y : EuclideanSpace ℝ (Fin 3) | ∀ i, 0 < y i}.indicator 1 x +
        {y : EuclideanSpace ℝ (Fin 3) | ∀ i, y i < 0}.indicator 1 x =
      (1 : ℝ) -
        (∑ i, ∑ j, {y : EuclideanSpace ℝ (Fin 3) | y i < 0 ∧ 0 < y j}.indicator 1 x) / 2 := by
  rcases (hx 0).lt_or_gt with h0 | h0 <;> rcases (hx 1).lt_or_gt with h1 | h1 <;>
    rcases (hx 2).lt_or_gt with h2 | h2 <;>
    simp only [Fin.sum_univ_three] <;>
    simp [Fin.forall_fin_succ, h0, h1, h2, h0.not_gt, h1.not_gt, h2.not_gt]

/-- The set where the `i`-th coordinate is negative and the `j`-th is positive is measurable. -/
private theorem measurableSet_neg_pos {ι : Type*} (i j : ι) :
    MeasurableSet {x : EuclideanSpace ℝ ι | x i < 0 ∧ 0 < x j} :=
  (measurableSet_lt (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ x i)
    measurable_const).inter
    (measurableSet_lt measurable_const (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ x j))

/-- The expected number of ordered pairs `(i, j)` of coordinates with `xᵢ < 0 < xⱼ`, under a
centred Gaussian law with unit variances, is given by Sheppard's formula for each pair. -/
private theorem integral_sum_indicator_neg_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hdiag : ∀ i, C i i = 1) :
    ∫ x, ∑ i, ∑ j, {y : EuclideanSpace ℝ ι | y i < 0 ∧ 0 < y j}.indicator 1 x
      ∂multivariateGaussian 0 C = ∑ i, ∑ j, (1 / 4 - arcsin (C i j) / (2 * π)) := by
  have hI (i j : ι) : Integrable
      ({y : EuclideanSpace ℝ ι | y i < 0 ∧ 0 < y j}.indicator (1 : EuclideanSpace ℝ ι → ℝ))
      (multivariateGaussian 0 C) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_neg_pos i j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hI i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_one (measurableSet_neg_pos i j),
    measureReal_neg_pos_multivariateGaussian hC hdiag]

/-- **The trivariate normal orthant probability.** If `C` is a positive semidefinite `3 × 3`
matrix with unit diagonal, the centred normal vector with covariance `C` has all coordinates
positive with probability `1/8 + (arcsin C₀₁ + arcsin C₀₂ + arcsin C₁₂) / (4π)`. -/
theorem measureReal_orthant_multivariateGaussian_fin_three {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : C.PosSemidef) (hdiag : ∀ i, C i i = 1) :
    (multivariateGaussian 0 C).real {x | ∀ i, 0 < x i} =
      1 / 8 + (arcsin (C 0 1) + arcsin (C 0 2) + arcsin (C 1 2)) / (4 * π) := by
  have hpos : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | ∀ i, 0 < x i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (by fun_prop)
  have hneg : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | ∀ i, x i < 0} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (by fun_prop) measurable_const
  -- The law is invariant under negation, so both orthants have the same probability.
  have hsymm : (multivariateGaussian 0 C).real {x | ∀ i, x i < 0} =
      (multivariateGaussian 0 C).real {x | ∀ i, 0 < x i} := by
    have h := map_measureReal_apply (μ := multivariateGaussian 0 C) measurable_neg hpos
    rw [IsGaussian.map_neg_eq_self _ (by simp [integral_id_multivariateGaussian])] at h
    rw [h]
    congr 1
    ext x
    simp
  -- Almost surely no coordinate vanishes, since each coordinate has law `N(0, 1)`.
  have hae : ∀ᵐ x ∂multivariateGaussian 0 C, ∀ i, x i ≠ 0 :=
    ae_all_iff.2 fun i ↦ ae_apply_ne_multivariateGaussian hC 0 (by simp [hdiag]) 0
  -- Integrate the pointwise counting identity.
  have hint := integral_congr_ae (μ := multivariateGaussian 0 C)
    (hae.mono fun x hx ↦ indicator_orthant_add_indicator_orthant_neg x hx)
  have hI (s : Set (EuclideanSpace ℝ (Fin 3))) (hs : MeasurableSet s) :
      Integrable (s.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) (multivariateGaussian 0 C) :=
    (integrable_const (1 : ℝ)).indicator hs
  have hIsum : Integrable (fun x ↦ ∑ i, ∑ j,
      {y : EuclideanSpace ℝ (Fin 3) | y i < 0 ∧ 0 < y j}.indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x) (multivariateGaussian 0 C) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      hI _ (measurableSet_neg_pos i j)
  rw [integral_add (hI _ hpos) (hI _ hneg), integral_sub (integrable_const 1) (hIsum.div_const 2),
    integral_div, integral_sum_indicator_neg_pos hC hdiag, integral_indicator_one hpos,
    integral_indicator_one hneg, hsymm, integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
  have h10 : C 1 0 = C 0 1 := hC.isHermitian.isSymm.apply 0 1
  have h20 : C 2 0 = C 0 2 := hC.isHermitian.isSymm.apply 0 2
  have h21 : C 2 1 = C 1 2 := hC.isHermitian.isSymm.apply 1 2
  have hone : arcsin 1 / (2 * π) = 1 / 4 := by
    rw [arcsin_one]
    field_simp
    norm_num
  simp only [Fin.sum_univ_three, hdiag, h10, h20, h21, hone] at hint
  linear_combination hint / 2

end TauCeti.Probability
