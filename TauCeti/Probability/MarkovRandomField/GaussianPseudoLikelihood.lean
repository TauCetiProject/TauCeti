/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.MarkovRandomField.Coding
import TauCeti.Probability.Distributions.Gaussian.Likelihood

/-!
# Maximum pseudolikelihood for the one-parameter Gaussian conditional autoregression

Let `S` be a finite set of sites and `W` a real matrix of weights. The one-parameter Gaussian
conditional autoregression has the full conditionals `x_i ∣ x_{-i} ~ N(b (W x)_i, k)`, with
parameters `b ∈ ℝ` and `k > 0`; for these to be full conditionals `W` must have zero diagonal. Its
pseudolikelihood at a configuration `x` is the product of the densities
`∏ i, gaussianPDFReal (b (W x)_i) k (x i)`. Unlike the likelihood, it does not contain the
determinant of the precision matrix, and it has an explicit maximizer, that of the least-squares
regression of `x` on `W x`:
`b̂ = ⟨x, W x⟩ / ⟨W x, W x⟩`, `k̂ = (⟨x, x⟩ - ⟨x, W x⟩² / ⟨W x, W x⟩) / |S|`.

## Main results

* `TauCeti.pseudoLikelihood_eq_ofReal_prod_gaussianPDFReal`: the pseudolikelihood of a density with
  Gaussian full conditionals is the product of the real Gaussian densities.
* `TauCeti.gaussianCAR_pseudoLikelihood_le_max`: `(b̂, k̂)` maximizes the product of the Gaussian
  densities over all `b` and `k`, and is the only maximizer, provided that `x` is not a multiple of
  `W x` and `W x ≠ 0`. The zero diagonal of `W` is not needed for this.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, p. 193. The variance
  estimator printed there has `xᵀ W x` in place of the denominator `xᵀ W² x`, which is
  `⟨W x, W x⟩` for symmetric `W`.
* J. Besag, *Spatial interaction and the statistical analysis of lattice systems*, Journal of the
  Royal Statistical Society, Series B 36 (1974), 192–236, for conditional autoregressions.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal

namespace TauCeti

variable {S : Type*}

/-- If the full conditional at each site `i` of the window `D`, evaluated at `x i`, is the density
of `N(m i, v i)` there, then the pseudolikelihood over `D` at `x` is the product of these Gaussian
densities. -/
theorem pseudoLikelihood_eq_ofReal_prod_gaussianPDFReal [DecidableEq S] {π : (S → ℝ) → ℝ≥0}
    {D : Finset S} {x m : S → ℝ} {v : S → ℝ≥0}
    (h : ∀ i ∈ D, fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume) π i x (x i) =
      gaussianPDF (m i) (v i) (x i)) :
    pseudoLikelihood (E := fun _ ↦ ℝ) (fun _ ↦ volume) π D x =
      ENNReal.ofReal (∏ i ∈ D, gaussianPDFReal (m i) (v i) (x i)) := by
  rw [pseudoLikelihood_def, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _]
  exact prod_congr rfl h

/-- **Maximum pseudolikelihood for the one-parameter Gaussian conditional autoregression.** For the
conditional laws `N(b (W x)_i, k)` at all sites, if `W x ≠ 0` and
`⟨x, x⟩ - ⟨x, W x⟩² / ⟨W x, W x⟩ > 0`, that is, if `x` is not a multiple of `W x ≠ 0`, the product
of the conditional densities at `x` is largest at `b̂ = ⟨x, W x⟩ / ⟨W x, W x⟩`,
`k̂ = (⟨x, x⟩ - ⟨x, W x⟩² / ⟨W x, W x⟩) / |S|`, and only there. This holds for every matrix `W`; a
zero diagonal is what makes the factors full conditionals. For `k = 0` the densities are `0` by
convention. -/
theorem gaussianCAR_pseudoLikelihood_le_max [Fintype S] (W : Matrix S S ℝ) (x : S → ℝ)
    (hv : W *ᵥ x ≠ 0)
    (hk : 0 < x ⬝ᵥ x - (x ⬝ᵥ (W *ᵥ x)) ^ 2 / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x))) (b : ℝ) (k : ℝ≥0) :
    (∏ i, gaussianPDFReal (b * (W *ᵥ x) i) k (x i)) ≤
        ∏ i, gaussianPDFReal (x ⬝ᵥ (W *ᵥ x) / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) * (W *ᵥ x) i)
          ((x ⬝ᵥ x - (x ⬝ᵥ (W *ᵥ x)) ^ 2 / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x))) /
            Fintype.card S).toNNReal (x i) ∧
      ((∏ i, gaussianPDFReal (b * (W *ᵥ x) i) k (x i)) =
          ∏ i, gaussianPDFReal (x ⬝ᵥ (W *ᵥ x) / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) * (W *ᵥ x) i)
            ((x ⬝ᵥ x - (x ⬝ᵥ (W *ᵥ x)) ^ 2 / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x))) /
              Fintype.card S).toNNReal (x i) ↔
        b = x ⬝ᵥ (W *ᵥ x) / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) ∧
          (k : ℝ) = (x ⬝ᵥ x - (x ⬝ᵥ (W *ᵥ x)) ^ 2 / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x))) /
            Fintype.card S) := by
  generalize W *ᵥ x = y at hv hk ⊢
  have hy : y ⬝ᵥ y ≠ 0 := dotProduct_self_eq_zero.not.2 hv
  have hy' : 0 < y ⬝ᵥ y := lt_of_le_of_ne (sum_nonneg fun i _ ↦ mul_self_nonneg (y i)) hy.symm
  set r := x ⬝ᵥ x - (x ⬝ᵥ y) ^ 2 / (y ⬝ᵥ y) with hr
  set β := x ⬝ᵥ y / (y ⬝ᵥ y) with hβ
  -- the residual sum of squares is a quadratic polynomial in `b` with vertex `(β, r)`
  have hrss (b : ℝ) : ∑ i, (x i - b * y i) ^ 2 = r + (b - β) ^ 2 * (y ⬝ᵥ y) := by
    have hexpand : ∑ i, (x i - b * y i) ^ 2 = x ⬝ᵥ x - 2 * b * (x ⬝ᵥ y) + b ^ 2 * (y ⬝ᵥ y) := by
      simp only [dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [hexpand, hr, hβ]
    field_simp
    ring
  have hrssβ : ∑ i, (x i - β * y i) ^ 2 = r := by rw [hrss, sub_self]; ring
  have hcoe : ((r / Fintype.card S).toNNReal : ℝ) = r / Fintype.card S :=
    Real.coe_toNNReal _ (by positivity)
  have hpos : 0 < ∑ i, (x i - β * y i) ^ 2 := hrssβ ▸ hk
  have hvar : ((r / Fintype.card S).toNNReal : ℝ) =
      (∑ i, (x i - β * y i) ^ 2) / #(univ : Finset S) := by rw [hcoe, hrssβ, card_univ]
  have hle : ∑ i, (x i - β * y i) ^ 2 ≤ ∑ i, (x i - b * y i) ^ 2 := by
    rw [hrssβ, hrss]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨Probability.prod_gaussianPDFReal_le hpos hvar hle, ?_⟩
  rw [Probability.prod_gaussianPDFReal_eq_iff hpos hvar hle, hrssβ, hrss, add_eq_left,
    mul_eq_zero_iff_right hy, sq_eq_zero_iff, sub_eq_zero, ← NNReal.coe_inj, hcoe]

end TauCeti
