/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Bidiagonal.Law
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Gram
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Normalization
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Wishart

/-!
# The Laguerre beta ensemble as the eigenvalues of a bidiagonal Gram matrix

`TauCeti.Probability.map_orderedEigenvalues_rowGram_bidiagonalModel_tridiagonalWeight` describes the
joint law of the eigenvalues and the spectral weights of `B Bᵀ`, for the random lower bidiagonal
matrix `B` with independent chi entries of Dumitriu and Edelman. This file specializes it to the
normalization `r = β / 2`, at which the decreasing eigenvalues have the law of the decreasing
rearrangement of the Laguerre beta ensemble `TauCeti.Probability.laguerreBetaEnsemble β α n`. So for
every `β > 0`, `α > -1` and `n` that ensemble, with its particles in decreasing order, is the law of
the eigenvalues of a random matrix.

Let `p ≤ ν`. For `β = 1` and `α = (ν - p - 1) / 2` the matrix `B Bᵀ` of size `p` has the same
eigenvalue law as the Gram matrix of a Gaussian `p × ν` matrix with real entries, and for `β = 2`
and `α = ν - p` the same as with complex entries. For real entries `B` has the chi entries
`χ_ν, χ_{ν - 1}, …, χ_{ν - p + 1}` on the diagonal and `χ_{p - 1}, …, χ_1` below it. So, for
`p ≥ 1`, the eigenvalues of the Gram matrix of `p ν` Gaussian variables have the law of those of a
matrix built from `2 p - 1` independent variables.

## Main results

* `TauCeti.Probability.map_orderedEigenvalues_rowGram_bidiagonalModel_tridiagonalWeight_laguerre`,
  `TauCeti.Probability.map_orderedEigenvalues_rowGram_bidiagonalModel_laguerre`: the bidiagonal
  model of the Laguerre beta ensemble, with and without its spectral weights.
* `TauCeti.Probability.map_orderedEigenvalues_nonsingularWishartMeasure_one_eq_bidiagonalModel`,
  `TauCeti.Probability.map_orderedEigenvalues_wishartGram_ginibreReal_eq_bidiagonalModel`,
  `TauCeti.Probability.map_orderedEigenvalues_rowGram_ginibreComplex_eq_bidiagonalModel`:
  bidiagonal models of the eigenvalues of real Wishart matrices and of real and complex Gaussian
  Gram matrices.
* `TauCeti.Probability.bidiagonalEntryLaw_one`, `TauCeti.Probability.bidiagonalEntryLaw_two`: the
  `chiMeasure` factors of the entry law in these two cases.

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010), §3.10.
-/

public section

noncomputable section

open Matrix MeasureTheory selfAdjoint
open scoped ENNReal

namespace TauCeti.Probability

variable {α : ℝ}

/-- **The bidiagonal model of the Laguerre beta ensemble**, with its spectral weights. Let `α > -1`.
At the normalization `r = β / 2` the decreasing eigenvalues of `B Bᵀ` have the law of the decreasing
rearrangement of the Laguerre beta ensemble, and the weights are independent of them, with the
Dirichlet law with all parameters `β / 2`. For `β ≤ 0` both sides are zero. -/
theorem map_orderedEigenvalues_rowGram_bidiagonalModel_tridiagonalWeight_laguerre (β : ℝ)
    (hα : -1 < α) (n : ℕ) :
    (bidiagonalEntryLaw β α (β / 2) (n + 1)).map (fun q ↦
        (orderedEigenvalues (rowGram (bidiagonalModel q)),
          WithLp.toLp 2 (tridiagonalWeight (bidiagonalGramEntries q)))) =
      (((n + 1).factorial : ℝ≥0∞) • (laguerreBetaEnsemble β α (n + 1)).restrict
        {x | StrictAnti x}).prod (dirichletMeasure fun _ ↦ β / 2) := by
  rcases le_or_gt β 0 with hβ | hβ
  · rw [bidiagonalEntryLaw_of_nonpos β α (by linarith),
      dirichletMeasure_eq_zero_of_invalid fun h ↦ (h.2 0).not_ge (by linarith)]
    simp
  · rw [map_orderedEigenvalues_rowGram_bidiagonalModel_tridiagonalWeight hβ hα,
      laguerreBetaEnsemble_eq_oneBodyBetaEnsemble]

/-- **Bidiagonal model of the Laguerre beta ensemble.** For every `β > 0` and `α > -1`, the Laguerre
beta ensemble, with its particles in decreasing order, is the law of the eigenvalues of `B Bᵀ` for a
random lower bidiagonal matrix `B` with independent entries on and below the diagonal. For `β ≤ 0`
and `n > 0` both sides are zero. -/
theorem map_orderedEigenvalues_rowGram_bidiagonalModel_laguerre (β : ℝ) (hα : -1 < α) (n : ℕ) :
    (bidiagonalEntryLaw β α (β / 2) n).map
        (fun q ↦ orderedEigenvalues (rowGram (bidiagonalModel q))) =
      (n.factorial : ℝ≥0∞) • (laguerreBetaEnsemble β α n).restrict {x | StrictAnti x} := by
  rw [laguerreBetaEnsemble_eq_oneBodyBetaEnsemble]
  rcases le_or_gt 0 β with hβ | hβ
  · exact map_orderedEigenvalues_rowGram_bidiagonalModel hβ hα _ n
  cases n with
  | zero =>
    -- In size zero neither side depends on `β`.
    simpa only [bidiagonalEntryLaw_zero_size, oneBodyBetaEnsemble_zero_size] using
      map_orderedEigenvalues_rowGram_bidiagonalModel le_rfl hα 0 0
  | succ n =>
    have hr : β / 2 ≤ 0 := by linarith
    simp only [neg_mul, bidiagonalEntryLaw_of_nonpos β α hr,
      oneBodyBetaEnsemble_laguerre_of_nonpos β α hr, Measure.map_zero, Measure.restrict_zero,
      smul_zero]

/-! ### Real and complex Gaussian matrices -/

/-- **The entries at `β = 1`.** In the parametrization `α = (ν - p - 1) / 2` of the eigenvalues of a
`p × p` Wishart matrix with `ν` degrees of freedom, and with `r = 1 / 2`, the entry law of the
bidiagonal matrix is a product of `chiMeasure` factors of scale one, with the degrees
`ν, ν - 1, …, ν - p + 1` for the diagonal and `p - 1, p - 2, …, 1, 0` for the subdiagonal.

This holds for all real `ν`. For `ν ≥ p - 1` all degrees are nonnegative, and the entries are
independent chi variables with these degrees of freedom; the last subdiagonal parameter, of degree
`0`, is zero and not used by the matrix. For `p ≥ 1` and `ν < p - 1` the factor of negative degree
`ν - p + 1` is zero, and so is the entry law. -/
theorem bidiagonalEntryLaw_one (ν : ℝ) (p : ℕ) :
    bidiagonalEntryLaw 1 ((ν - p - 1) / 2) (1 / 2) p =
      Measure.pi fun k : Fin p ↦
        (chiMeasure (ν - (k : ℕ)) 1).prod (chiMeasure (p - 1 - (k : ℕ)) 1) := by
  have hs : (√(2 * (1 / 2)))⁻¹ = 1 := by norm_num
  rw [bidiagonalEntryLaw_def, hs]
  refine congrArg _ (funext fun k ↦ ?_)
  congr 2 <;> ring

/-- **The entries at `β = 2`.** In the parametrization `α = ν - p` of the eigenvalues of the Gram
matrix of a complex Gaussian `p × ν` matrix, and with `r = 1`, the entry law of the bidiagonal
matrix is a product of `chiMeasure` factors of scale `1 / √2`, with the degrees
`2 ν, 2 (ν - 1), …, 2 (ν - p + 1)` for the diagonal and `2 (p - 1), 2 (p - 2), …, 2, 0` for the
subdiagonal.

This holds for all real `ν`. For `ν ≥ p - 1` all degrees are nonnegative, and the entries are
independent chi variables with these degrees of freedom, divided by `√2`; the last subdiagonal
parameter, of degree `0`, is zero and not used by the matrix. For `p ≥ 1` and `ν < p - 1` the factor
of negative degree `2 (ν - p + 1)` is zero, and so is the entry law. -/
theorem bidiagonalEntryLaw_two (ν : ℝ) (p : ℕ) :
    bidiagonalEntryLaw 2 (ν - p) 1 p = Measure.pi fun k : Fin p ↦
      (chiMeasure (2 * (ν - (k : ℕ))) (√2)⁻¹).prod (chiMeasure (2 * (p - 1 - (k : ℕ))) (√2)⁻¹) := by
  rw [bidiagonalEntryLaw_def, mul_one]
  refine congrArg _ (funext fun k ↦ ?_)
  congr 2
  ring

/-- **Bidiagonal model of a real Wishart matrix.** For real `ν > p - 1` the decreasing eigenvalues
of the Wishart law on `p × p` matrices with `ν` degrees of freedom and identity scale have the law
of those of `B Bᵀ`, where `B` is the random lower bidiagonal matrix with independent chi entries
whose degrees are given by `TauCeti.Probability.bidiagonalEntryLaw_one`. -/
theorem map_orderedEigenvalues_nonsingularWishartMeasure_one_eq_bidiagonalModel {p : ℕ} {ν : ℝ}
    (hν : (p : ℝ) - 1 < ν) :
    (nonsingularWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ)).map orderedEigenvalues =
      (bidiagonalEntryLaw 1 ((ν - p - 1) / 2) (1 / 2) p).map
        (fun q ↦ orderedEigenvalues (rowGram (bidiagonalModel q))) := by
  rw [map_orderedEigenvalues_nonsingularWishartMeasure_one hν,
    map_orderedEigenvalues_rowGram_bidiagonalModel_laguerre 1 (by linarith)]

/-- **Bidiagonal model of a real Gaussian Gram matrix.** For `p ≤ ν`, if the `p × ν` matrix `X` has
independent standard Gaussian entries, then the decreasing eigenvalues of `X Xᵀ`, the Gram sum of
the columns of `X`, have the law of those of `B Bᵀ`, where `B` is the random lower bidiagonal
`p × p` matrix with independent chi entries whose degrees are given by
`TauCeti.Probability.bidiagonalEntryLaw_one`. -/
theorem map_orderedEigenvalues_wishartGram_ginibreReal_eq_bidiagonalModel {p ν : ℕ} (hp : p ≤ ν) :
    (ginibreReal p ν).map (fun X ↦ orderedEigenvalues (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦
      X i j)) =
      (bidiagonalEntryLaw 1 ((ν - p - 1) / 2) (1 / 2) p).map
        (fun q ↦ orderedEigenvalues (rowGram (bidiagonalModel q))) := by
  have hpν : (p : ℝ) ≤ ν := by exact_mod_cast hp
  rw [map_orderedEigenvalues_wishartGram_columns_ginibreReal hp,
    map_orderedEigenvalues_rowGram_bidiagonalModel_laguerre 1 (by linarith)]

/-- **Bidiagonal model of a complex Gaussian Gram matrix.** For `p ≤ ν`, if the `p × ν` matrix `X`
has independent standard complex Gaussian entries, then the decreasing eigenvalues of `X Xᴴ` have
the law of those of `B Bᵀ`, where `B` is the random real lower bidiagonal `p × p` matrix with
independent chi entries whose degrees are given by
`TauCeti.Probability.bidiagonalEntryLaw_two`. -/
theorem map_orderedEigenvalues_rowGram_ginibreComplex_eq_bidiagonalModel {p ν : ℕ} (hp : p ≤ ν) :
    (ginibreComplex p ν).map (fun X ↦ orderedEigenvalues (rowGram X)) =
      (bidiagonalEntryLaw 2 (ν - p) 1 p).map
        (fun q ↦ orderedEigenvalues (rowGram (bidiagonalModel q))) := by
  have hpν : (p : ℝ) ≤ ν := by exact_mod_cast hp
  have h := map_orderedEigenvalues_rowGram_bidiagonalModel_laguerre 2
    (by linarith : (-1 : ℝ) < ν - p) p
  rw [div_self two_ne_zero] at h
  rw [map_orderedEigenvalues_rowGram_ginibreComplex hp, h]

end TauCeti.Probability
