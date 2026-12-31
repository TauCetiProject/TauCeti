/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Tridiagonal.Law
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Measure
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues

/-!
# The Hermite beta ensemble as the eigenvalues of a tridiagonal matrix

The theorem of Dumitriu and Edelman
(`TauCeti.Probability.map_orderedEigenvalues_tridiagonalWeight`) describes the joint law of the
eigenvalues and the spectral weights of a random symmetric tridiagonal matrix with independent
Gaussian diagonal and chi superdiagonal entries. This file specializes it to the normalization
`r = β n / 2`, at which the decreasing eigenvalues have the law of the decreasing rearrangement of
the Hermite beta ensemble `TauCeti.Probability.hermiteBetaEnsemble β n`. So for every `β > 0` and
`n > 0` that ensemble, with its particles in decreasing order, is the law of the eigenvalues of a
random matrix, whose entries are `N(0, 2 / (β n))` on the diagonal and `χ_{β (n - 1)}, …, χ_β`,
divided by `√(β n)`, next to it. For `β = 1` and `β = 2` the matrix has the same eigenvalue law as
the GOE and the GUE.

## Main results

* `TauCeti.Probability.map_orderedEigenvalues_tridiagonalWeight_hermite`,
  `TauCeti.Probability.map_orderedEigenvalues_tridiagonalModel_hermite`: the tridiagonal model of
  the Hermite beta ensemble, with and without its spectral weights.
* `TauCeti.Probability.map_orderedEigenvalues_goeMeasure_eq_tridiagonalModel`,
  `TauCeti.Probability.map_orderedEigenvalues_gueMeasure_eq_tridiagonalModel`: tridiagonal models
  of the GOE and GUE eigenvalues.

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.5.
-/

public section

noncomputable section

open MeasureTheory selfAdjoint
open scoped ENNReal

namespace TauCeti.Probability

/-- **The tridiagonal model of the Hermite beta ensemble**, with its spectral weights: at the
normalization `r = β (n + 1) / 2`, the eigenvalues have the law of the decreasing rearrangement of
the Hermite beta ensemble, and the weights are independent of them, with the Dirichlet law with all
parameters `β / 2`. For `β ≤ 0` both sides are zero. -/
theorem map_orderedEigenvalues_tridiagonalWeight_hermite (β : ℝ) (n : ℕ) :
    (tridiagonalEntryLaw β (β * (n + 1 : ℕ) / 2) (n + 1)).map (fun p ↦
        (orderedEigenvalues (tridiagonalModel p), WithLp.toLp 2 (tridiagonalWeight p))) =
      (((n + 1).factorial : ℝ≥0∞) • (hermiteBetaEnsemble β (n + 1)).restrict
        {x | StrictAnti x}).prod (dirichletMeasure fun _ ↦ β / 2) := by
  rcases le_or_gt β 0 with hβ | hβ
  · rw [tridiagonalEntryLaw_of_nonpos β (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hβ (Nat.cast_nonneg _)) zero_le_two),
      dirichletMeasure_eq_zero_of_invalid fun h ↦ (h.2 0).not_ge (by linarith)]
    simp
  · rw [map_orderedEigenvalues_tridiagonalWeight hβ, hermiteBetaEnsemble_eq_oneBodyBetaEnsemble]

/-- **Tridiagonal model of the Hermite beta ensemble.** For every `β > 0`, the Hermite beta
ensemble, with its particles in decreasing order, is the law of the eigenvalues of a random
symmetric tridiagonal matrix with independent diagonal and superdiagonal entries. For `β ≤ 0` and
`n > 0` both sides are zero. -/
theorem map_orderedEigenvalues_tridiagonalModel_hermite (β : ℝ) (n : ℕ) :
    (tridiagonalEntryLaw β (β * n / 2) n).map (fun p ↦ orderedEigenvalues (tridiagonalModel p)) =
      (n.factorial : ℝ≥0∞) • (hermiteBetaEnsemble β n).restrict {x | StrictAnti x} := by
  rw [hermiteBetaEnsemble_eq_oneBodyBetaEnsemble]
  rcases le_or_gt 0 β with hβ | hβ
  · exact map_orderedEigenvalues_tridiagonalModel hβ _ n
  cases n with
  | zero => simpa using map_orderedEigenvalues_tridiagonalModel le_rfl 0 0
  | succ n =>
    have hr : β * (n + 1 : ℕ) / 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hβ.le (Nat.cast_nonneg _)) zero_le_two
    simp only [neg_mul, tridiagonalEntryLaw_of_nonpos β hr,
      oneBodyBetaEnsemble_gaussian_of_nonpos β hr, Measure.map_zero, Measure.restrict_zero,
      smul_zero]

/-- The decreasing eigenvalues of the GOE have the law of those of the tridiagonal model at
`β = 1`. -/
theorem map_orderedEigenvalues_goeMeasure_eq_tridiagonalModel (n : ℕ) :
    (goeMeasure n).map orderedEigenvalues =
      (tridiagonalEntryLaw 1 (n / 2) n).map (fun p ↦ orderedEigenvalues (tridiagonalModel p)) := by
  have h := map_orderedEigenvalues_tridiagonalModel_hermite 1 n
  rw [one_mul] at h
  rw [map_orderedEigenvalues_goeMeasure, h]

/-- The decreasing eigenvalues of the GUE have the law of those of the tridiagonal model at
`β = 2`. -/
theorem map_orderedEigenvalues_gueMeasure_eq_tridiagonalModel (n : ℕ) :
    (gueMeasure n).map orderedEigenvalues =
      (tridiagonalEntryLaw 2 n n).map (fun p ↦ orderedEigenvalues (tridiagonalModel p)) := by
  have h := map_orderedEigenvalues_tridiagonalModel_hermite 2 n
  rw [mul_div_cancel_left₀ (n : ℝ) two_ne_zero] at h
  rw [map_orderedEigenvalues_gueMeasure, h]

end TauCeti.Probability
