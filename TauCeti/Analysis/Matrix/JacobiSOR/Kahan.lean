/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.JacobiSOR
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Enumeration

/-!
# Kahan's bound for the SOR iteration

Let `A` be a square matrix of size `n ≥ 1` over a normed field whose diagonal entries are all
nonzero, and `ω` a relaxation parameter such that the characteristic polynomial of the successive
over-relaxation (SOR) matrix `Matrix.sorMatrix A ω` splits, for example over `ℂ`. Then the
spectral radius of `sorMatrix A ω` is at least `‖1 - ω‖`. In particular, for a complex matrix and
a real `ω`, it is at least `|ω - 1|`, so a spectral radius less than one forces `0 < ω < 2`. The
bound is due to Kahan (1958).

The proof uses `det (sorMatrix A ω) = (1 - ω) ^ n` (`Matrix.det_sorMatrix`). The determinant is
the product of the `n` eigenvalues counted with multiplicity, so its norm is at most the `n`-th
power of the spectral radius (`Matrix.eNorm_det_le_spectralRadius_pow`).

The hypotheses on the diagonal and on the size are needed. For `A = [[0, 1], [1, 0]]` the SOR matrix
is `0`, with spectral radius `0 < 1 = |ω - 1|` at `ω = 0`. For an empty index type the spectral
radius is `0`, while `|ω - 1|` is positive for `ω ≠ 1`.

## Main statements

* `Matrix.eNorm_one_sub_le_spectralRadius_sorMatrix`: over a normed field, if the characteristic
  polynomial of `sorMatrix A ω` splits, then `‖1 - ω‖ₑ ≤ spectralRadius K (sorMatrix A ω)`.
* `Matrix.ofReal_abs_sub_one_le_spectralRadius_sorMatrix`: for a complex matrix and a real `ω`,
  `ENNReal.ofReal |ω - 1| ≤ spectralRadius ℂ (sorMatrix A ω)`.

## References

* W. Kahan, *Gauss-Seidel methods of solving large systems of linear equations*, doctoral
  thesis, University of Toronto, 1958: the source of the bound.
* R. S. Varga, *Matrix Iterative Analysis*, Theorem 3.5: the bound `ρ(L_ω) ≥ |ω - 1|` for the
  SOR matrix `L_ω`.
* Yousef Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  the definition of the SOR iteration, which is one of the iterations (4.5), (4.8) and (4.12),
  pp. 106–107, with `E = -L` and `F = -U`.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- Kahan's bound over a normed field: if `A` has size at least one and nonzero diagonal
entries, and the characteristic polynomial of the SOR matrix `sorMatrix A ω` splits, then the
spectral radius of `sorMatrix A ω` is at least `‖1 - ω‖`. -/
theorem eNorm_one_sub_le_spectralRadius_sorMatrix {K : Type*} [NormedField K]
    {A : Matrix ι ι K} (hA : ∀ i, A i i ≠ 0) {ω : K} (hs : (sorMatrix A ω).charpoly.Splits) :
    ‖1 - ω‖ₑ ≤ spectralRadius K (sorMatrix A ω) := by
  have h := eNorm_det_le_spectralRadius_pow hs
  rwa [det_sorMatrix (fun i ↦ (hA i).isUnit), eNorm_pow,
    ENNReal.pow_le_pow_left_iff Fintype.card_ne_zero] at h

/-- Kahan's bound: if a complex matrix `A` has size at least one and nonzero diagonal entries,
then the spectral radius of the SOR matrix `sorMatrix A ω` is at least `|ω - 1|`, for every real
relaxation parameter `ω`. -/
theorem ofReal_abs_sub_one_le_spectralRadius_sorMatrix {A : Matrix ι ι ℂ}
    (hA : ∀ i, A i i ≠ 0) (ω : ℝ) :
    ENNReal.ofReal |ω - 1| ≤ spectralRadius ℂ (sorMatrix A ω) := by
  have h := eNorm_one_sub_le_spectralRadius_sorMatrix hA
    (IsAlgClosed.splits (sorMatrix A (ω : ℂ)).charpoly)
  rwa [← Complex.ofReal_one, ← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm] at h

end Matrix
