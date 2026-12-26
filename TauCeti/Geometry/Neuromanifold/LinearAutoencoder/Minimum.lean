/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.Extr
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Loss
import TauCeti.Analysis.Matrix.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Order.Filter.Extr

/-!
# The least value of the square loss of a linear autoencoder

Let `X` be a real `n × m` data matrix whose columns are the samples, with second-moment matrix
`Σ = X Xᴴ` and eigenvalues `λ₁ ≥ ⋯ ≥ λₙ ≥ 0`. The least value of the square loss
`linearAutoencoderLoss X (A, B) = ‖X - B A X‖²` over all encoders `A` and decoders `B` of hidden
width `p` is the Eckart–Young value `λ_{p+1} + ⋯ + λₙ`: the sum of the eigenvalues
`eigenvalues₀ j` with `p ≤ j` (zero-based), which is `0` when `p ≥ n` and `tr Σ` when `p = 0`.
No assumption is made on the data: `Σ` need not be invertible and `p` need not be at most `n`.

The lower bound is the Eckart–Young–Mirsky theorem `Matrix.isLeast_rankApproximation_frobenius_sq`,
since `B A X` has rank at most `p`, with the squared tail of the singular values of `X` read as a
sum of eigenvalues of `X Xᴴ` (`Matrix.tailSq_eq_sum_eigenvalues₀`). For `p ≤ n` the bound is
attained by `(Qᴴ, Q)`, where `Q` has `p` orthonormal columns, the first `p` vectors of an
orthonormal basis extending the left singular vectors of `X` for its nonzero singular values
(`Matrix.exists_columns_leftSingularVector`), so that `Q Qᴴ X` is the truncated singular value
expansion of `X`; for `p > n` the network realizes the identity and the loss vanishes.

## Main statements

* `TauCeti.Neuromanifold.sum_eigenvalues₀_le_linearAutoencoderLoss`: every value of the loss is at
  least `λ_{p+1} + ⋯ + λₙ`.
* `TauCeti.Neuromanifold.exists_linearAutoencoderLoss_eq_sum_eigenvalues₀`: some parameter attains
  this value.
* `TauCeti.Neuromanifold.isLeast_linearAutoencoderLoss`: `λ_{p+1} + ⋯ + λₙ` is the least value of
  the loss.
* `TauCeti.Neuromanifold.isMinOn_univ_linearAutoencoderLoss_iff`: the global minimizers are the
  parameters at which the loss takes this value.

## References

* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Proposition 2.
* C. Eckart and G. Young, *The approximation of one matrix by another of lower rank*,
  Psychometrika **1** (1936), 211–218.
-/

public section

namespace TauCeti.Neuromanifold

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n p : ℕ} {ι : Type*} [Fintype ι]

/-- Every value of the square loss of a linear autoencoder of hidden width `p` is at least the sum
`λ_{p+1} + ⋯ + λₙ` of the eigenvalues of `X Xᴴ` beyond the `p` largest. -/
theorem sum_eigenvalues₀_le_linearAutoencoderLoss (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    ∑ j : Fin (Fintype.card (Fin n)) with p ≤ j.val,
        (isHermitian_mul_conjTranspose_self X).eigenvalues₀ j ≤
      linearAutoencoderLoss X q := by
  classical
  rw [← tailSq_eq_sum_eigenvalues₀, linearAutoencoderLoss_eq_frobenius_norm_sq]
  exact (isLeast_rankApproximation_frobenius_sq X p).2
    ⟨q.2 * q.1 * X, (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans q.2.rank_le_width),
      rfl⟩

/-- Some encoder and decoder of hidden width `p` attain the loss `λ_{p+1} + ⋯ + λₙ`. -/
theorem exists_linearAutoencoderLoss_eq_sum_eigenvalues₀ (X : Matrix (Fin n) ι ℝ) :
    ∃ q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ,
      linearAutoencoderLoss X q = ∑ j : Fin (Fintype.card (Fin n)) with p ≤ j.val,
        (isHermitian_mul_conjTranspose_self X).eigenvalues₀ j := by
  classical
  rcases le_or_gt p n with hpn | hnp
  · -- `Q Qᴴ X` is the truncated singular value expansion of `X` at `p`.
    obtain ⟨Q, -, hQX, -⟩ := exists_columns_leftSingularVector X (N := p) (by simpa using hpn)
    refine ⟨(Qᴴ, Q), ?_⟩
    rw [linearAutoencoderLoss_eq_frobenius_norm_sq, ← tailSq_eq_sum_eigenvalues₀]
    exact (congrArg (fun M ↦ ‖X - M‖ ^ 2) hQX).trans (frobenius_norm_sub_truncSVD_sq X p)
  · -- The network realizes the identity, and no index `j < n` has `p ≤ j`.
    obtain ⟨L, R, hLR⟩ := (rank_le_iff_exists_eq_mul (1 : Matrix (Fin n) (Fin n) ℝ) p).1
      (by simpa using hnp.le)
    refine ⟨(R, L), ?_⟩
    rw [← tailSq_eq_sum_eigenvalues₀,
      tailSq_eq_zero_of_rank_le X (X.rank_le_card_height.trans (by simpa using hnp.le)),
      linearAutoencoderLoss_eq_zero_iff, ← hLR, Matrix.one_mul]

/-- **Eckart–Young for the linear autoencoder.** The least value of the square loss of a linear
autoencoder of hidden width `p` on the data `X` is the sum `λ_{p+1} + ⋯ + λₙ` of the eigenvalues
of `X Xᴴ` beyond the `p` largest; it is `0` when `p ≥ n`. -/
theorem isLeast_linearAutoencoderLoss (X : Matrix (Fin n) ι ℝ) :
    IsLeast (Set.range (linearAutoencoderLoss (p := p) X))
      (∑ j : Fin (Fintype.card (Fin n)) with p ≤ j.val,
        (isHermitian_mul_conjTranspose_self X).eigenvalues₀ j) :=
  ⟨(exists_linearAutoencoderLoss_eq_sum_eigenvalues₀ X).imp fun _ ↦ id,
    Set.forall_mem_range.2 (sum_eigenvalues₀_le_linearAutoencoderLoss X)⟩

/-- The global minimizers of the square loss are exactly the parameters at which the loss is the
least value `λ_{p+1} + ⋯ + λₙ`. -/
theorem isMinOn_univ_linearAutoencoderLoss_iff {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔
      linearAutoencoderLoss X q = ∑ j : Fin (Fintype.card (Fin n)) with p ≤ j.val,
        (isHermitian_mul_conjTranspose_self X).eigenvalues₀ j :=
  isMaxOn_univ_iff_eq (β := ℝᵒᵈ) (f := fun q ↦ OrderDual.toDual (linearAutoencoderLoss X q))
    (sum_eigenvalues₀_le_linearAutoencoderLoss X)
    (exists_linearAutoencoderLoss_eq_sum_eigenvalues₀ X)

end TauCeti.Neuromanifold
