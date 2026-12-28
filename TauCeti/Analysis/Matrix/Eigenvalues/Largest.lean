/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Spectrum

/-!
# The largest eigenvalue of a multiple and of a principal submatrix

The largest eigenvalue `⨆ i, hA.eigenvalues i` of a Hermitian matrix `A` is positively homogeneous,
and by Cauchy interlacing (`Matrix.IsHermitian.eigenvalues₀_submatrix_le`) it does not increase when
`A` is replaced by a principal submatrix.

## Main results

* `Matrix.IsHermitian.iSup_eigenvalues_smul`: `λ_max(c A) = c λ_max(A)` for `0 ≤ c`.
* `Matrix.IsHermitian.iSup_eigenvalues_submatrix_le`: the largest eigenvalue of a principal
  submatrix is at most that of the matrix.
-/

public section

open scoped Pointwise

namespace Matrix.IsHermitian

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {A : Matrix n n 𝕜}

/-- The largest eigenvalue of a nonnegative multiple `c • A` of a Hermitian matrix is `c` times the
largest eigenvalue of `A`. For an empty index type both sides are `0`. -/
theorem iSup_eigenvalues_smul (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : (c • A).IsHermitian) : ⨆ i, h.eigenvalues i = c * ⨆ i, hA.eigenvalues i := by
  cases isEmpty_or_nonempty n
  · simp
  · have hne : (spectrum ℝ A).Nonempty := by
      rw [hA.spectrum_real_eq_range_eigenvalues]
      exact Set.range_nonempty _
    rw [iSup, iSup, ← h.spectrum_real_eq_range_eigenvalues, ← hA.spectrum_real_eq_range_eigenvalues,
      spectrum.smul_eq_smul c A hne, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- The largest eigenvalue of a principal submatrix of a Hermitian matrix is at most the largest
eigenvalue of the matrix. The submatrix must be nonempty, since the supremum over an empty index
type is `0`. -/
theorem iSup_eigenvalues_submatrix_le [Nonempty m] (hA : A.IsHermitian) (f : m ↪ n) :
    ⨆ i, (hA.submatrix f).eigenvalues i ≤ ⨆ i, hA.eigenvalues i := by
  have : Nonempty n := .map f inferInstance
  rw [iSup_eigenvalues_eq_eigenvalues₀, iSup_eigenvalues_eq_eigenvalues₀]
  exact hA.eigenvalues₀_submatrix_le f ⟨0, Fintype.card_pos⟩

end Matrix.IsHermitian
