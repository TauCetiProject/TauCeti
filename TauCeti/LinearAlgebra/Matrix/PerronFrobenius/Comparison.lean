/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Comparison of spectral radii of nonnegative matrices

The spectral radius is monotone under entrywise domination by a nonnegative real matrix, and
strictly monotone below an irreducible one.

* If `A` is a square matrix over a normed field `𝕜` and `B` a real square matrix with
  `‖A i j‖ ≤ B i j` for all `i, j`, then the spectral radius of `A` over `𝕜` is at most that of
  `B`. For an eigenvector `z` of `A` for `μ`, the vector of norms `‖z‖` satisfies
  `‖μ‖ ‖z‖ ≤ B ‖z‖` entrywise, and the Collatz–Wielandt bound turns this into `‖μ‖ ≤ ρ(B)`.
* If `B` is irreducible, `0 ≤ A ≤ B` entrywise and `A ≠ B`, then `ρ(A) < ρ(B)`. The weak
  inequality is the previous comparison. If equality held, a nonnegative Perron eigenvector `x` of
  `A` would satisfy `ρ(B) x = A x ≤ B x`, so by subinvariance it would be an eigenvector of `B` for
  `ρ(B)`, hence strictly positive, and then `(B - A) x = 0` forces `A = B`.

Irreducibility cannot be dropped from the strict comparison: the identity matrix of size two is
reducible and dominates `diag(1, 0)`, with the same spectral radius `1`. Nor can the nonnegativity
of `A`: the irreducible matrix `[[0, 1], [1, 0]]` dominates its negative, again with the same
spectral radius `1`.

In the general comparison, the left side is `spectralRadius 𝕜 A`, the spectral radius over `𝕜`,
which only sees the eigenvalues of `A` lying in `𝕜`; the full spectral radius of a real matrix `A`
is obtained with `𝕜 = ℂ` and `A.map (↑)`. Otherwise, spectral radii of real matrices (in particular
of `B`) are taken over `ℂ`, as in the rest of the Perron–Frobenius theory.
These comparisons drive the convergence theory of regular splittings `A = M - N` of a matrix and
the Stein–Rosenberg theorem comparing the Jacobi and Gauss–Seidel iterations.

## Main results

* `Matrix.spectralRadius_le_spectralRadius_of_norm_le`: `ρ(A) ≤ ρ(B)` when `‖A i j‖ ≤ B i j`, with
  `ρ(A)` the spectral radius over the base field of `A`.
* `Matrix.spectralRadius_le_spectralRadius_of_nonneg_of_le`: `ρ(A) ≤ ρ(B)` for real matrices with
  `0 ≤ A ≤ B` entrywise.
* `Matrix.spectralRadius_lt_spectralRadius_of_le_of_ne`: `ρ(A) < ρ(B)` for an irreducible `B`
  and `0 ≤ A ≤ B` entrywise with `A ≠ B`.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM (2003), Theorem 1.28
  (the comparison for real `0 ≤ A ≤ B`).
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Section 8.1 (the comparison under `‖A i j‖ ≤ B i j`) and Section 8.4 (Wielandt's theorem, which
  contains the strict comparison below an irreducible matrix).
-/

public section

open scoped Matrix

namespace Matrix

variable {n : Type*} [Fintype n]

/-- **Comparison of spectral radii.** If a real square matrix `B` dominates a square matrix `A`
over a normed field `𝕜` entrywise, `‖A i j‖ ≤ B i j`, then the spectral radius of `A` over `𝕜` (the
largest norm of an eigenvalue of `A` lying in `𝕜`) is at most that of `B`, viewed as a complex
matrix. For a real matrix `A`, its full spectral radius is bounded by taking `𝕜 = ℂ` and
`A.map (↑)`. -/
theorem spectralRadius_le_spectralRadius_of_norm_le {𝕜 : Type*} [NormedField 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n n ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i j) :
    spectralRadius 𝕜 A ≤ spectralRadius ℂ (B.map (↑) : Matrix n n ℂ) := by
  classical
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  obtain ⟨z, hz, hAz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
  rw [← ofReal_norm]
  exact ofReal_le_spectralRadius_of_smul_le_mulVec (fun i j => (norm_nonneg _).trans (h i j))
    (fun i => norm_nonneg (z i)) (fun h0 => hz (funext fun i => norm_eq_zero.1 (congrFun h0 i)))
    (norm_smul_le_mulVec_norm_of_norm_le h hAz)

/-- **Monotonicity of the spectral radius.** If `0 ≤ A ≤ B` entrywise for real square matrices,
then the spectral radius of `A` is at most that of `B`, both viewed as complex matrices. -/
theorem spectralRadius_le_spectralRadius_of_nonneg_of_le {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    spectralRadius ℂ (A.map (↑) : Matrix n n ℂ) ≤ spectralRadius ℂ (B.map (↑) : Matrix n n ℂ) :=
  spectralRadius_le_spectralRadius_of_norm_le fun i j => by
    simpa [Complex.norm_real, abs_of_nonneg (hA i j)] using hAB i j

/-- **Strict comparison of spectral radii.** If `B` is an irreducible real square matrix and
`0 ≤ A ≤ B` entrywise with `A ≠ B`, then the spectral radius of `A` is strictly smaller than that of
`B`, both viewed as complex matrices. -/
theorem spectralRadius_lt_spectralRadius_of_le_of_ne {A B : Matrix n n ℝ} (hB : B.IsIrreducible)
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (hne : A ≠ B) :
    spectralRadius ℂ (A.map (↑) : Matrix n n ℂ) < spectralRadius ℂ (B.map (↑) : Matrix n n ℂ) := by
  have : Nonempty n := by
    by_contra h
    exact hne (ext fun i => (not_nonempty_iff.1 h).elim i)
  -- A positive Perron eigenvector `v` of `B` for its spectral radius `r`.
  obtain ⟨r, hr, v, hv, hBv⟩ := hB.exists_mulVec_eq_smul
  have hρB := spectralRadius_eq_of_mulVec_eq_smul hB.nonneg hv hBv
  -- A nonnegative Perron eigenvector `x` of `A` for its spectral radius `s`.
  obtain ⟨s, hs, hρA, x, hx, hx0, hAx⟩ := exists_mulVec_eq_smul_of_nonneg hA
  refine lt_of_le_of_ne (spectralRadius_le_spectralRadius_of_nonneg_of_le hA hAB)
    fun hsr => hne ?_
  rw [hρA, hρB, ENNReal.ofReal_eq_ofReal_iff hs hr.le] at hsr
  -- If `s = r`, then `r x = A x ≤ B x`, so by subinvariance `x` is an eigenvector of `B` for `r`,
  -- hence positive, and `(B - A) x = 0`.
  have hBAx : 0 ≤ (B - A) *ᵥ x := mulVec_nonneg (fun i j => sub_nonneg.2 (hAB i j)) hx
  have hBx : B *ᵥ x = r • x := hB.mulVec_eq_smul_of_smul_le_mulVec hv hBv fun i => by
    have := hBAx i
    rw [sub_mulVec, hAx, hsr] at this
    simpa using this
  have hBAx0 : (B - A) *ᵥ x = 0 := by rw [sub_mulVec, hBx, hAx, hsr, sub_self]
  have hxpos := hB.pos_of_mulVec_eq_smul hx hx0 hBx
  -- Row `i` of `B - A` is nonnegative with zero pairing against the positive `x`, so it vanishes.
  ext i j
  have hrow : x ⬝ᵥ (fun k => B i k - A i k) = 0 := by
    simpa [mulVec, dotProduct_comm] using congrFun hBAx0 i
  have hij := congrFun ((TauCeti.dotProduct_eq_zero_iff_of_pos hxpos
    fun k => sub_nonneg.2 (hAB i k)).1 hrow) j
  simpa [sub_eq_zero, eq_comm] using hij

end Matrix
