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
  More generally, the same holds when `B` only dominates the norms of a diagonal similarity
  `D⁻¹ * A * D` with `D` positive, as `u = D⁻¹ ‖z‖` then satisfies `‖μ‖ u ≤ B u`.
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

* `Matrix.spectralRadius_le_spectralRadius_of_norm_mul_le`: `ρ(A) ≤ ρ(B)` when
  `‖A i j‖ * d j ≤ d i * B i j` for a vector `d` with positive entries, a comparison after the
  diagonal similarity by `diagonal d`.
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

/-- **Weighted comparison of spectral radii.** Let `A` be a square matrix over a normed field `𝕜`,
`B` a real square matrix and `d` a vector with positive entries such that
`‖A i j‖ * d j ≤ d i * B i j` for all `i, j`, that is, `B` dominates entrywise the norms of
`D⁻¹ * A * D` for `D = diagonal d`. Then the spectral radius of `A` over `𝕜` is at most that of `B`,
viewed as a complex matrix. For an eigenvector `z` of `A` for `μ`, the weighted vector of norms
`u i = ‖z i‖ / d i` satisfies `‖μ‖ u ≤ B u` entrywise. -/
theorem spectralRadius_le_spectralRadius_of_norm_mul_le {𝕜 : Type*} [NormedField 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n n ℝ} {d : n → ℝ} (hd : ∀ i, 0 < d i)
    (h : ∀ i j, ‖A i j‖ * d j ≤ d i * B i j) :
    spectralRadius 𝕜 A ≤ spectralRadius ℂ (B.map (↑) : Matrix n n ℂ) := by
  classical
  have hB (i j : n) : 0 ≤ B i j :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (norm_nonneg _) (hd j).le).trans (h i j)) (hd i)
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  obtain ⟨z, hz, hAz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
  set u : n → ℝ := fun i => ‖z i‖ / d i
  have hu : 0 ≤ u := fun i => div_nonneg (norm_nonneg _) (hd i).le
  have hu0 : u ≠ 0 := fun h0 => hz (funext fun i => norm_eq_zero.1 <| by
    simpa [u, (hd i).ne'] using congrFun h0 i)
  -- Row `i` of `A z = μ z` and the triangle inequality give `‖μ‖ ‖z i‖ ≤ d i * (B u) i`.
  have hle : ‖μ‖ • u ≤ B *ᵥ u := fun i => by
    have hrow : ‖μ‖ * ‖z i‖ ≤ d i * (B *ᵥ u) i := by
      calc ‖μ‖ * ‖z i‖ = ‖(A *ᵥ z) i‖ := by simp [hAz]
        _ ≤ ∑ j, ‖A i j * z j‖ := norm_sum_le _ _
        _ ≤ ∑ j, d i * B i j * u j := by
          gcongr with j
          rw [norm_mul]
          calc ‖A i j‖ * ‖z j‖ = ‖A i j‖ * d j * u j := by
                simp only [u]
                field_simp [(hd j).ne']
            _ ≤ d i * B i j * u j := mul_le_mul_of_nonneg_right (h i j) (hu j)
        _ = d i * (B *ᵥ u) i := by simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc', div_le_iff₀ (hd i), mul_comm _ (d i)]
    exact hrow
  rw [← ofReal_norm]
  exact ofReal_le_spectralRadius_of_smul_le_mulVec hB hu hu0 hle

/-- **Comparison of spectral radii.** If a real square matrix `B` dominates a square matrix `A`
over a normed field `𝕜` entrywise, `‖A i j‖ ≤ B i j`, then the spectral radius of `A` over `𝕜` (the
largest norm of an eigenvalue of `A` lying in `𝕜`, or `0` if there is none) is at most that of `B`,
viewed as a complex matrix. For a real matrix `A`, its full spectral radius is bounded by taking
`𝕜 = ℂ` and `A.map (↑)`. -/
theorem spectralRadius_le_spectralRadius_of_norm_le {𝕜 : Type*} [NormedField 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n n ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i j) :
    spectralRadius 𝕜 A ≤ spectralRadius ℂ (B.map (↑) : Matrix n n ℂ) :=
  spectralRadius_le_spectralRadius_of_norm_mul_le (d := 1) (fun _ => one_pos) fun i j => by
    simpa using h i j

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
