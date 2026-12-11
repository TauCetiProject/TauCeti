/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.NeumannSeries

/-!
# Weak regular splittings

A splitting `A = M - N` of a real square matrix, with `M` invertible, is *weak regular* if `M⁻¹`
and the iteration matrix `G = M⁻¹ * N` are entrywise nonnegative. Regular splittings, those with
`M⁻¹` and `N` entrywise nonnegative, are weak regular.

For a weak regular splitting the stationary iteration `x ↦ G *ᵥ x + M⁻¹ *ᵥ b` converges, that is
the spectral radius of `G` over `ℂ` is less than one, if and only if `A` is invertible with
entrywise nonnegative inverse.

The proof uses `A = M * (1 - G)`. If the spectral radius of `G` is less than one, the Neumann
series criterion `Matrix.spectralRadius_map_lt_one_iff_isUnit_one_sub_and_inv_nonneg` shows
that `1 - G` is invertible with nonnegative inverse, so `A⁻¹ = (1 - G)⁻¹ * M⁻¹` is nonnegative.
Conversely, let `y` be a nonnegative Perron eigenvector of `Gᵀ`, with eigenvalue the spectral
radius `r` of `G`, and let `w = A⁻¹ *ᵥ 1 ≥ 0`. Then `(1 - G) *ᵥ w = M⁻¹ *ᵥ 1`, and pairing
with `y` gives `(1 - r) (y ⬝ᵥ w) = y ⬝ᵥ (M⁻¹ *ᵥ 1) > 0`, so `r < 1`.

The hypothesis that `M⁻¹ * N` is nonnegative cannot be dropped: for `M = 1` and `N = -2` of order
one, `A⁻¹ = 1/3` is nonnegative while the spectral radius of `M⁻¹ * N` is `2`.

## Main results

* `Matrix.spectralRadius_inv_mul_lt_one_iff_of_weakRegular`: for a weak regular splitting
  `A = M - N`, the spectral radius of `M⁻¹ * N` over `ℂ` is less than one if and only if `A` is
  invertible with entrywise nonnegative inverse.
* `Matrix.spectralRadius_inv_mul_lt_one_iff`: the same criterion for a regular splitting.

## References

* R. S. Varga, *Matrix Iterative Analysis*, second edition, Springer, 2000: Definition 3.28, p. 95,
  and Theorem 3.37, p. 99.
* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Springer, 2016: Definitions 7.9 and 7.10, p. 141.

The statement and the factorization `A = M * (1 - G)` are adapted from the Lean project
`lean-NASC` (https://github.com/bjbraams/lean-NASC), file `NASC/IterativeMethods/Stationary.lean`
(`inverse_nonneg_iff_spectralRadius_lt_one`), there on `Fin n` with determinant hypotheses; the
proofs here go through the Neumann series criterion and the Perron eigenvector of `Gᵀ`.
-/

public section

open scoped Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Weak regular splittings.** Let `A = M - N` with `M` invertible, `M⁻¹` entrywise nonnegative
and `M⁻¹ * N` entrywise nonnegative. Then the spectral radius of `M⁻¹ * N`, viewed as a complex
matrix, is less than one if and only if `A` is invertible with entrywise nonnegative inverse. -/
theorem spectralRadius_inv_mul_lt_one_iff_of_weakRegular {A M N : Matrix ι ι ℝ}
    (hAMN : A = M - N) (hM : IsUnit M) (hMinv : ∀ i j, 0 ≤ M⁻¹ i j)
    (hG : ∀ i j, 0 ≤ (M⁻¹ * N) i j) :
    spectralRadius ℂ ((M⁻¹ * N).map ((↑) : ℝ → ℂ)) < 1 ↔ IsUnit A ∧ ∀ i j, 0 ≤ A⁻¹ i j := by
  have hfac := inv_mul_eq_one_sub_inv_mul hAMN hM
  set G := M⁻¹ * N
  have hMd : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hM
  have hA : A = M * (1 - G) := by rw [← hfac, mul_nonsing_inv_cancel_left _ _ hMd]
  constructor
  · intro hρ
    obtain ⟨hu, hinv⟩ := (spectralRadius_map_lt_one_iff_isUnit_one_sub_and_inv_nonneg hG).1 hρ
    refine ⟨hA ▸ hM.mul hu, fun i j ↦ ?_⟩
    rw [hA, mul_inv_rev, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hinv i k) (hMinv k j)
  · rintro ⟨hAu, hAinv⟩
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [Subsingleton.elim (G.map ((↑) : ℝ → ℂ)) 0, spectralRadius_zero]
      exact zero_lt_one
    obtain ⟨r, -, hρ, y, hy, hy0, hGy⟩ := exists_mulVec_eq_smul_of_nonneg (A := Gᵀ) fun i j ↦ hG j i
    rw [← spectralRadius_transpose, ← transpose_map, hρ, ENNReal.ofReal_lt_one]
    set w := A⁻¹ *ᵥ (1 : ι → ℝ)
    have hw : 0 ≤ w := mulVec_nonneg hAinv fun _ ↦ zero_le_one
    have hGw : (1 - G) *ᵥ w = M⁻¹ *ᵥ 1 := by
      rw [← hfac, ← mulVec_mulVec, mulVec_mulVec _ A,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hAu), one_mulVec]
    have hpair : y ⬝ᵥ ((1 - G) *ᵥ w) = (1 - r) * (y ⬝ᵥ w) := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_mulVec y G, ← mulVec_transpose, hGy,
        smul_dotProduct, smul_eq_mul]
      ring
    -- The row vector `z = y ᵥ* M⁻¹` is nonnegative and nonzero, so `z ⬝ᵥ 1 > 0`.
    have hz : 0 ≤ y ᵥ* M⁻¹ := fun j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hy k) (hMinv k j)
    have hz0 : y ᵥ* M⁻¹ ≠ 0 := fun h ↦ hy0 <| by
      rw [← vecMul_one y, ← nonsing_inv_mul _ hMd, ← vecMul_vecMul, h, zero_vecMul]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hz0
    have hpos : 0 < y ⬝ᵥ (M⁻¹ *ᵥ 1) := by
      rw [dotProduct_mulVec, dotProduct_one]
      exact Finset.sum_pos' (fun k _ ↦ hz k) ⟨j, Finset.mem_univ j, (hz j).lt_of_ne' hj⟩
    rw [← hGw, hpair] at hpos
    nlinarith [dotProduct_nonneg_of_nonneg hy hw]

/-- **Regular splittings.** Let `A = M - N` with `M` invertible, `M⁻¹` entrywise nonnegative and
`N` entrywise nonnegative. Then the spectral radius of `M⁻¹ * N`, viewed as a complex matrix, is
less than one if and only if `A` is invertible with entrywise nonnegative inverse. -/
theorem spectralRadius_inv_mul_lt_one_iff {A M N : Matrix ι ι ℝ} (hAMN : A = M - N)
    (hM : IsUnit M) (hMinv : ∀ i j, 0 ≤ M⁻¹ i j) (hN : ∀ i j, 0 ≤ N i j) :
    spectralRadius ℂ ((M⁻¹ * N).map ((↑) : ℝ → ℂ)) < 1 ↔ IsUnit A ∧ ∀ i j, 0 ≤ A⁻¹ i j :=
  spectralRadius_inv_mul_lt_one_iff_of_weakRegular hAMN hM hMinv fun i j ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hMinv i k) (hN k j)

end Matrix
