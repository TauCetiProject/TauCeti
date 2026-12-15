/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import TauCeti.Analysis.Fourier.ZMod.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Von Neumann analysis of two-level schemes on periodic grids

A stencil is a finitely supported family `a : ℤ →₀ ℂ`. Its symbol is the trigonometric polynomial
`θ ↦ ∑ₘ aₘ e^{i m θ}`, and its matrix on the periodic grid `ZMod N` sends a grid function `u` to
`j ↦ ∑ₘ aₘ u (j + m)`: it is the circulant matrix whose first column puts `aₘ` in row `-m`.

The discrete Fourier matrix diagonalizes every stencil matrix, with the symbol at the grid
frequencies `2πk/N` on the diagonal. For the two-level scheme `B u' = A u`, with the stencil
matrices `A` and `B` of `a` and `b`, the `ℓ²` operator norm of `(B⁻¹ A)ⁿ` is therefore the `n`-th
power of the largest modulus of the amplification factor `ρ_a / ρ_b` at the grid frequencies.

## Main definitions

* `TauCeti.stencilSymbol a θ`: the symbol `∑ₘ aₘ e^{i m θ}` of the stencil `a`.
* `TauCeti.stencilMatrix a N`: the matrix of the stencil `a` on `ZMod N`.

## Main statements

* `TauCeti.stencilSymbol_single`, `TauCeti.stencilMatrix_single_zero_one`: the symbol of a
  single point and the matrix of `δ₀`.
* `TauCeti.dft_stencilMatrix_col_zero`: the discrete Fourier transform of the first column of
  the stencil matrix is the symbol at the grid frequencies `2πk/N`.
* `TauCeti.stencilMatrix_eq_inv_dftMatrix_mul_diagonal_mul`: the Fourier matrix conjugates the
  stencil matrix to the diagonal matrix of the symbol at the grid frequencies.
* `TauCeti.norm_toEuclideanCLM_pow`: the `ℓ²` operator norm of `((B⁻¹ A)ⁿ)` is the `n`-th power of
  the sup norm of `k ↦ ρ_a (2πk/N) / ρ_b (2πk/N)`.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, unpublished text, 1996 (author's page; page numbers of the chapter files):
  Theorems 3.3 and 3.4, pp. 138 and 141.
-/

public section

open Matrix Real

namespace TauCeti

/-- The symbol of the stencil `a`: `θ ↦ ∑ₘ aₘ e^{i m θ}`. -/
noncomputable def stencilSymbol (a : ℤ →₀ ℂ) (θ : ℝ) : ℂ :=
  a.sum fun m c => c * Complex.exp (m * θ * Complex.I)

/-- The matrix of the stencil `a` on `ZMod N`, sending `u` to `j ↦ ∑ₘ aₘ u (j + m)`: the
circulant matrix whose first column puts `aₘ` in row `-m`. -/
noncomputable def stencilMatrix (a : ℤ →₀ ℂ) (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.circulant fun r => a.sum fun m c => if ((-m : ℤ) : ZMod N) = r then c else 0

/-- The symbol of the stencil `c δₘ` is `θ ↦ c e^{i m θ}`. -/
@[simp]
theorem stencilSymbol_single (m : ℤ) (c : ℂ) (θ : ℝ) :
    stencilSymbol (Finsupp.single m c) θ = c * Complex.exp (m * θ * Complex.I) :=
  Finsupp.sum_single_index (zero_mul _)

/-- The matrix of the stencil `δ₀` is the identity. -/
@[simp]
theorem stencilMatrix_single_zero_one (N : ℕ) : stencilMatrix (Finsupp.single 0 1) N = 1 := by
  rw [stencilMatrix, ← circulant_single_one ℂ (ZMod N)]
  congr 1
  funext r
  simp [Pi.single_apply, eq_comm]

/-- The discrete Fourier transform of the first column of the matrix of the stencil `a` on
`ZMod N` is the symbol of `a` at the grid frequencies: its value at `k` is `ρ_a (2πk/N)`. -/
theorem dft_stencilMatrix_col_zero (a : ℤ →₀ ℂ) (N : ℕ) [NeZero N] :
    ZMod.dft (fun r => stencilMatrix a N r 0) =
      fun k : ZMod N => stencilSymbol a (2 * π * k.val / N) := by
  funext k
  simp only [stencilMatrix, circulant_apply, sub_zero, ZMod.dft_apply, smul_eq_mul, stencilSymbol,
    Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : -(((-m : ℤ) : ZMod N) * k) = ((m * k.val : ℤ) : ZMod N) := by
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  rw [mul_comm, hm, ZMod.stdAddChar_coe]
  congr 2
  push_cast
  ring

/-- The Fourier matrix conjugates the matrix of the stencil `a` on `ZMod N` to the diagonal
matrix with the symbol of `a` at the frequency `2πk/N` in place `k`. -/
theorem stencilMatrix_eq_inv_dftMatrix_mul_diagonal_mul (a : ℤ →₀ ℂ) (N : ℕ) [NeZero N] :
    stencilMatrix a N = (dftMatrix N)⁻¹ *
      diagonal (fun k : ZMod N => stencilSymbol a (2 * π * k.val / N)) * dftMatrix N := by
  have hcol : stencilMatrix a N = circulant fun r => stencilMatrix a N r 0 := by
    ext i j
    rw [stencilMatrix, circulant_apply, circulant_apply, circulant_apply, sub_zero]
  rw [hcol, circulant_eq_inv_dftMatrix_mul_diagonal_mul, dft_stencilMatrix_col_zero]

/-- The `ℓ²` operator norm of the `n`-th power of the two-level scheme `B u' = A u` on
`ZMod N` is the `n`-th power of the largest modulus of its amplification factor at the grid
frequencies `2πk/N`. -/
theorem norm_toEuclideanCLM_pow (a b : ℤ →₀ ℂ) (N : ℕ) [NeZero N]
    (hb : ∀ k : ZMod N, stencilSymbol b (2 * π * k.val / N) ≠ 0) (n : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (((stencilMatrix b N)⁻¹ * stencilMatrix a N) ^ n)‖ =
      ‖fun k : ZMod N =>
        stencilSymbol a (2 * π * k.val / N) / stencilSymbol b (2 * π * k.val / N)‖ ^ n := by
  rw [stencilMatrix_eq_inv_dftMatrix_mul_diagonal_mul a,
    stencilMatrix_eq_inv_dftMatrix_mul_diagonal_mul b]
  set F := dftMatrix N
  set sa := fun k : ZMod N => stencilSymbol a (2 * π * k.val / N)
  set sb := fun k : ZMod N => stencilSymbol b (2 * π * k.val / N)
  have hdet : IsUnit F.det := (isUnit_iff_isUnit_det _).mp (isUnit_dftMatrix N)
  have hone : F⁻¹ * diagonal 1 * F = 1 := by
    rw [diagonal_one', Matrix.mul_one, nonsing_inv_mul _ hdet]
  have hmul (w w' : ZMod N → ℂ) :
      F⁻¹ * diagonal w * F * (F⁻¹ * diagonal w' * F) = F⁻¹ * diagonal (w * w') * F := by
    simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hdet]
    rw [← Matrix.mul_assoc (diagonal w), diagonal_mul_diagonal, Pi.mul_def]
  have hpow (w : ZMod N → ℂ) (n : ℕ) :
      (F⁻¹ * diagonal w * F) ^ n = F⁻¹ * diagonal (w ^ n) * F := by
    induction n with
    | zero => rw [pow_zero, pow_zero, hone]
    | succ n ih => rw [pow_succ, ih, hmul, pow_succ]
  have hinv : (F⁻¹ * diagonal sb * F)⁻¹ = F⁻¹ * diagonal sb⁻¹ * F := by
    refine inv_eq_left_inv ?_
    have h1 : sb⁻¹ * sb = 1 := funext fun k ↦ inv_mul_cancel₀ (hb k)
    rw [hmul, h1, hone]
  have hdiv : sb⁻¹ * sa = fun k ↦ sa k / sb k := by
    funext k
    exact inv_mul_eq_div (sb k) (sa k)
  rw [hinv, hmul, hpow, ← LinearEquiv.apply_symm_apply ZMod.dft ((sb⁻¹ * sa) ^ n),
    ← circulant_eq_inv_dftMatrix_mul_diagonal_mul, norm_toEuclideanCLM_circulant,
    LinearEquiv.apply_symm_apply, Pi.norm_pow, hdiv]

/-- The shift `u ↦ u (· + 1)` on `ZMod N` has powers of norm `1`. -/
example (N : ℕ) [NeZero N] (n : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (((stencilMatrix (Finsupp.single 0 1) N)⁻¹ *
      stencilMatrix (Finsupp.single 1 1) N) ^ n)‖ = 1 := by
  rw [norm_toEuclideanCLM_pow _ _ N (fun k ↦ by simp) n]
  set g := fun k : ZMod N => stencilSymbol (Finsupp.single 1 1) (2 * π * k.val / N) /
    stencilSymbol (Finsupp.single 0 1) (2 * π * k.val / N) with hg
  have h (k : ZMod N) : ‖g k‖ = 1 := by
    simp only [hg, stencilSymbol_single, Int.cast_one, Int.cast_zero, one_mul, zero_mul,
      Complex.exp_zero, div_one]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ (h k).le)
    ((h 0).symm.le.trans (norm_le_pi_norm g 0)), one_pow]

end TauCeti
