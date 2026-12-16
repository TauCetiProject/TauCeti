/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Von Neumann analysis of two-level schemes on periodic grids

A stencil is a finitely supported family `a : ℤ →₀ ℂ`. Its symbol is the trigonometric polynomial
`θ ↦ ∑ₘ aₘ e^{i m θ}`, and its matrix on the periodic grid `ZMod N` sends a grid function `u` to
`j ↦ ∑ₘ aₘ u (j + m)`: it is the circulant matrix whose first column has in row `r` the sum of
all `aₘ` with `-m = r` in `ZMod N`.

For `N > 0`, the discrete Fourier matrix diagonalizes every stencil matrix, with the symbol at the
grid frequencies `2πk/N` on the diagonal. For the two-level scheme `B u' = A u`, with the stencil
matrices `A` and `B` of `a` and `b`, if the symbol `ρ_b` is nonzero at every grid frequency, then
the `ℓ²` operator norm of `(B⁻¹ A)ⁿ` is the `n`-th power of the largest modulus of the
amplification factor `ρ_a / ρ_b` at the grid frequencies.

## Main definitions

* `TauCeti.stencilSymbol a θ`: the symbol `∑ₘ aₘ e^{i m θ}` of the stencil `a`.
* `TauCeti.stencilMatrix a N`: the matrix of the stencil `a` on `ZMod N`.

## Main statements

* `TauCeti.stencilSymbol_def`, `TauCeti.stencilMatrix_apply`, `TauCeti.stencilMatrix_mulVec`: the
  symbol as a sum, the entries of the stencil matrix, and its action on grid functions.
* `TauCeti.continuous_stencilSymbol`, `TauCeti.stencilSymbol_periodic`: the symbol is continuous
  and `2π`-periodic.
* `TauCeti.stencilSymbol_single`, `TauCeti.stencilMatrix_single`: the symbol and the matrix of a
  single point; `TauCeti.stencilMatrix_single_zero_one`: the matrix of `δ₀` is `1`.
* `TauCeti.dft_stencilMatrix_col_zero`: for `N > 0`, the discrete Fourier transform of the first
  column of the stencil matrix is the symbol at the grid frequencies `2πk/N`.
* `TauCeti.stencilMatrix_eq_inv_dftMatrix_mul_diagonal_mul`: for `N > 0`, the Fourier matrix
  conjugates the stencil matrix to the diagonal matrix of the symbol at the grid frequencies.
* `TauCeti.norm_toEuclideanCLM_circulant_inv_mul_pow`: if `ZMod.dft w` has no zero, the `ℓ²`
  operator norm of `((circulant w)⁻¹ * circulant v) ^ n` is `‖ZMod.dft v / ZMod.dft w‖ ^ n`.
* `TauCeti.norm_toEuclideanCLM_stencilMatrix_inv_mul_pow`: for `N > 0`, if `ρ_b (2πk/N) ≠ 0` for
  every `k`, the `ℓ²` operator norm of `((B⁻¹ A)ⁿ)` is the `n`-th power of the sup norm of
  `k ↦ ρ_a (2πk/N) / ρ_b (2πk/N)`.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, unpublished text, 1996 (author's page; page numbers of the chapter files):
  Theorems 3.3 and 3.4, pp. 138 and 141.
-/

public section

open Matrix Real

namespace TauCeti

/-- The symbol of the stencil `a`: `θ ↦ ∑ₘ aₘ e^{i m θ}`, the Laurent polynomial with the
coefficients `a` at the unit `e^{iθ}`. -/
noncomputable def stencilSymbol (a : ℤ →₀ ℂ) (θ : ℝ) : ℂ :=
  LaurentPolynomial.leval ℂ (Units.mk0 (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _))
    (AddMonoidAlgebra.ofCoeff a)

/-- The matrix of the stencil `a` on `ZMod N`, sending `u` to `j ↦ ∑ₘ aₘ u (j + m)`: the
circulant matrix whose first column has in row `r` the sum of all `aₘ` with `-m = r` in
`ZMod N`. -/
noncomputable def stencilMatrix (a : ℤ →₀ ℂ) (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.circulant ⇑(a.mapDomain fun m : ℤ ↦ ((-m : ℤ) : ZMod N))

/-- The symbol of the stencil `a` as a sum over its support. -/
theorem stencilSymbol_def (a : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol a θ = a.sum fun m c ↦ c * Complex.exp (m * θ * Complex.I) := by
  rw [stencilSymbol, LaurentPolynomial.leval_apply, LaurentPolynomial.smeval_eq_sum,
    AddMonoidAlgebra.coeff_ofCoeff]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, mul_assoc (m : ℂ),
    Complex.exp_intCast_mul]

/-- The symbol of the stencil `c δₘ` is `θ ↦ c e^{i m θ}`. -/
@[simp]
theorem stencilSymbol_single (m : ℤ) (c : ℂ) (θ : ℝ) :
    stencilSymbol (Finsupp.single m c) θ = c * Complex.exp (m * θ * Complex.I) := by
  rw [stencilSymbol, AddMonoidAlgebra.ofCoeff_single, LaurentPolynomial.leval_apply,
    LaurentPolynomial.smeval_single, smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    mul_assoc (m : ℂ), Complex.exp_intCast_mul]

@[simp]
theorem stencilSymbol_zero (θ : ℝ) : stencilSymbol 0 θ = 0 := by
  simp only [stencilSymbol, AddMonoidAlgebra.ofCoeff_zero, map_zero]

@[simp]
theorem stencilSymbol_add (a b : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (a + b) θ = stencilSymbol a θ + stencilSymbol b θ := by
  simp only [stencilSymbol, AddMonoidAlgebra.ofCoeff_add, map_add]

@[simp]
theorem stencilSymbol_sub (a b : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (a - b) θ = stencilSymbol a θ - stencilSymbol b θ := by
  simp only [stencilSymbol, AddMonoidAlgebra.ofCoeff_sub, map_sub]

@[simp]
theorem stencilSymbol_smul (c : ℂ) (a : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (c • a) θ = c * stencilSymbol a θ := by
  simp only [stencilSymbol, AddMonoidAlgebra.ofCoeff_smul, map_smul, smul_eq_mul]

/-- The symbol of a stencil is continuous. -/
theorem continuous_stencilSymbol (a : ℤ →₀ ℂ) : Continuous (stencilSymbol a) := by
  rw [funext (stencilSymbol_def a)]
  simp only [Finsupp.sum]
  exact continuous_finsetSum _ fun m _ ↦ by fun_prop

/-- The symbol of a stencil is `2π`-periodic. -/
theorem stencilSymbol_periodic (a : ℤ →₀ ℂ) : Function.Periodic (stencilSymbol a) (2 * π) := by
  intro θ
  rw [stencilSymbol_def, stencilSymbol_def]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [show (m : ℂ) * ↑(θ + 2 * π) * Complex.I = m * θ * Complex.I + m * (2 * π * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The entry of the stencil matrix in row `i` and column `j` is the sum of all `aₘ` with
`-m = i - j` in `ZMod N`. -/
theorem stencilMatrix_apply (a : ℤ →₀ ℂ) (N : ℕ) (i j : ZMod N) :
    stencilMatrix a N i j = a.mapDomain (fun m : ℤ ↦ ((-m : ℤ) : ZMod N)) (i - j) :=
  circulant_apply _ _ _

/-- The stencil matrix sends the grid function `u` to `j ↦ ∑ₘ aₘ u (j + m)`. -/
theorem stencilMatrix_mulVec (a : ℤ →₀ ℂ) (N : ℕ) [NeZero N] (u : ZMod N → ℂ) (j : ZMod N) :
    (stencilMatrix a N *ᵥ u) j = a.sum fun m c ↦ c * u (j + (m : ZMod N)) := by
  simp only [mulVec, dotProduct, stencilMatrix_apply]
  rw [← (Equiv.subLeft j).sum_comp]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [← Finsupp.sum_fintype (a.mapDomain fun m : ℤ ↦ ((-m : ℤ) : ZMod N))
      (fun r c ↦ c * u (j - r)) (fun _ ↦ zero_mul _),
    Finsupp.sum_mapDomain_index (h := fun r c ↦ c * u (j - r)) (fun _ ↦ zero_mul _)
      (fun _ _ _ ↦ add_mul _ _ _)]
  simp only [Int.cast_neg, sub_neg_eq_add]

@[simp]
theorem stencilMatrix_zero (N : ℕ) : stencilMatrix 0 N = 0 := by
  rw [stencilMatrix, Finsupp.mapDomain_zero, Finsupp.coe_zero, circulant_zero]

@[simp]
theorem stencilMatrix_add (a b : ℤ →₀ ℂ) (N : ℕ) :
    stencilMatrix (a + b) N = stencilMatrix a N + stencilMatrix b N := by
  rw [stencilMatrix, Finsupp.mapDomain_add, Finsupp.coe_add, circulant_add, stencilMatrix,
    stencilMatrix]

@[simp]
theorem stencilMatrix_sub (a b : ℤ →₀ ℂ) (N : ℕ) :
    stencilMatrix (a - b) N = stencilMatrix a N - stencilMatrix b N :=
  eq_sub_of_add_eq (by rw [← stencilMatrix_add, sub_add_cancel])

@[simp]
theorem stencilMatrix_smul (c : ℂ) (a : ℤ →₀ ℂ) (N : ℕ) :
    stencilMatrix (c • a) N = c • stencilMatrix a N := by
  rw [stencilMatrix, Finsupp.mapDomain_smul, Finsupp.coe_smul, circulant_smul, stencilMatrix]

/-- The matrix of the stencil `c δₘ` is the circulant matrix with first column `c` times the
indicator of `-m`. -/
theorem stencilMatrix_single (m : ℤ) (c : ℂ) (N : ℕ) :
    stencilMatrix (Finsupp.single m c) N = circulant (Pi.single ((-m : ℤ) : ZMod N) c) := by
  rw [stencilMatrix, Finsupp.mapDomain_single, Finsupp.coe_single]

/-- The matrix of the stencil `δ₀` is the identity. -/
@[simp]
theorem stencilMatrix_single_zero_one (N : ℕ) : stencilMatrix (Finsupp.single 0 1) N = 1 := by
  rw [stencilMatrix_single, neg_zero, Int.cast_zero, circulant_single_one]

/-- For `N > 0`, the discrete Fourier transform of the first column of the matrix of the stencil
`a` on `ZMod N` is the symbol of `a` at the grid frequencies: its value at `k` is
`ρ_a (2πk/N)`. -/
theorem dft_stencilMatrix_col_zero (a : ℤ →₀ ℂ) (N : ℕ) [NeZero N] :
    ZMod.dft (fun r ↦ stencilMatrix a N r 0) =
      fun k : ZMod N ↦ stencilSymbol a (2 * π * k.val / N) := by
  funext k
  simp only [stencilMatrix, circulant_col_zero_eq, ZMod.dft_apply, smul_eq_mul]
  rw [← Finsupp.sum_fintype (a.mapDomain fun m : ℤ ↦ ((-m : ℤ) : ZMod N))
      (fun r c ↦ (ZMod.stdAddChar (-(r * k)) : ℂ) * c) (fun _ ↦ mul_zero _),
    Finsupp.sum_mapDomain_index (h := fun r c ↦ (ZMod.stdAddChar (-(r * k)) : ℂ) * c)
      (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _), stencilSymbol_def]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  have hm : -(((-m : ℤ) : ZMod N) * k) = ((m * k.val : ℤ) : ZMod N) := by
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  rw [mul_comm, hm, ZMod.stdAddChar_coe]
  congr 2
  push_cast
  ring

/-- For `N > 0`, the Fourier matrix conjugates the matrix of the stencil `a` on `ZMod N` to the
diagonal matrix with the symbol of `a` at the frequency `2πk/N` in place `k`. -/
theorem stencilMatrix_eq_inv_dftMatrix_mul_diagonal_mul (a : ℤ →₀ ℂ) (N : ℕ) [NeZero N] :
    stencilMatrix a N = (dftMatrix N)⁻¹ *
      diagonal (fun k : ZMod N ↦ stencilSymbol a (2 * π * k.val / N)) * dftMatrix N := by
  have hcol : stencilMatrix a N = circulant fun r ↦ stencilMatrix a N r 0 := by
    simp only [stencilMatrix, circulant_col_zero_eq]
  rw [hcol, circulant_eq_inv_dftMatrix_mul_diagonal_mul, dft_stencilMatrix_col_zero]

/-- If the discrete Fourier transform of `w` has no zero, then the `ℓ²` operator norm of the
`n`-th power of `(circulant w)⁻¹ * circulant v` is the `n`-th power of the sup norm of
`ZMod.dft v / ZMod.dft w`. -/
theorem norm_toEuclideanCLM_circulant_inv_mul_pow {N : ℕ} [NeZero N] (v w : ZMod N → ℂ)
    (hw : ∀ k, ZMod.dft w k ≠ 0) (n : ℕ) :
    ‖toEuclideanCLM (𝕜 := ℂ) (((circulant w)⁻¹ * circulant v) ^ n)‖ =
      ‖ZMod.dft v / ZMod.dft w‖ ^ n := by
  have hdet : IsUnit (dftMatrix N).det := (isUnit_iff_isUnit_det _).mp (isUnit_dftMatrix N)
  -- `φ x = F⁻¹ * diagonal x * F` for the Fourier matrix `F`, as a monoid hom.
  let φ : (ZMod N → ℂ) →* Matrix (ZMod N) (ZMod N) ℂ :=
    (MulDistribMulAction.toMonoidHom _ (ConjAct.toConjAct (nonsingInvUnit _ hdet)⁻¹)).comp
      (diagonalRingHom (ZMod N) ℂ).toMonoidHom
  have hφ (u : ZMod N → ℂ) : circulant u = φ (ZMod.dft u) := by
    rw [circulant_eq_inv_dftMatrix_mul_diagonal_mul]
    rfl
  have hw' : IsUnit (ZMod.dft w) := Pi.isUnit_iff.2 fun k ↦ (hw k).isUnit
  have hinv : Ring.inverse (ZMod.dft w) * ZMod.dft v = ZMod.dft v / ZMod.dft w := by
    funext k
    have h1 := congrFun (Ring.inverse_mul_cancel _ hw') k
    rw [Pi.mul_apply, Pi.one_apply] at h1
    rw [Pi.mul_apply, Pi.div_apply, eq_inv_of_mul_eq_one_left h1, inv_mul_eq_div]
  rw [hφ v, hφ w, nonsing_inv_eq_ringInverse, ← hw'.map_ringInverse φ, ← map_mul φ, ← map_pow φ,
    ← LinearEquiv.apply_symm_apply ZMod.dft ((Ring.inverse (ZMod.dft w) * ZMod.dft v) ^ n), ← hφ,
    norm_toEuclideanCLM_circulant, LinearEquiv.apply_symm_apply, Pi.norm_pow, hinv]

/-- For `N > 0`, if the symbol of `b` is nonzero at every grid frequency `2πk/N`, then the `ℓ²`
operator norm of the `n`-th power of the two-level scheme `B u' = A u` on `ZMod N` is the
`n`-th power of the largest modulus of its amplification factor at the grid frequencies. -/
theorem norm_toEuclideanCLM_stencilMatrix_inv_mul_pow (a b : ℤ →₀ ℂ) (N : ℕ) [NeZero N]
    (hb : ∀ k : ZMod N, stencilSymbol b (2 * π * k.val / N) ≠ 0) (n : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (((stencilMatrix b N)⁻¹ * stencilMatrix a N) ^ n)‖ =
      ‖fun k : ZMod N ↦
        stencilSymbol a (2 * π * k.val / N) / stencilSymbol b (2 * π * k.val / N)‖ ^ n := by
  have hcol (c : ℤ →₀ ℂ) : stencilMatrix c N = circulant fun r ↦ stencilMatrix c N r 0 := by
    simp only [stencilMatrix, circulant_col_zero_eq]
  rw [hcol a, hcol b, norm_toEuclideanCLM_circulant_inv_mul_pow (fun r ↦ stencilMatrix a N r 0)
    (fun r ↦ stencilMatrix b N r 0) (by rw [dft_stencilMatrix_col_zero]; exact hb),
    dft_stencilMatrix_col_zero, dft_stencilMatrix_col_zero, Pi.div_def]

/-- The shift `u ↦ u (· + 1)` on `ZMod N` has powers of norm `1`. -/
example (N : ℕ) [NeZero N] (n : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (((stencilMatrix (Finsupp.single 0 1) N)⁻¹ *
      stencilMatrix (Finsupp.single 1 1) N) ^ n)‖ = 1 := by
  rw [norm_toEuclideanCLM_stencilMatrix_inv_mul_pow _ _ N (fun k ↦ by simp) n]
  obtain ⟨k, hk⟩ := Pi.exists_norm_apply_eq_norm fun k : ZMod N ↦
    stencilSymbol (Finsupp.single 1 1) (2 * π * k.val / N) /
      stencilSymbol (Finsupp.single 0 1) (2 * π * k.val / N)
  rw [← hk]
  simp only [stencilSymbol_single, Int.cast_one, Int.cast_zero, one_mul, zero_mul,
    Complex.exp_zero, div_one, Complex.norm_exp_ofReal_mul_I, one_pow]

end TauCeti
