/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block

/-!
# Circular convolution layers and their spectrum

A circular convolution layer acts on images on the discrete torus `ZMod n × ZMod n'` with `C`
channels: output channel `o` at the point `(r, t)` is the sum over input channels `c` and offsets
`(p, q)` of `K o c p q` times the input of channel `c` at `(r + p, t + q)`. This is the
multi-channel cross-correlation with a kernel `K` that wraps around the torus. This file computes
the singular values of such a layer from the Fourier transform of its kernel.

The two-dimensional Fourier basis diagonalizes every channel block of the layer at once. Its
matrix is therefore block diagonal in the Fourier basis, with one `O × C` block for each of the
`n n'` frequencies: the symbol `P(u, v)` of the kernel, its Fourier transform at `(u, v)`. Because
the Fourier basis is orthogonal, `Mᵀ M` for the layer matrix `M` is similar to the block-diagonal
matrix of the `P(u, v)ᴴ P(u, v)`, so the squared singular values of `M` are those of the symbols.

## Main definitions

* `TauCeti.circularConvMatrix K`: the matrix of the circular convolution with kernel `K`, with
  rows indexed by (output channel, torus point) and columns by (input channel, torus point).
* `TauCeti.convSymbol K u v`: the symbol of a real kernel at the frequency `(u, v)`, the complex
  `O × C` matrix `∑_{p, q} K o c p q e(u p / n) e(v q / n')`, where `e(t) = exp(2πi t)`.
* `TauCeti.fourierMatrix2 n n'`: the two-dimensional Fourier matrix, whose column at the frequency
  `(u, v)` is the character `(r, t) ↦ e(u r / n) e(v t / n')`.

## Main results

* `TauCeti.circularConvMatrix_mulVec`: the matrix acts by circular cross-correlation.
* `TauCeti.conjTranspose_fourierMatrix2_mul_fourierMatrix2`,
  `TauCeti.fourierMatrix2_mul_conjTranspose_fourierMatrix2`: `Fᴴ F = F Fᴴ = n n' • 1`.
* `TauCeti.circularConvMatrix_mul_kronecker_fourier`: the block diagonalization
  `M (1 ⊗ F) = (1 ⊗ F) diag(P(u, v))`.
* `TauCeti.charpoly_transpose_mul_circularConvMatrix`: the characteristic polynomial of `Mᵀ M` is
  the product over all frequencies of the characteristic polynomials of `P(u, v)ᴴ P(u, v)`.

## References

* H. Sedghi, V. Gupta and P. M. Long, *The singular values of convolutional layers*, ICLR 2019,
  arXiv:1805.10408v2: Eq. (5) (p. 5) for the matrix of the layer; Theorems 2 and 5 (p. 4) for the
  eigenvectors and eigenvalues of a doubly circulant block, Theorem 6 (p. 5) for the singular
  values, stated there for `O = C` on a square torus, and Theorem 8 (p. 6) for the regrouping of
  the diagonal entries by frequency. Their Fourier matrix carries a normalization `1 / n` that
  `TauCeti.fourierMatrix2` omits.

## Prior formalizations

* facebookresearch/atlas-lean (commit f99a5a5dc),
  `Atlas/StatisticalMechanics/Code/Onsager/BlockCirculant2D.lean`,
  `StatMech.Onsager.ons_det_blockCirculant2D`, proves that the determinant of a complex block
  circulant matrix on `ℤ/L × ℤ/L` with square blocks is the product of the determinants of its
  symbols. Nothing of it is used here.
-/

public section

open Finset Matrix
open scoped Kronecker

namespace TauCeti

variable {R : Type*} {O C n n' : ℕ}

/-! ### The matrix of a circular convolution -/

section ConvMatrix

/-- The matrix of the multi-channel circular convolution (cross-correlation) on the torus
`ZMod n × ZMod n'` with kernel `K`. Rows are indexed by an output channel and a torus point,
columns by an input channel and a torus point, and the entry in row `(o, (r, t))` and column
`(c, (r', t'))` is `K o c (r' - r) (t' - t)`. -/
def circularConvMatrix (K : Fin O → Fin C → ZMod n → ZMod n' → R) :
    Matrix (Fin O × (ZMod n × ZMod n')) (Fin C × (ZMod n × ZMod n')) R :=
  of fun i j ↦ K i.1 j.1 (j.2.1 - i.2.1) (j.2.2 - i.2.2)

/-- The entry of the circular convolution matrix in row `(o, (r, t))` and column `(c, (r', t'))`
is the kernel entry at the offset `(r' - r, t' - t)`. -/
@[simp]
theorem circularConvMatrix_apply (K : Fin O → Fin C → ZMod n → ZMod n' → R) (o : Fin O)
    (c : Fin C) (r r' : ZMod n) (t t' : ZMod n') :
    circularConvMatrix K (o, (r, t)) (c, (r', t')) = K o c (r' - r) (t' - t) :=
  (rfl)

/-- Mapping the entries of a circular convolution matrix maps the entries of its kernel. -/
@[simp]
theorem map_circularConvMatrix {S : Type*} (K : Fin O → Fin C → ZMod n → ZMod n' → R)
    (f : R → S) :
    (circularConvMatrix K).map f = circularConvMatrix fun o c p q ↦ f (K o c p q) :=
  (rfl)

/-- The circular convolution matrix acts as the circular cross-correlation with its kernel:
output channel `o` at the torus point `(r, t)` is the sum over input channels `c` and offsets
`(p, q)` of `K o c p q` times the input of channel `c` at `(r + p, t + q)`. -/
theorem circularConvMatrix_mulVec [NeZero n] [NeZero n'] [NonUnitalNonAssocSemiring R]
    (K : Fin O → Fin C → ZMod n → ZMod n' → R) (x : Fin C × (ZMod n × ZMod n') → R) (o : Fin O)
    (r : ZMod n) (t : ZMod n') :
    (circularConvMatrix K *ᵥ x) (o, (r, t)) =
      ∑ c, ∑ p, ∑ q, K o c p q * x (c, (r + p, t + q)) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, circularConvMatrix_apply]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addLeft r)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addLeft t)]
  simp

end ConvMatrix

/-! ### The symbol and the two-dimensional Fourier matrix -/

section Fourier

variable [NeZero n] [NeZero n']

/-- The symbol of a real kernel `K` at the frequency `(u, v)`: the complex `O × C` matrix with
entries `∑_{p, q} K o c p q e(u p / n) e(v q / n')`, where `e(t) = exp(2πi t)`, so that
`ZMod.stdAddChar (u * p) = e(u p / n)`. -/
noncomputable def convSymbol (K : Fin O → Fin C → ZMod n → ZMod n' → ℝ) (u : ZMod n)
    (v : ZMod n') : Matrix (Fin O) (Fin C) ℂ :=
  of fun o c ↦ ∑ p, ∑ q, (K o c p q : ℂ) * ZMod.stdAddChar (u * p) * ZMod.stdAddChar (v * q)

/-- The entry `(o, c)` of the symbol at `(u, v)` is the Fourier transform of `K o c` at
`(u, v)`, with the characters `p ↦ e(u p / n)` and `q ↦ e(v q / n')`. -/
@[simp]
theorem convSymbol_apply (K : Fin O → Fin C → ZMod n → ZMod n' → ℝ) (u : ZMod n) (v : ZMod n')
    (o : Fin O) (c : Fin C) :
    convSymbol K u v o c =
      ∑ p, ∑ q, (K o c p q : ℂ) * ZMod.stdAddChar (u * p) * ZMod.stdAddChar (v * q) :=
  (rfl)

variable (n n') in
/-- The two-dimensional Fourier matrix on the torus `ZMod n × ZMod n'`: its column at the
frequency `(u, v)` is the character `(r, t) ↦ e(u r / n) e(v t / n')`. It is the Kronecker
product of the conjugate transposes of the one-dimensional Fourier matrices `TauCeti.dftMatrix`. -/
noncomputable def fourierMatrix2 : Matrix (ZMod n × ZMod n') (ZMod n × ZMod n') ℂ :=
  (dftMatrix n)ᴴ ⊗ₖ (dftMatrix n')ᴴ

/-- The entry of the two-dimensional Fourier matrix at the point `(r, t)` and the frequency
`(u, v)` is `e(u r / n) e(v t / n')`. -/
@[simp]
theorem fourierMatrix2_apply (r u : ZMod n) (t v : ZMod n') :
    fourierMatrix2 n n' (r, t) (u, v) = ZMod.stdAddChar (u * r) * ZMod.stdAddChar (v * t) := by
  simp only [fourierMatrix2, kroneckerMap_apply, conjTranspose_dftMatrix_apply]

/-- The columns of the two-dimensional Fourier matrix are orthogonal, each of squared norm
`n n'`. -/
@[simp]
theorem conjTranspose_fourierMatrix2_mul_fourierMatrix2 :
    (fourierMatrix2 n n')ᴴ * fourierMatrix2 n n' = ((n * n' : ℕ) : ℂ) • 1 := by
  rw [fourierMatrix2, conjTranspose_kronecker, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, ← mul_kronecker_mul, dftMatrix_mul_conjTranspose_dftMatrix,
    dftMatrix_mul_conjTranspose_dftMatrix, smul_kronecker, kronecker_smul, one_kronecker_one,
    smul_smul, Nat.cast_mul]

/-- The rows of the two-dimensional Fourier matrix are orthogonal, each of squared norm
`n n'`. -/
@[simp]
theorem fourierMatrix2_mul_conjTranspose_fourierMatrix2 :
    fourierMatrix2 n n' * (fourierMatrix2 n n')ᴴ = ((n * n' : ℕ) : ℂ) • 1 := by
  rw [fourierMatrix2, conjTranspose_kronecker, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, ← mul_kronecker_mul, conjTranspose_dftMatrix_mul_dftMatrix,
    conjTranspose_dftMatrix_mul_dftMatrix, smul_kronecker, kronecker_smul, one_kronecker_one,
    smul_smul, Nat.cast_mul]

end Fourier

/-! ### Block diagonalization and the singular values -/

section Spectrum

variable [NeZero n] [NeZero n']

/-- The character of the frequency `(u, v)` is an eigenvector of each channel block of the
circular convolution: the sum over `(r', t')` of `K o c (r' - r) (t' - t) e(u r' / n) e(v t' / n')`
is `e(u r / n) e(v t / n')` times the entry `(o, c)` of the symbol at `(u, v)`. -/
theorem sum_mul_fourierMatrix2 (K : Fin O → Fin C → ZMod n → ZMod n' → ℝ) (o : Fin O) (c : Fin C)
    (r u : ZMod n) (t v : ZMod n') :
    ∑ r', ∑ t', (K o c (r' - r) (t' - t) : ℂ) * fourierMatrix2 n n' (r', t') (u, v) =
      fourierMatrix2 n n' (r, t) (u, v) * convSymbol K u v o c := by
  rw [← Equiv.sum_comp (Equiv.addLeft r)]
  simp only [convSymbol_apply, fourierMatrix2_apply, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addLeft t)]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, mul_add, AddChar.map_add_eq_mul]
  ring

/-- **Block diagonalization of the circular convolution** (Sedghi, Gupta and Long, the first step
of the proof of Theorem 6). With `M` the circular convolution matrix of a real kernel `K`, viewed
as a complex matrix, and `F` the two-dimensional Fourier matrix,
`M (1 ⊗ F) = (1 ⊗ F) diag(P(u, v))`, where `diag` places the symbol `P(u, v) = convSymbol K u v`
on the diagonal block of the frequency `(u, v)`. -/
theorem circularConvMatrix_mul_kronecker_fourier (K : Fin O → Fin C → ZMod n → ZMod n' → ℝ) :
    (circularConvMatrix K).map (algebraMap ℝ ℂ) * ((1 : Matrix (Fin C) (Fin C) ℂ) ⊗ₖ
        fourierMatrix2 n n') =
      ((1 : Matrix (Fin O) (Fin O) ℂ) ⊗ₖ fourierMatrix2 n n') *
        blockDiagonal fun f : ZMod n × ZMod n' ↦ convSymbol K f.1 f.2 := by
  refine Matrix.ext fun ⟨o, r, t⟩ ⟨c, u, v⟩ ↦ ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, map_apply,
    circularConvMatrix_apply, blockDiagonal_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', sum_ite_eq, mem_univ,
    ite_true, Complex.coe_algebraMap]
  exact sum_mul_fourierMatrix2 K o c r u t v

/-- **The singular values of the circular convolution** (Sedghi, Gupta and Long, Theorem 6). The
characteristic polynomial of `Mᵀ M`, for the circular convolution matrix `M` of a real kernel `K`,
mapped to `ℂ[X]`, is the product over all `n n'` frequencies `(u, v)` of the characteristic
polynomials of `P(u, v)ᴴ P(u, v)`, where `P(u, v) = convSymbol K u v`. So the eigenvalues of
`Mᵀ M` (the squared singular values of `M`) are, with multiplicity, those of the matrices
`P(u, v)ᴴ P(u, v)` together. -/
theorem charpoly_transpose_mul_circularConvMatrix (K : Fin O → Fin C → ZMod n → ZMod n' → ℝ) :
    ((circularConvMatrix K)ᵀ * circularConvMatrix K).charpoly.map (algebraMap ℝ ℂ) =
      ∏ f : ZMod n × ZMod n', ((convSymbol K f.1 f.2)ᴴ * convSymbol K f.1 f.2).charpoly := by
  set M := (circularConvMatrix K).map (algebraMap ℝ ℂ) with hM
  set A := (1 : Matrix (Fin C) (Fin C) ℂ) ⊗ₖ fourierMatrix2 n n' with hA
  set B := blockDiagonal fun f : ZMod n × ZMod n' ↦ convSymbol K f.1 f.2 with hB
  set N : ℂ := ((n * n' : ℕ) : ℂ)
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero (NeZero.ne n) (NeZero.ne n'))
  -- `A / √N` is unitary.
  have hAA : A * Aᴴ = N • 1 := by
    rw [hA, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul,
      fourierMatrix2_mul_conjTranspose_fourierMatrix2, kronecker_smul, one_kronecker_one]
  have hOO : ((1 : Matrix (Fin O) (Fin O) ℂ) ⊗ₖ fourierMatrix2 n n')ᴴ *
      ((1 : Matrix (Fin O) (Fin O) ℂ) ⊗ₖ fourierMatrix2 n n') = N • 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul,
      conjTranspose_fourierMatrix2_mul_fourierMatrix2, kronecker_smul, one_kronecker_one]
  -- Conjugating `Mᴴ M` by `A` gives `N • Bᴴ B`, by the block diagonalization.
  have hMA : M * A = ((1 : Matrix (Fin O) (Fin O) ℂ) ⊗ₖ fourierMatrix2 n n') * B :=
    circularConvMatrix_mul_kronecker_fourier K
  have hconj : Aᴴ * (Mᴴ * M * A) = N • (Bᴴ * B) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ← conjTranspose_mul, hMA, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ _ B, hOO, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  -- `M` is real, so `Mᴴ M` is `Mᵀ M` mapped to `ℂ`.
  have hreal : ((circularConvMatrix K)ᵀ * circularConvMatrix K).map (algebraMap ℝ ℂ) = Mᴴ * M := by
    rw [Matrix.map_mul, hM, ← conjTranspose_map _ fun x ↦ by simp,
      conjTranspose_eq_transpose_of_trivial]
  rw [← charpoly_map, hreal,
    ← (by rw [Matrix.mul_assoc, Matrix.mul_smul, hAA, smul_smul, inv_mul_cancel₀ hN0, one_smul,
      Matrix.mul_one] : Mᴴ * M * A * (N⁻¹ • Aᴴ) = Mᴴ * M),
    charpoly_mul_comm, Matrix.smul_mul, hconj, smul_smul, inv_mul_cancel₀ hN0, one_smul, hB,
    blockDiagonal_conjTranspose, ← blockDiagonal_mul, charpoly_blockDiagonal]

end Spectrum

end TauCeti
