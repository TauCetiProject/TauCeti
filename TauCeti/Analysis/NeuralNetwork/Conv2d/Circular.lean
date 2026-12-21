/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Composition
public import TauCeti.Analysis.Fourier.ZMod.Product
public import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Algebra.Group.AddChar.Prod
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Circulant

/-!
# Circular convolution layers and their spectrum

A circular convolution layer acts on images on the discrete torus `ZMod n × ZMod n'` with `C`
channels: output channel `o` at the point `(r, t)` is the sum over input channels `c` and offsets
`(p, q)` of `K o c p q` times the input of channel `c` at `(r + p, t + q)`. This is the
multi-channel cross-correlation with a kernel `K` that wraps around the torus. This file computes
the singular values and the `ℓ²` operator norm of such a layer from the Fourier transform of its
kernel.

The two-dimensional Fourier basis diagonalizes every channel block of the layer at once. Its
matrix is therefore block diagonal in the Fourier basis, with one `O × C` block for each of the
`n n'` frequencies: the symbol `P(u, v)` of the kernel, its Fourier transform at `(u, v)`. Because
the Fourier basis is orthogonal, `Mᵀ M` for the layer matrix `M` is similar to the block-diagonal
matrix of the `P(u, v)ᴴ P(u, v)`, so the squared singular values of `M` are those of the symbols,
and the `ℓ²` operator norm of `M` is the largest `ℓ²` operator norm of a symbol.

## Main definitions

* `TauCeti.circularConvMatrix K`: the matrix of the circular convolution with kernel `K`, with
  rows indexed by (output channel, torus point) and columns by (input channel, torus point).
* `TauCeti.convSymbol K u v`: the symbol of a real kernel at the frequency `(u, v)`, the complex
  `O × C` matrix `∑_{p, q} K o c p q e(u p / n) e(v q / n')`, where `e(t) = exp(2πi t)`.

## Main results

* `TauCeti.circularConvMatrix_mulVec`: the matrix acts by circular cross-correlation.
* `TauCeti.circularConvMatrix_mul_kronecker_fourier`: the block diagonalization
  `M (1 ⊗ F) = (1 ⊗ F) diag(P(u, v))`, with `F = TauCeti.fourierMatrix2 n n'` the
  two-dimensional Fourier matrix.
* `TauCeti.conjTranspose_mul_circularConvMatrix_conj_kronecker_fourier`: conjugating `Mᴴ M` by
  `1 ⊗ F` gives `n n' • diag(P(u, v)ᴴ P(u, v))`.
* `TauCeti.charpoly_transpose_mul_circularConvMatrix`: the characteristic polynomial of `Mᵀ M` is
  the product over all frequencies of the characteristic polynomials of `P(u, v)ᴴ P(u, v)`.
* `TauCeti.l2_opNorm_circularConvMatrix`: the `ℓ²` operator norm of `M` is the largest `ℓ²`
  operator norm of the symbols `P(u, v)`.

## References

* H. Sedghi, V. Gupta and P. M. Long, *The singular values of convolutional layers*, ICLR 2019,
  arXiv:1805.10408v2: Eq. (5) (p. 5) for the matrix of the layer; Theorems 2 and 5 (p. 4) for the
  eigenvectors and eigenvalues of a doubly circulant block, Theorem 6 (p. 5) for the singular
  values, stated there for `O = C` on a square torus, and Theorem 8 (p. 6) for the regrouping of
  the diagonal entries by frequency; §2.1 (p. 5), after the proof of Theorem 5, for the operator
  norm as the largest singular value. Their Fourier matrix carries a normalization `1 / n` that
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
open scoped Kronecker Matrix.Norms.L2Operator

namespace TauCeti

variable {R : Type*} {O C n n' : ℕ}

/-! ### The matrix of a circular convolution -/

section ConvMatrix

/-- The matrix of the multi-channel circular convolution (cross-correlation) on the torus
`ZMod n × ZMod n'` with kernel `K`. Rows are indexed by an output channel and a torus point,
columns by an input channel and a torus point, and the entry in row `(o, (r, t))` and column
`(c, (r', t'))` is `K o c (r' - r) (t' - t)`: the block of the channels `(o, c)` is the transpose
of the circulant matrix of `K o c` on the torus. -/
def circularConvMatrix (K : Fin O → Fin C → ZMod n → ZMod n' → R) :
    Matrix (Fin O × (ZMod n × ZMod n')) (Fin C × (ZMod n × ZMod n')) R :=
  comp _ _ _ _ R (of fun o c ↦ (circulant fun x : ZMod n × ZMod n' ↦ K o c x.1 x.2)ᵀ)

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

/-! ### The symbol of a kernel -/

section Symbol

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

end Symbol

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
  -- The column of `F` at `(u, v)` is the product character of the torus.
  let ψ : AddChar (ZMod n × ZMod n') ℂ :=
    AddChar.coprodEquiv (ZMod.stdAddChar.mulShift u, ZMod.stdAddChar.mulShift v)
  have hψ : ∀ x, ψ x = fourierMatrix2 n n' x (u, v) := fun ⟨r', t'⟩ ↦ by
    simp [ψ, AddChar.mulShift_apply]
  have h := congrFun
    (circulant_mulVec_addChar (fun x : ZMod n × ZMod n' ↦ (K o c (-x.1) (-x.2) : ℂ)) ψ) (r, t)
  simp only [mulVec, dotProduct, circulant_apply, Fintype.sum_prod_type, Pi.smul_apply,
    smul_eq_mul, hψ, Prod.fst_sub, Prod.snd_sub, neg_sub] at h
  rw [h, mul_comm, convSymbol_apply, ← Equiv.sum_comp (Equiv.neg _)]
  refine congrArg _ (sum_congr rfl fun p _ ↦ ?_)
  rw [← Equiv.sum_comp (Equiv.neg _)]
  refine sum_congr rfl fun q _ ↦ ?_
  simp [mul_assoc]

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

/-- **The Fourier basis block-diagonalizes the Gram matrix of a circular convolution.** With `M`
the circular convolution matrix of a real kernel `K`, viewed as a complex matrix, and `F` the
two-dimensional Fourier matrix, conjugating `Mᴴ M` by `1 ⊗ F` gives `n n'` times the
block-diagonal matrix of the `P(u, v)ᴴ P(u, v)`, where `P(u, v) = convSymbol K u v`. -/
theorem conjTranspose_mul_circularConvMatrix_conj_kronecker_fourier
    (K : Fin O → Fin C → ZMod n → ZMod n' → ℝ) :
    ((1 : Matrix (Fin C) (Fin C) ℂ) ⊗ₖ fourierMatrix2 n n')ᴴ *
        (((circularConvMatrix K).map (algebraMap ℝ ℂ))ᴴ *
          (circularConvMatrix K).map (algebraMap ℝ ℂ)) *
        ((1 : Matrix (Fin C) (Fin C) ℂ) ⊗ₖ fourierMatrix2 n n') =
      ((n * n' : ℕ) : ℂ) • blockDiagonal fun f : ZMod n × ZMod n' ↦
        (convSymbol K f.1 f.2)ᴴ * convSymbol K f.1 f.2 := by
  set M := (circularConvMatrix K).map (algebraMap ℝ ℂ)
  set A := (1 : Matrix (Fin C) (Fin C) ℂ) ⊗ₖ fourierMatrix2 n n'
  set B := (1 : Matrix (Fin O) (Fin O) ℂ) ⊗ₖ fourierMatrix2 n n'
  set D := blockDiagonal fun f : ZMod n × ZMod n' ↦ convSymbol K f.1 f.2
  calc Aᴴ * (Mᴴ * M) * A = (M * A)ᴴ * (M * A) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (B * D)ᴴ * (B * D) := by rw [circularConvMatrix_mul_kronecker_fourier]
    _ = Dᴴ * (Bᴴ * B) * D := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = ((n * n' : ℕ) : ℂ) • (Dᴴ * D) := by
        rw [conjTranspose_one_kronecker_fourierMatrix2_mul_one_kronecker_fourierMatrix2,
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = _ := by rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]

/-- **The singular values of the circular convolution** (Sedghi, Gupta and Long, Theorem 6). The
characteristic polynomial of `Mᵀ M`, for the circular convolution matrix `M` of a real kernel `K`,
mapped to `ℂ[X]`, is the product over all `n n'` frequencies `(u, v)` of the characteristic
polynomials of `P(u, v)ᴴ P(u, v)`, where `P(u, v) = convSymbol K u v`. So the eigenvalues of
`Mᵀ M` (the squared singular values of `M`) are, with multiplicity, those of the matrices
`P(u, v)ᴴ P(u, v)` together. -/
theorem charpoly_transpose_mul_circularConvMatrix (K : Fin O → Fin C → ZMod n → ZMod n' → ℝ) :
    ((circularConvMatrix K)ᵀ * circularConvMatrix K).charpoly.map (algebraMap ℝ ℂ) =
      ∏ f : ZMod n × ZMod n', ((convSymbol K f.1 f.2)ᴴ * convSymbol K f.1 f.2).charpoly := by
  set M := (circularConvMatrix K).map (algebraMap ℝ ℂ)
  set A := (1 : Matrix (Fin C) (Fin C) ℂ) ⊗ₖ fourierMatrix2 n n'
  set N : ℂ := ((n * n' : ℕ) : ℂ)
  have hN : N ≠ 0 := NeZero.natCast_ne (n * n') ℂ
  -- `N⁻¹ • Aᴴ` is a right inverse of `A`.
  have hA : A * (N⁻¹ • Aᴴ) = 1 := by
    rw [Matrix.mul_smul,
      one_kronecker_fourierMatrix2_mul_conjTranspose_one_kronecker_fourierMatrix2,
      inv_smul_smul₀ hN]
  -- `M` is real, so `Mᴴ M` is `Mᵀ M` mapped to `ℂ`.
  have hreal : ((circularConvMatrix K)ᵀ * circularConvMatrix K).map (algebraMap ℝ ℂ) = Mᴴ * M := by
    rw [Matrix.map_mul, ← conjTranspose_map _ fun x ↦ by simp,
      conjTranspose_eq_transpose_of_trivial]
  calc ((circularConvMatrix K)ᵀ * circularConvMatrix K).charpoly.map (algebraMap ℝ ℂ)
      = (Mᴴ * M * A * (N⁻¹ • Aᴴ)).charpoly := by
        rw [← charpoly_map, hreal, Matrix.mul_assoc _ A, hA, Matrix.mul_one]
    _ = (N⁻¹ • (Aᴴ * (Mᴴ * M) * A)).charpoly := by
        rw [charpoly_mul_comm, Matrix.smul_mul, ← Matrix.mul_assoc]
    _ = ∏ f : ZMod n × ZMod n', ((convSymbol K f.1 f.2)ᴴ * convSymbol K f.1 f.2).charpoly := by
        rw [conjTranspose_mul_circularConvMatrix_conj_kronecker_fourier, inv_smul_smul₀ hN,
          charpoly_blockDiagonal]

/-- **The operator norm of the circular convolution** (Sedghi, Gupta and Long, §2.1 with
Theorem 6). The `ℓ²` operator norm of the circular convolution matrix `M` of a real kernel `K` is
the largest `ℓ²` operator norm of the complex symbols `P(u, v) = convSymbol K u v` over the `n n'`
frequencies `(u, v)`: the right side is the sup norm of the family of symbols. -/
theorem l2_opNorm_circularConvMatrix (K : Fin O → Fin C → ZMod n → ZMod n' → ℝ) :
    ‖circularConvMatrix K‖ = ‖fun f : ZMod n × ZMod n' ↦ convSymbol K f.1 f.2‖ := by
  rw [← l2_opNorm_map_ofReal, ← Complex.coe_algebraMap, ← l2_opNorm_blockDiagonal]
  exact l2_opNorm_eq_of_mul_eq_mul (NeZero.natCast_ne (n * n') ℂ)
    (one_kronecker_fourierMatrix2_mul_conjTranspose_one_kronecker_fourierMatrix2 _)
    (conjTranspose_one_kronecker_fourierMatrix2_mul_one_kronecker_fourierMatrix2 _)
    (circularConvMatrix_mul_kronecker_fourier K)

end Spectrum

end TauCeti
