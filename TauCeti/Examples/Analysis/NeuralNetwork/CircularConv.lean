/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Conv2d.Circular
public import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.Two

/-!
# Worked examples: circular convolution layers and their spectrum

Small circular convolution layers on `ZMod n × ZMod 1` test `TauCeti.circularConvMatrix`,
`TauCeti.convSymbol`, `TauCeti.circularConvMatrix_mul_kronecker_fourier`,
`TauCeti.charpoly_transpose_mul_circularConvMatrix` and `TauCeti.l2_opNorm_circularConvMatrix`.

* One channel on a cycle `ZMod n`: the matrix is the circulant matrix of the reversed kernel
  `r ↦ K(-r)`, the symbol at `u` is the `1 × 1` matrix of the Fourier coefficient
  `P(u) = ∑_p K(p) e(u p / n)`, and the `ℓ²` operator norm of the layer is `max_u |P(u)|`.
* The one-channel kernel `δ₁` on `ZMod 3`: the layer is the cyclic shift `x ↦ (r ↦ x (r + 1))`,
  the character `r ↦ e(u r / 3)` is an eigenvector with eigenvalue `e(u / 3)`, and the symbol at
  `u` is `e(u / 3)`. The sign of the exponent matters: with the conjugate symbols `e(-u / 3)` the
  block diagonalization fails, since `e(1 / 3) ≠ e(2 / 3)`.
* The one-channel kernel `(a₀, a₁)` on `ZMod 2`: the matrix is symmetric, with rows `(a₀, a₁)` and
  `(a₁, a₀)`, the symbols are `a₀ + a₁` and `a₀ - a₁`, and the `ℓ²` operator norm is
  `max (|a₀ + a₁|, |a₀ - a₁|)`.
* The kernel from two input channels to one output channel on `ZMod 2` whose first channel is `δ₀`
  and whose second is `δ₁`: the layer is `x ↦ (r ↦ x₀ r + x₁ (r + 1))`, a `2 × 4` matrix. Its
  symbols are the rows `(1, 1)` and `(1, -1)`, each `PᴴP` has characteristic polynomial
  `X (X - 2)`, and the characteristic polynomial of `MᵀM` is `X² (X - 2)²`: the squared singular
  values of `M` are `2, 2, 0, 0`. Both symbols have `ℓ²` operator norm `√2`, and so does `M`.

Here `e(t) = exp(2πi t)`.

## References

* H. Sedghi, V. Gupta and P. M. Long, *The singular values of convolutional layers*, ICLR 2019,
  arXiv:1805.10408v2: Theorems 5 and 6 (pp. 4–5) for the symbols and the singular values, and
  §2.1 (p. 5) for the operator norm as the largest singular value.
-/

public section

open Finset Matrix Polynomial
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace TauCeti.CircularConvExamples

/-! ### One channel on a cycle -/

section OneChannel

variable {n : ℕ}

/-- With one input and one output channel on `ZMod n × ZMod 1`, the circular convolution matrix
is the circulant matrix of the reversed kernel `r ↦ K(-r)`. -/
theorem circularConvMatrix_single_channel_apply {R : Type*}
    (K : Fin 1 → Fin 1 → ZMod n → ZMod 1 → R)
    (o c : Fin 1) (r r' : ZMod n) (t t' : ZMod 1) :
    circularConvMatrix K (o, (r, t)) (c, (r', t')) = circulant (fun p ↦ K 0 0 (-p) 0) r r' := by
  rw [circularConvMatrix_apply, circulant_apply, neg_sub, Fin.fin_one_eq_zero o,
    Fin.fin_one_eq_zero c, Subsingleton.elim (t' - t) 0]

/-- With one input and one output channel on `ZMod n × ZMod 1`, the symbol at `(u, v)` is the
`1 × 1` matrix of the Fourier coefficient `∑_p K(p) e(u p / n)` of the kernel. -/
theorem convSymbol_single_channel [NeZero n] (K : Fin 1 → Fin 1 → ZMod n → ZMod 1 → ℝ) (u : ZMod n)
    (v : ZMod 1) :
    convSymbol K u v = of fun _ _ ↦ ∑ p, (K 0 0 p 0 : ℂ) * ZMod.stdAddChar (u * p) := by
  ext o c
  simp only [convSymbol_apply, of_apply, Fin.fin_one_eq_zero o, Fin.fin_one_eq_zero c,
    Fintype.sum_subsingleton _ (0 : ZMod 1), mul_zero, AddChar.map_zero_eq_one, mul_one]

/-- With one input and one output channel on `ZMod n × ZMod 1`, the `ℓ²` operator norm of the
circular convolution is the largest modulus of the Fourier coefficients
`P(u) = ∑_p K(p) e(u p / n)` of the kernel. -/
theorem l2_opNorm_circularConvMatrix_single_channel [NeZero n]
    (K : Fin 1 → Fin 1 → ZMod n → ZMod 1 → ℝ) :
    ‖circularConvMatrix K‖ =
      ‖fun u : ZMod n ↦ ∑ p, (K 0 0 p 0 : ℂ) * ZMod.stdAddChar (u * p)‖ := by
  set P := fun u : ZMod n ↦ ∑ p, (K 0 0 p 0 : ℂ) * ZMod.stdAddChar (u * p)
  have h (f : ZMod n × ZMod 1) : ‖convSymbol K f.1 f.2‖ = ‖P f.1‖ := by
    have hs : convSymbol K f.1 f.2 = single 0 0 (P f.1) := by
      rw [convSymbol_single_channel]
      ext o c
      simp [P, Fin.fin_one_eq_zero]
    rw [hs, l2_opNorm_single]
  rw [l2_opNorm_circularConvMatrix]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun f ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u ↦ ?_)
  · exact (h f).trans_le (norm_le_pi_norm P f.1)
  · exact (h (u, 0)).symm.trans_le
      (norm_le_pi_norm (fun f : ZMod n × ZMod 1 ↦ convSymbol K f.1 f.2) (u, 0))

end OneChannel

/-! ### The shift on `ZMod 3` and the sign of the exponent -/

section Shift

/-- The one-channel kernel `δ₁` on `ZMod 3 × ZMod 1`: `1` at the offset `(1, 0)`, `0` elsewhere. -/
def shiftKernel : Fin 1 → Fin 1 → ZMod 3 → ZMod 1 → ℝ :=
  fun _ _ p _ => if p = 1 then 1 else 0

/-- The entries of `δ₁`: `1` at the spatial offset `1`, `0` elsewhere. -/
@[simp]
theorem shiftKernel_apply (o c : Fin 1) (p : ZMod 3) (t : ZMod 1) :
    shiftKernel o c p t = if p = 1 then 1 else 0 :=
  (rfl)

/-- The circular convolution with `δ₁` is the cyclic shift `x ↦ (r ↦ x (r + 1))`. -/
theorem circularConvMatrix_shiftKernel_mulVec (x : Fin 1 × (ZMod 3 × ZMod 1) → ℝ) (o : Fin 1)
    (r : ZMod 3) (t : ZMod 1) :
    (circularConvMatrix shiftKernel *ᵥ x) (o, (r, t)) = x (0, (r + 1, t)) := by
  simp only [circularConvMatrix_mulVec, Fintype.sum_subsingleton _ (0 : ZMod 1),
    Subsingleton.elim t 0]
  simp

/-- The character `r ↦ e(u r / 3)` is an eigenvector of the shift, with eigenvalue `e(u / 3)`. -/
theorem circularConvMatrix_shiftKernel_mulVec_stdAddChar (u : ZMod 3) :
    (circularConvMatrix shiftKernel).map (algebraMap ℝ ℂ) *ᵥ
        (fun z => ZMod.stdAddChar (u * z.2.1)) =
      ZMod.stdAddChar u • fun z => ZMod.stdAddChar (u * z.2.1) := by
  ext ⟨o, r, t⟩
  simp only [map_circularConvMatrix, circularConvMatrix_mulVec,
    Fintype.sum_subsingleton _ (0 : ZMod 1)]
  simp [mul_add, AddChar.map_add_eq_mul, apply_ite, ite_mul, mul_comm]

/-- The symbol of `δ₁` at the frequency `(u, v)` is `e(u / 3)`. -/
theorem convSymbol_shiftKernel (u : ZMod 3) (v : ZMod 1) (o c : Fin 1) :
    convSymbol shiftKernel u v o c = ZMod.stdAddChar u := by
  simp only [convSymbol_apply, Fintype.sum_subsingleton _ (0 : ZMod 1)]
  simp [apply_ite, ite_mul]

/-- **The sign of the exponent in the symbol matters.** With the conjugate symbols
`conj P(u, v) = e(-u / 3)` in place of `P(u, v) = e(u / 3)`, the block diagonalization of
`TauCeti.circularConvMatrix_mul_kronecker_fourier` fails for the shift on `ZMod 3`. -/
theorem circularConvMatrix_shiftKernel_mul_kronecker_fourier_ne :
    (circularConvMatrix shiftKernel).map (algebraMap ℝ ℂ) *
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ fourierMatrix2 3 1) ≠
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ fourierMatrix2 3 1) *
        blockDiagonal fun f : ZMod 3 × ZMod 1 ↦ (convSymbol shiftKernel f.1 f.2).map star := by
  intro h
  rw [circularConvMatrix_mul_kronecker_fourier] at h
  -- Cancel the Fourier factor, using `(1 ⊗ F)ᴴ (1 ⊗ F) = 3 • 1`.
  have h' := congrArg (((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ fourierMatrix2 3 1)ᴴ * ·) h
  simp only [← Matrix.mul_assoc,
    conjTranspose_one_kronecker_fourierMatrix2_mul_one_kronecker_fourierMatrix2,
    Matrix.smul_mul, Matrix.one_mul] at h'
  -- Compare the diagonal entries at the frequency `(1, 0)`: `e(1 / 3) = conj e(1 / 3)`.
  have h₁ := congrFun (congrFun (smul_right_injective _ (NeZero.natCast_ne (3 * 1) ℂ) h')
    (0, (1, 0))) (0, (1, 0))
  simp only [blockDiagonal_apply_eq, map_apply, convSymbol_shiftKernel, RCLike.star_def,
    ← AddChar.map_neg_eq_conj, ZMod.injective_stdAddChar.eq_iff] at h₁
  exact absurd h₁ (by decide)

end Shift

/-! ### A two-tap kernel on `ZMod 2` -/

section TwoTap

/-- The one-channel kernel `(a 0, a 1)` on `ZMod 2 × ZMod 1`. -/
def twoTapKernel (a : ZMod 2 → ℝ) : Fin 1 → Fin 1 → ZMod 2 → ZMod 1 → ℝ :=
  fun _ _ p _ => a p

/-- The entry of `(a 0, a 1)` at the spatial offset `p` is `a p`. -/
@[simp]
theorem twoTapKernel_apply (a : ZMod 2 → ℝ) (o c : Fin 1) (p : ZMod 2) (t : ZMod 1) :
    twoTapKernel a o c p t = a p :=
  (rfl)

/-- On `ZMod 2` the circular convolution matrix of `(a 0, a 1)` is symmetric, since `-1 = 1`
there: its rows are `(a 0, a 1)` and `(a 1, a 0)`. -/
theorem transpose_circularConvMatrix_twoTapKernel (a : ZMod 2 → ℝ) :
    (circularConvMatrix (twoTapKernel a))ᵀ = circularConvMatrix (twoTapKernel a) := by
  ext ⟨o, r, t⟩ ⟨c, r', t'⟩
  simp only [transpose_apply, circularConvMatrix_apply, twoTapKernel_apply]
  congr 1
  rw [← neg_sub, ZMod.neg_eq_self_mod_two]

/-- The symbol of `(a 0, a 1)` at the frequency `0` is `a 0 + a 1`. -/
theorem convSymbol_twoTapKernel_zero (a : ZMod 2 → ℝ) (v : ZMod 1) (o c : Fin 1) :
    convSymbol (twoTapKernel a) 0 v o c = a 0 + a 1 := by
  rw [convSymbol_apply, ZMod.sum_univ_two]
  simp [Subsingleton.elim v 0]

/-- The symbol of `(a 0, a 1)` at the frequency `1` is `a 0 - a 1`. -/
theorem convSymbol_twoTapKernel_one (a : ZMod 2 → ℝ) (v : ZMod 1) (o c : Fin 1) :
    convSymbol (twoTapKernel a) 1 v o c = a 0 - a 1 := by
  rw [convSymbol_apply, ZMod.sum_univ_two]
  simp [Subsingleton.elim v 0, sub_eq_add_neg]

/-- The `ℓ²` operator norm of the circular convolution with `(a 0, a 1)` is
`max (|a 0 + a 1|, |a 0 - a 1|)`. -/
theorem l2_opNorm_circularConvMatrix_twoTapKernel (a : ZMod 2 → ℝ) :
    ‖circularConvMatrix (twoTapKernel a)‖ = max |a 0 + a 1| |a 0 - a 1| := by
  rw [l2_opNorm_circularConvMatrix_single_channel]
  set P := fun u : ZMod 2 ↦ ∑ p, (twoTapKernel a 0 0 p 0 : ℂ) * ZMod.stdAddChar (u * p)
  have h₀ : ‖P 0‖ = |a 0 + a 1| := by
    simp [P, ZMod.sum_univ_two, ← Complex.ofReal_add, Complex.norm_real]
  have h₁ : ‖P 1‖ = |a 0 - a 1| := by
    simp [P, ZMod.sum_univ_two, ← sub_eq_add_neg, ← Complex.ofReal_sub, Complex.norm_real]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun u ↦ ?_)
    (max_le (h₀ ▸ norm_le_pi_norm P 0) (h₁ ▸ norm_le_pi_norm P 1))
  fin_cases u
  · exact h₀.trans_le (le_max_left _ _)
  · exact h₁.trans_le (le_max_right _ _)

end TwoTap

/-! ### Two input channels on `ZMod 2`: singular values and norm -/

section Pair

/-- The kernel from two input channels to one output channel on `ZMod 2 × ZMod 1` whose first
channel is `δ₀` and whose second is `δ₁`. -/
def pairKernel : Fin 1 → Fin 2 → ZMod 2 → ZMod 1 → ℝ :=
  fun _ c p _ => if p = c.val then 1 else 0

/-- The entries of `pairKernel`: on the input channel `c` it is `1` at the spatial offset `c`
and `0` elsewhere. -/
@[simp]
theorem pairKernel_apply (o : Fin 1) (c : Fin 2) (p : ZMod 2) (t : ZMod 1) :
    pairKernel o c p t = if p = c.val then 1 else 0 :=
  (rfl)

/-- The circular convolution with `pairKernel` is `x ↦ (r ↦ x₀ r + x₁ (r + 1))`. -/
theorem circularConvMatrix_pairKernel_mulVec (x : Fin 2 × (ZMod 2 × ZMod 1) → ℝ) (o : Fin 1)
    (r : ZMod 2) (t : ZMod 1) :
    (circularConvMatrix pairKernel *ᵥ x) (o, (r, t)) = x (0, (r, t)) + x (1, (r + 1, t)) := by
  simp only [circularConvMatrix_mulVec, Fintype.sum_subsingleton _ (0 : ZMod 1),
    Subsingleton.elim t 0]
  simp [Fin.sum_univ_two]

/-- The symbol of `pairKernel` at the frequency `(u, v)` is the row `(1, e(u / 2))`. -/
theorem convSymbol_pairKernel (u : ZMod 2) (v : ZMod 1) :
    convSymbol pairKernel u v = replicateRow (Fin 1) ![1, ZMod.stdAddChar u] := by
  ext o c
  fin_cases c <;>
    simp [Subsingleton.elim v 0, apply_ite, ite_mul]

/-- Each `PᴴP` for a symbol `P` of `pairKernel` has characteristic polynomial `X (X - 2)`. -/
theorem charpoly_conjTranspose_mul_convSymbol_pairKernel (u : ZMod 2) (v : ZMod 1) :
    ((convSymbol pairKernel u v)ᴴ * convSymbol pairKernel u v).charpoly = X * (X - 2) := by
  have he : C (conj (ZMod.stdAddChar u)) * C (ZMod.stdAddChar u) = 1 := by
    rw [← C_mul, RCLike.conj_mul, AddChar.norm_apply]
    simp
  rw [charpoly_fin_two]
  simp only [convSymbol_pairKernel, conjTranspose_replicateRow]
  simp [Matrix.mul_apply, trace_fin_two, det_fin_two]
  linear_combination (-X) * he

/-- **The squared singular values of `pairKernel`.** The characteristic polynomial of `MᵀM` for
the `2 × 4` matrix `M` of `pairKernel` is `X² (X - 2)²`: the eigenvalues of `MᵀM` are
`2, 2, 0, 0`. -/
theorem charpoly_transpose_mul_circularConvMatrix_pairKernel :
    ((circularConvMatrix pairKernel)ᵀ * circularConvMatrix pairKernel).charpoly =
      X ^ 2 * (X - 2) ^ 2 := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [charpoly_transpose_mul_circularConvMatrix]
  simp only [charpoly_conjTranspose_mul_convSymbol_pairKernel, prod_const, card_univ,
    Fintype.card_prod, ZMod.card]
  simp
  ring

/-- Each symbol of `pairKernel` has `ℓ²` operator norm `√2`. -/
theorem l2_opNorm_convSymbol_pairKernel (u : ZMod 2) (v : ZMod 1) :
    ‖convSymbol pairKernel u v‖ = √2 := by
  rw [convSymbol_pairKernel, l2_opNorm_replicateRow, EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_two, AddChar.norm_apply]

/-- **The operator norm of `pairKernel`.** The `ℓ²` operator norm of the matrix of `pairKernel` is
`√2`, the square root of the largest eigenvalue `2` of `MᵀM`. -/
theorem l2_opNorm_circularConvMatrix_pairKernel : ‖circularConvMatrix pairKernel‖ = √2 := by
  rw [l2_opNorm_circularConvMatrix]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg 2)).2 fun f ↦ ?_) ?_
  · exact (l2_opNorm_convSymbol_pairKernel f.1 f.2).le
  · rw [← l2_opNorm_convSymbol_pairKernel 0 0]
    exact norm_le_pi_norm (fun f : ZMod 2 × ZMod 1 ↦ convSymbol pairKernel f.1 f.2) (0, 0)

end Pair

end TauCeti.CircularConvExamples
