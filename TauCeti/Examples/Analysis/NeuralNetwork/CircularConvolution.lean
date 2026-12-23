/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Conv2d.SupNorm
public import TauCeti.Analysis.NeuralNetwork.Conv2d.Torus
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Worked examples: the spectrum of circular convolution layers

Small circular convolution layers test `TauCeti.circularConvMatrix`, `TauCeti.convSymbol`,
`TauCeti.circularConvMatrix_mul_kronecker_fourier`,
`TauCeti.charpoly_transpose_mul_circularConvMatrix` and `TauCeti.l2_opNorm_circularConvMatrix`,
and the bound `TauCeti.sum_sq_conv2d_le` of a zero-padded layer by the symbols of its kernel.

* One channel on a cycle `ZMod n` (with `n' = 1`): the matrix is the circulant matrix of the
  reversed kernel `r ↦ K(-r)`, every symbol is a `1 × 1` matrix, the Fourier coefficient
  `P(u) = ∑_p K(p) e(u p / n)`, and the operator norm of the layer is `max_u |P(u)|`.
* The kernel `δ₁` on `ZMod 3`: the layer is the shift `x(r) ↦ x(r + 1)`, the character
  `r ↦ e(u r / 3)` is an eigenvector with eigenvalue `e(u / 3)`, which is the symbol `P(u)`. With
  the conjugate symbols `e(-u / 3)` the block diagonalization fails, since `e(1/3) ≠ e(2/3)`.
* A kernel `(K₀, K₁)` on `ZMod 2`: the matrix has rows `(K₀, K₁)` and `(K₁, K₀)`, the symbols are
  `K₀ + K₁` and `K₀ - K₁`, and the operator norm is `max (|K₀ + K₁|, |K₀ - K₁|)`.
* Two input channels on `ZMod 2`, with kernels `δ₀` and `δ₁`: the layer is
  `x ↦ x₀(r) + x₁(r + 1)`, the symbol at `u` is the row `(1, e(u / 2))`, the characteristic
  polynomial of `Mᵀ M` is `X² (X - 2)²` and the operator norm of `M` is `√2`.
* For a kernel on a `kh × kw` window wrapped onto a torus, the symbol is the two-dimensional
  Fourier transform of the window (`TauCeti.convSymbol_embedKernel`). For the identity kernel
  `W o c = [o = c]` with `1 × 1` taps every symbol is the identity matrix, so `σ = 1` in
  `TauCeti.sum_sq_conv2d_le`, and the largest absolute row sum of
  `TauCeti.norm_conv2d_le_and_attained` is `1` as well.
* With same padding `⌊(k - 1)/2⌋` for a `k × k` kernel, the bound `TauCeti.sum_sq_conv2d_le`
  applies on the `(h + k - 1) × (w + k - 1)` torus, with the same bound for strides `1` and `2`.

## References

* H. Sedghi, V. Gupta and P. M. Long, *The singular values of convolutional layers*, ICLR 2019,
  arXiv:1805.10408v2: Theorems 5 and 6 (pp. 4–5) for the symbols and the singular values, and
  §2.1 (p. 5) for the operator norm as the largest singular value.
-/

public section

open Finset Matrix Polynomial
open scoped Kronecker Matrix.Norms.L2Operator

namespace TauCeti.CircularConvolutionExamples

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

/-! ### The shift on `ZMod 3` -/

section Shift

/-- The kernel `δ₁` on `ZMod 3 × ZMod 1`, with one input and one output channel. -/
def shiftKernel : Fin 1 → Fin 1 → ZMod 3 → ZMod 1 → ℝ :=
  fun _ _ p _ ↦ if p = 1 then 1 else 0

/-- The circular convolution with `δ₁` is the shift `x(r) ↦ x(r + 1)`. -/
theorem circularConvMatrix_shiftKernel_mulVec (x : Fin 1 × (ZMod 3 × ZMod 1) → ℝ) (o : Fin 1)
    (r : ZMod 3) (t : ZMod 1) :
    (circularConvMatrix shiftKernel *ᵥ x) (o, (r, t)) = x (0, (r + 1, t)) := by
  simp [circularConvMatrix_mulVec, shiftKernel, Subsingleton.elim (t + _) t]

/-- The symbol of `δ₁` at `u` is `e(u / 3)`. -/
theorem convSymbol_shiftKernel (u : ZMod 3) (v : ZMod 1) :
    convSymbol shiftKernel u v = of fun _ _ ↦ ZMod.stdAddChar u := by
  rw [convSymbol_single_channel]
  ext o c
  simp [shiftKernel, apply_ite ((↑) : ℝ → ℂ), ite_mul]

/-- The character `r ↦ e(u r / 3)` is an eigenvector of the shift, with eigenvalue `e(u / 3)`, the
symbol of `δ₁` at `u`. -/
theorem circularConvMatrix_shiftKernel_mulVec_stdAddChar (u : ZMod 3) :
    (circularConvMatrix shiftKernel).map (algebraMap ℝ ℂ) *ᵥ
        (fun x ↦ ZMod.stdAddChar (u * x.2.1)) =
      ZMod.stdAddChar u • fun x ↦ ZMod.stdAddChar (u * x.2.1) := by
  ext ⟨o, r, t⟩
  simp [map_circularConvMatrix, circularConvMatrix_mulVec, shiftKernel, apply_ite,
    mul_add, AddChar.map_add_eq_mul, mul_comm]

/-- The block diagonalization fails with the conjugate convention for the symbol: the symbols
`e(-u / 3)` of `δ₁` do not block-diagonalize its circular convolution, since `e(1/3) ≠ e(2/3)`. -/
example : (circularConvMatrix shiftKernel).map (algebraMap ℝ ℂ) *
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ fourierMatrix2 3 1) ≠
    ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ fourierMatrix2 3 1) *
      blockDiagonal fun f : ZMod 3 × ZMod 1 ↦ (convSymbol shiftKernel f.1 f.2).map star := by
  intro h
  rw [circularConvMatrix_mul_kronecker_fourier] at h
  have h' := congrArg (((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ fourierMatrix2 3 1)ᴴ * ·) h
  simp only [← Matrix.mul_assoc,
    conjTranspose_one_kronecker_fourierMatrix2_mul_one_kronecker_fourierMatrix2,
    Matrix.smul_mul, Matrix.one_mul] at h'
  have h₁ := congrFun (congrFun (smul_right_injective _ (NeZero.natCast_ne (3 * 1) ℂ) h')
    (0, (1, 0))) (0, (1, 0))
  simp only [blockDiagonal_apply_eq, map_apply, convSymbol_shiftKernel, of_apply] at h₁
  rw [Complex.star_def, ← AddChar.map_neg_eq_conj] at h₁
  exact absurd (ZMod.injective_stdAddChar h₁) (by decide)

end Shift

/-! ### Two taps on `ZMod 2` -/

section TwoTaps

/-- A sum over `ZMod 2` has two terms. -/
private theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The character `e(r / 2)` of `ZMod 2` takes the value `-1` at `1`. -/
private theorem stdAddChar_one_zmod_two : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  simpa using ZMod.stdAddChar_natCast_self 1

variable (K : Fin 1 → Fin 1 → ZMod 2 → ZMod 1 → ℝ)

/-- On `ZMod 2`, the circular convolution with the kernel `(K₀, K₁)` has rows `(K₀, K₁)` and
`(K₁, K₀)`. -/
theorem circularConvMatrix_zmod_two_apply (o c : Fin 1) (r r' : ZMod 2) (t t' : ZMod 1) :
    circularConvMatrix K (o, (r, t)) (c, (r', t')) =
      if r = r' then K 0 0 0 0 else K 0 0 1 0 := by
  rw [circularConvMatrix_apply, Fin.fin_one_eq_zero o, Fin.fin_one_eq_zero c,
    Subsingleton.elim (t' - t) 0]
  fin_cases r <;> fin_cases r' <;> rfl

/-- On `ZMod 2`, the symbols of the kernel `(K₀, K₁)` are `K₀ + K₁` at `0` and `K₀ - K₁` at
`1`. -/
theorem convSymbol_zmod_two (v : ZMod 1) :
    convSymbol K 0 v = of (fun _ _ ↦ ((K 0 0 0 0 + K 0 0 1 0 : ℝ) : ℂ)) ∧
      convSymbol K 1 v = of (fun _ _ ↦ ((K 0 0 0 0 - K 0 0 1 0 : ℝ) : ℂ)) := by
  rw [convSymbol_single_channel, convSymbol_single_channel]
  constructor <;> ext o c <;>
    simp [sum_zmod_two, stdAddChar_one_zmod_two, sub_eq_add_neg]

/-- On `ZMod 2`, the `ℓ²` operator norm of the circular convolution with the kernel `(K₀, K₁)` is
`max (|K₀ + K₁|, |K₀ - K₁|)`. -/
theorem l2_opNorm_circularConvMatrix_zmod_two :
    ‖circularConvMatrix K‖ = max |K 0 0 0 0 + K 0 0 1 0| |K 0 0 0 0 - K 0 0 1 0| := by
  rw [l2_opNorm_circularConvMatrix_single_channel]
  set P := fun u : ZMod 2 ↦ ∑ p, (K 0 0 p 0 : ℂ) * ZMod.stdAddChar (u * p)
  have h₀ : ‖P 0‖ = |K 0 0 0 0 + K 0 0 1 0| := by
    simp [P, sum_zmod_two, ← Complex.ofReal_add, Complex.norm_real]
  have h₁ : ‖P 1‖ = |K 0 0 0 0 - K 0 0 1 0| := by
    simp [P, sum_zmod_two, stdAddChar_one_zmod_two, ← sub_eq_add_neg, ← Complex.ofReal_sub,
      Complex.norm_real]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun u ↦ ?_)
    (max_le (h₀ ▸ norm_le_pi_norm P 0) (h₁ ▸ norm_le_pi_norm P 1))
  fin_cases u
  · exact h₀.trans_le (le_max_left _ _)
  · exact h₁.trans_le (le_max_right _ _)

end TwoTaps

/-! ### Two input channels on `ZMod 2` -/

section TwoChannels

/-- The kernel from two input channels to one output channel on `ZMod 2 × ZMod 1` that is `δ₀` on
channel `0` and `δ₁` on channel `1`. -/
def twoChannelKernel : Fin 1 → Fin 2 → ZMod 2 → ZMod 1 → ℝ :=
  fun _ c p _ ↦ if p = (c : ℕ) then 1 else 0

/-- The circular convolution with `twoChannelKernel` is `x ↦ x₀(r) + x₁(r + 1)`. -/
theorem circularConvMatrix_twoChannelKernel_mulVec (x : Fin 2 × (ZMod 2 × ZMod 1) → ℝ)
    (o : Fin 1) (r : ZMod 2) (t : ZMod 1) :
    (circularConvMatrix twoChannelKernel *ᵥ x) (o, (r, t)) = x (0, (r, t)) + x (1, (r + 1, t)) := by
  simp [circularConvMatrix_mulVec, twoChannelKernel, Fin.sum_univ_two,
    Subsingleton.elim (t + _) t]

/-- The symbol of `twoChannelKernel` at `u` is the row `(1, e(u / 2))`. -/
theorem convSymbol_twoChannelKernel (u : ZMod 2) (v : ZMod 1) :
    convSymbol twoChannelKernel u v = replicateRow (Fin 1) ![1, ZMod.stdAddChar u] := by
  ext o c
  fin_cases c <;> simp [twoChannelKernel, Unique.default_eq (0 : ZMod 1), sum_zmod_two]

/-- The Gram matrix `Pᴴ P` of each symbol of `twoChannelKernel` has characteristic polynomial
`X² - 2X`: its eigenvalues are `2` and `0`. -/
theorem charpoly_conjTranspose_mul_convSymbol_twoChannelKernel (u : ZMod 2) (v : ZMod 1) :
    ((convSymbol twoChannelKernel u v)ᴴ * convSymbol twoChannelKernel u v).charpoly =
      X ^ 2 - 2 * X := by
  have he : C (starRingEnd ℂ (ZMod.stdAddChar u)) * C (ZMod.stdAddChar u) = 1 := by
    rw [← C_mul, Complex.conj_mul', AddChar.norm_apply, Complex.ofReal_one, one_pow, C_1]
  rw [charpoly_fin_two, convSymbol_twoChannelKernel, trace_fin_two, det_fin_two]
  simp [Matrix.mul_apply, mul_comm (ZMod.stdAddChar u), he, one_add_one_eq_two]

/-- **The singular values of the two-channel layer.** The characteristic polynomial of `Mᵀ M`,
for the circular convolution `M` with `twoChannelKernel`, is `X² (X - 2)²`: the eigenvalues of
`Mᵀ M` are `2, 2, 0, 0`, those of the two `Pᴴ P` together. -/
theorem charpoly_transpose_mul_circularConvMatrix_twoChannelKernel :
    ((circularConvMatrix twoChannelKernel)ᵀ * circularConvMatrix twoChannelKernel).charpoly =
      X ^ 2 * (X - 2) ^ 2 := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [charpoly_transpose_mul_circularConvMatrix]
  simp only [charpoly_conjTranspose_mul_convSymbol_twoChannelKernel, prod_const, card_univ,
    Fintype.card_prod, ZMod.card]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_ofNat]
  ring

/-- **The operator norm of the two-channel layer.** The circular convolution with
`twoChannelKernel` has `ℓ²` operator norm `√2`, the norm of each of its symbols. -/
theorem l2_opNorm_circularConvMatrix_twoChannelKernel :
    ‖circularConvMatrix twoChannelKernel‖ = √2 := by
  have h (f : ZMod 2 × ZMod 1) : ‖convSymbol twoChannelKernel f.1 f.2‖ = √2 := by
    rw [convSymbol_twoChannelKernel, l2_opNorm_replicateRow, EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_two, AddChar.norm_apply]
  rw [l2_opNorm_circularConvMatrix]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun f ↦ (h f).le) ?_
  exact (h (0, 0)).symm.trans_le
    (norm_le_pi_norm (fun f : ZMod 2 × ZMod 1 ↦ convSymbol twoChannelKernel f.1 f.2) (0, 0))

end TwoChannels

/-! ### Kernels on a window and the identity kernel -/

section Window

variable {n n' : ℕ} [NeZero n] [NeZero n'] {C : ℕ}

/-- The identity kernel from `C` channels to `C` channels with `1 × 1` taps,
`W o c = [o = c]`. -/
def idKernel (C : ℕ) : Fin C → Fin C → Fin 1 → Fin 1 → ℝ :=
  fun o c _ _ ↦ if o = c then 1 else 0

/-- Every symbol of the identity kernel, wrapped onto any torus, is the identity matrix. -/
theorem convSymbol_embedKernel_idKernel (u : ZMod n) (v : ZMod n') :
    convSymbol (embedKernel n n' (idKernel C)) u v = 1 := by
  ext o c
  rw [convSymbol_embedKernel]
  simp [idKernel, Matrix.one_apply, apply_ite]

/-- With at least one channel, the largest operator norm `σ` of the symbols of the identity kernel
is `1`. -/
theorem norm_convSymbol_embedKernel_idKernel [NeZero C] :
    ‖fun f : ZMod n × ZMod n' ↦ convSymbol (embedKernel n n' (idKernel C)) f.1 f.2‖ = 1 := by
  simp only [convSymbol_embedKernel_idKernel]
  rw [pi_norm_const, norm_one]

/-- For the identity kernel, the bound `TauCeti.sum_sq_conv2d_le` reads `∑ conv² ≤ ∑ x²`. -/
example [NeZero C] {h w oh ow s : ℕ} (hs : s ≠ 0) (hn : h ≤ n) (hn' : w ≤ n') (p : ℕ)
    (x : Fin C → Fin h → Fin w → ℝ) :
    ∑ o, ∑ i : Fin oh, ∑ j : Fin ow, conv2d s p (idKernel C) x o i j ^ 2 ≤
      ∑ c, ∑ u, ∑ v, x c u v ^ 2 := by
  simpa [norm_convSymbol_embedKernel_idKernel] using
    sum_sq_conv2d_le (n := n) (n' := n') (oh := oh) (ow := ow) hs (by omega) (by omega) p
      (idKernel C) x

/-- With at least one channel, the largest absolute row sum of the identity kernel is `1`. -/
theorem iSup_sum_abs_idKernel [NeZero C] :
    ⨆ o, ∑ c, ∑ a, ∑ b, |idKernel C o c a b| = 1 := by
  simp [idKernel, apply_ite]

/-- For the identity kernel, the sup-norm bound of `TauCeti.norm_conv2d_le_and_attained` reads
`‖conv2d s p W x‖ ≤ ‖x‖`. -/
example [NeZero C] {h w oh ow : ℕ} (s p : ℕ) (x : Fin C → Fin h → Fin w → ℝ) :
    ‖(conv2d s p (idKernel C) x : Fin C → Fin oh → Fin ow → ℝ)‖ ≤ ‖x‖ := by
  have h := (norm_conv2d_le_and_attained (oh := oh) (ow := ow) s p (idKernel C)).1 x
  rwa [iSup_sum_abs_idKernel, one_mul] at h

end Window

/-! ### Same padding -/

/-- With same padding `⌊(k - 1)/2⌋` and a `k × k` kernel, the bound `TauCeti.sum_sq_conv2d_le`
applies on the `(h + k - 1) × (w + k - 1)` torus for every positive stride, with a right side that
does not depend on the stride: strides `1` and `2` get the same bound. -/
example {O C h w oh ow k s : ℕ} (hk : 0 < k) [NeZero (h + k - 1)] [NeZero (w + k - 1)]
    (hs : s ≠ 0) (W : Fin O → Fin C → Fin k → Fin k → ℝ)
    (x : Fin C → Fin h → Fin w → ℝ) :
    ∑ o, ∑ i : Fin oh, ∑ j : Fin ow, conv2d s ((k - 1) / 2) W x o i j ^ 2 ≤
      ‖fun f : ZMod (h + k - 1) × ZMod (w + k - 1) ↦
          convSymbol (embedKernel (h + k - 1) (w + k - 1) W) f.1 f.2‖ ^ 2 *
        ∑ c, ∑ u, ∑ v, x c u v ^ 2 :=
  sum_sq_conv2d_le (by omega) (by omega) (by omega) _ W x

end TauCeti.CircularConvolutionExamples
