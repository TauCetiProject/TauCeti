/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.Analysis.Matrix.Schatten
import TauCeti.Analysis.Fourier.ZMod.CirculantNorm
import TauCeti.Analysis.Matrix.Schatten.Holder
import TauCeti.Analysis.Matrix.Schatten.TriangularTruncation
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Triangular truncation of arrays of matrices by transference

Let `x i j`, for `i, j < k`, be complex `n × n` matrices and let `N = 4 M` with `M ≥ k`. The
rotated sums `S t x = ∑ i j, e(-i t / N) e(j t / N) • x i j`, for `t` in the cyclic group `ℤ/N` and
`e(s) = exp(2πis)`, are the diagonal blocks of a block-circulant matrix in the Fourier basis. For
`1 < p < ∞` with conjugate exponent `q` this file deduces from triangular truncation on the Schatten
`p`-norm of matrices of order `n N` that

  `∑ t, ‖S t (T x)‖_pᵖ ≤ (2 (2 max(p, q) - 1))ᵖ ∑ t, ‖S t x‖_pᵖ`,

where `T x` keeps the matrices `x i j` with `j ≤ i` and replaces the others by zero
(`TauCeti.SchattenMatrix.sum_norm_sum_ite_rpow_le`). The constant does not depend on `n`, `k` or
`M`. Triangular truncation acts here on the array and not on the entries of the single matrices.

## Proof

Let `B x` be the block-circulant matrix with block `∑ {i - j = a - b}, x i j` at the position
`(a, b)` of `ℤ/N × ℤ/N`. The Fourier transform of `ℤ/N` is a unitary matrix that conjugates `B x` to
the block-diagonal matrix with blocks `S t x`, so `‖B x‖_pᵖ = ∑ t, ‖S t x‖_pᵖ`. For
`M ≤ a < 3 M` there is no wrap-around: `i - j = a - b` in `ℤ/N` with `i, j < k ≤ M` gives
`j ≤ i ↔ b ≤ a` for the representatives of `a` and `b` in `[0, N)`. In these `2 M` block rows
`B (T x)` thus agrees with the triangular truncation of `B x`, and by circulance the other `2 M`
block rows of `B (T x)` are a cyclic shift of them.

## References

* R. R. Coifman and G. Weiss, *Transference Methods in Analysis*, CBMS Regional Conference Series
  in Mathematics 31, American Mathematical Society, 1976.
-/

public section

open Matrix
open scoped ENNReal Kronecker

namespace TauCeti.SchattenMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {p q : ℝ≥0∞} [Fact (1 ≤ p)] {N M k : ℕ}

/-- The rotated sum `∑ i j, e(-i t / N) e(j t / N) • x i j` of an array of matrices. -/
private noncomputable def rotatedSum [NeZero N] (x : Fin k × Fin k → Matrix n n ℂ) (t : ZMod N) :
    Matrix n n ℂ :=
  ∑ ij, (ZMod.stdAddChar (-(((ij.1 : ℕ) : ZMod N) * t)) *
    ZMod.stdAddChar (((ij.2 : ℕ) : ZMod N) * t)) • x ij

/-- The block-circulant matrix with block `∑ {i - j = a - b}, x i j` at the position `(a, b)`. -/
private def blockCirculant (N : ℕ) (x : Fin k × Fin k → Matrix n n ℂ) :
    Matrix (n × ZMod N) (n × ZMod N) ℂ :=
  of fun a b ↦ ∑ ij, if a.2 - b.2 = ((ij.1 : ℕ) : ZMod N) - ((ij.2 : ℕ) : ZMod N) then
    x ij a.1 b.1 else 0

/-- The Fourier transform diagonalizes a block-circulant matrix. -/
private theorem blockCirculant_eq [NeZero N] (x : Fin k × Fin k → Matrix n n ℂ) :
    blockCirculant N x =
      ((1 : Matrix n n ℂ) ⊗ₖ (((√N : ℝ) : ℂ)⁻¹ • dftMatrix N))ᴴ * blockDiagonal (rotatedSum x) *
        ((1 : Matrix n n ℂ) ⊗ₖ (((√N : ℝ) : ℂ)⁻¹ • dftMatrix N)) := by
  have h₁ : blockCirculant N x = ∑ ij : Fin k × Fin k,
      x ij ⊗ₖ circulant (Pi.single (((ij.1 : ℕ) : ZMod N) - ((ij.2 : ℕ) : ZMod N)) (1 : ℂ)) := by
    ext a b
    simp [blockCirculant, Matrix.sum_apply, circulant_apply, Pi.single_apply]
  have h₂ : blockDiagonal (rotatedSum (N := N) x) = ∑ ij : Fin k × Fin k, x ij ⊗ₖ diagonal
      (ZMod.dft (Pi.single (((ij.1 : ℕ) : ZMod N) - ((ij.2 : ℕ) : ZMod N)) (1 : ℂ))) := by
    ext a b
    simp only [rotatedSum, Matrix.sum_apply, blockDiagonal_apply, kronecker_diagonal,
      Matrix.smul_apply, smul_eq_mul, op_smul_eq_smul]
    split_ifs with h
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      congr 1
      rw [← AddChar.map_add_eq_mul, ZMod.dft_apply]
      simp only [Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      congr 1
      ring
    · simp
  rw [h₁, h₂, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, ← circulant_eq_conjTranspose_mul_diagonal_mul]

private theorem norm_blockCirculant_rpow [NeZero N] (hp : p ≠ ∞)
    (x : Fin k × Fin k → Matrix n n ℂ) :
    ‖ofMatrix ℂ (n × ZMod N) p (blockCirculant N x)‖ ^ p.toReal =
      ∑ t : ZMod N, ‖ofMatrix ℂ n p (rotatedSum x t)‖ ^ p.toReal := by
  have hU : (1 : Matrix n n ℂ) ⊗ₖ (((√N : ℝ) : ℂ)⁻¹ • dftMatrix N) ∈
      unitaryGroup (n × ZMod N) ℂ :=
    kronecker_mem_unitary (one_mem _) inv_sqrt_smul_dftMatrix_mem_unitaryGroup
  rw [← norm_ofMatrix_blockDiagonal_rpow hp, blockCirculant_eq,
    norm_ofMatrix_mul_unitary _ ⟨_, hU⟩, ← star_eq_conjTranspose,
    norm_ofMatrix_unitary_mul ⟨_, Unitary.star_mem hU⟩]

/-- In the middle half of `ℤ/4M` there is no wrap-around: differences of integers in `[0, M)`
determine the order of the representatives. -/
private theorem val_le_val_iff [NeZero (4 * M)] {a b : ZMod (4 * M)} {i j : ℕ}
    (hi : i < M) (hj : j < M) (ha : M ≤ a.val) (ha' : a.val < 3 * M)
    (h : a - b = i - j) : b.val ≤ a.val ↔ j ≤ i := by
  have hb := b.val_lt
  have h' : ((a.val + j : ℕ) : ZMod (4 * M)) = (i + b.val : ℕ) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination h
  have hdvd : ((4 * M : ℕ) : ℤ) ∣ (i + b.val : ℕ) - (a.val + j : ℕ) :=
    (Nat.modEq_iff_dvd).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h')
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; push_cast; omega)
  push_cast at h0
  omega

/-- The shift by `2M` exchanges the middle half of `ℤ/4M` with its complement. -/
private theorem middle_add_iff [NeZero (4 * M)] (a : ZMod (4 * M)) :
    (M ≤ (a + (2 * M : ℕ)).val ∧ (a + (2 * M : ℕ)).val < 3 * M) ↔
      ¬(M ≤ a.val ∧ a.val < 3 * M) := by
  have ha := a.val_lt
  have hM : 0 < 4 * M := Nat.pos_of_neZero _
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 * M < 4 * M)]
  rcases lt_or_ge a.val (2 * M) with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

omit [Fintype n] [DecidableEq n] in
/-- In the block rows of the middle half, truncating the array truncates the block-circulant
matrix. -/
private theorem blockCirculant_ite_apply [NeZero (4 * M)] (hM : k ≤ M)
    (x : Fin k × Fin k → Matrix n n ℂ) {a b : n × ZMod (4 * M)}
    (ha : M ≤ a.2.val ∧ a.2.val < 3 * M) :
    blockCirculant (4 * M) (fun ij ↦ if ij.2 ≤ ij.1 then x ij else 0) a b =
      if b.2.val ≤ a.2.val then blockCirculant (4 * M) x a b else 0 := by
  have hterm (ij : Fin k × Fin k) :
      (if a.2 - b.2 = ((ij.1 : ℕ) : ZMod (4 * M)) - ((ij.2 : ℕ) : ZMod (4 * M)) then
        (if ij.2 ≤ ij.1 then x ij else 0) a.1 b.1 else 0) =
      if b.2.val ≤ a.2.val then
        (if a.2 - b.2 = ((ij.1 : ℕ) : ZMod (4 * M)) - ((ij.2 : ℕ) : ZMod (4 * M)) then
          x ij a.1 b.1 else 0) else 0 := by
    by_cases hab : a.2 - b.2 = ((ij.1 : ℕ) : ZMod (4 * M)) - ((ij.2 : ℕ) : ZMod (4 * M))
    · have h := val_le_val_iff (ij.1.isLt.trans_le hM) (ij.2.isLt.trans_le hM) ha.1 ha.2 hab
      rw [ite_eq_left hab, ite_eq_left hab]
      by_cases hij : ij.2 ≤ ij.1
      · rw [ite_eq_left hij, ite_eq_left (h.2 hij)]
      · rw [ite_eq_right hij, ite_eq_right (mt h.1 hij), Matrix.zero_apply]
    · simp only [ite_eq_right hab, ite_self]
  simp only [blockCirculant, of_apply, hterm]
  split_ifs <;> simp

private theorem norm_blockCirculant_ite_le [NeZero (4 * M)] (hM : k ≤ M) {C : ℝ}
    (h : ∀ A : Matrix (n × ZMod (4 * M)) (n × ZMod (4 * M)) ℂ,
      ‖ofMatrix ℂ _ p (of fun a b ↦ if b.2.val ≤ a.2.val then A a b else 0)‖ ≤
        C * ‖ofMatrix ℂ _ p A‖) (x : Fin k × Fin k → Matrix n n ℂ) :
    ‖ofMatrix ℂ _ p (blockCirculant (4 * M) fun ij ↦ if ij.2 ≤ ij.1 then x ij else 0)‖ ≤
      2 * C * ‖ofMatrix ℂ _ p (blockCirculant (4 * M) x)‖ := by
  set y : Fin k × Fin k → Matrix n n ℂ := fun ij ↦ if ij.2 ≤ ij.1 then x ij else 0 with hy
  -- `R` keeps the block rows in the middle half.
  let R : Matrix (n × ZMod (4 * M)) (n × ZMod (4 * M)) ℂ :=
    diagonal fun a ↦ if M ≤ a.2.val ∧ a.2.val < 3 * M then 1 else 0
  have hR : ‖ofMatrix ℂ _ ∞ R‖ ≤ 1 := by
    rw [norm_ofMatrix_diagonal, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    split_ifs <;> simp
  have h₁ : R * blockCirculant (4 * M) y = R * of fun a b ↦
      if b.2.val ≤ a.2.val then blockCirculant (4 * M) x a b else 0 := by
    ext a b
    simp only [R, diagonal_mul]
    split_ifs with ha
    · rw [hy, blockCirculant_ite_apply hM x ha, of_apply]
    · simp
  -- By circulance, the other block rows are a cyclic shift of those in the middle half.
  let e : n × ZMod (4 * M) ≃ n × ZMod (4 * M) :=
    (Equiv.refl n).prodCongr (Equiv.addRight ((2 * M : ℕ) : ZMod (4 * M)))
  have h₂ : (1 - R) * blockCirculant (4 * M) y =
      (R * blockCirculant (4 * M) y).submatrix e e := by
    ext a b
    rw [sub_mul, one_mul, Matrix.sub_apply, submatrix_apply]
    simp only [R, e, diagonal_mul, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight,
      middle_add_iff, blockCirculant, of_apply, add_sub_add_right_eq_sub, Equiv.refl_apply]
    split_ifs <;> simp_all
  have h₃ : ‖ofMatrix ℂ _ p (R * blockCirculant (4 * M) y)‖ ≤
      C * ‖ofMatrix ℂ _ p (blockCirculant (4 * M) x)‖ := by
    rw [h₁]
    exact (norm_ofMatrix_mul_le ∞ p p _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hR).trans (h _))
  calc _ = ‖ofMatrix ℂ _ p (R * blockCirculant (4 * M) y) +
        ofMatrix ℂ _ p ((1 - R) * blockCirculant (4 * M) y)‖ := by
        rw [← map_add, ← add_mul, add_sub_cancel, one_mul]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [h₂, norm_ofMatrix_submatrix_equiv]
      linarith

/-- **Triangular truncation of arrays of matrices by transference.** Let `1 < p < ∞` with conjugate
exponent `q`, and let `x i j`, for `i, j < k`, be complex matrices. Consider the rotated sums
`∑ i j, e(-i t / N) e(j t / N) • x i j`, for `t` in the cyclic group of order `N = 4 M` with
`M ≥ k`. Replacing the matrices `x i j` with `i < j` by zero increases the `ℓᵖ` sum over `t` of
their Schatten `p`-norms by at most the factor `2 (2 max(p, q) - 1)`. -/
theorem sum_norm_sum_ite_rpow_le [p.HolderConjugate q] (hp : 1 < p) (hp' : p ≠ ∞)
    [NeZero (4 * M)] (hM : k ≤ M) (x : Fin k × Fin k → Matrix n n ℂ) :
    ∑ t : ZMod (4 * M), ‖ofMatrix ℂ n p (∑ ij : Fin k × Fin k,
        (ZMod.stdAddChar (-(((ij.1 : ℕ) : ZMod (4 * M)) * t)) *
          ZMod.stdAddChar (((ij.2 : ℕ) : ZMod (4 * M)) * t)) •
            if ij.2 ≤ ij.1 then x ij else 0)‖ ^ p.toReal ≤
      (2 * (2 * max p.toReal q.toReal - 1)) ^ p.toReal *
        ∑ t : ZMod (4 * M), ‖ofMatrix ℂ n p (∑ ij : Fin k × Fin k,
          (ZMod.stdAddChar (-(((ij.1 : ℕ) : ZMod (4 * M)) * t)) *
            ZMod.stdAddChar (((ij.2 : ℕ) : ZMod (4 * M)) * t)) • x ij)‖ ^ p.toReal := by
  have hC : 0 ≤ 2 * (2 * max p.toReal q.toReal - 1) := by
    have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp.le
    linarith [le_max_left p.toReal q.toReal]
  have htrunc (A : Matrix (n × ZMod (4 * M)) (n × ZMod (4 * M)) ℂ) :
      ‖ofMatrix ℂ _ p (of fun a b ↦ if b.2.val ≤ a.2.val then A a b else 0)‖ ≤
        (2 * max p.toReal q.toReal - 1) * ‖ofMatrix ℂ _ p A‖ :=
    norm_ofMatrix_ite_le hp hp' (fun a : n × ZMod (4 * M) ↦ a.2.val)
      (fun b : n × ZMod (4 * M) ↦ b.2.val) A
  have h := Real.rpow_le_rpow (norm_nonneg _) (norm_blockCirculant_ite_le hM htrunc x)
    p.toReal_nonneg
  rw [Real.mul_rpow hC (norm_nonneg _), norm_blockCirculant_rpow hp',
    norm_blockCirculant_rpow hp'] at h
  exact h

end TauCeti.SchattenMatrix
