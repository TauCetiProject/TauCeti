/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Determinants of block matrices

Mathlib computes the determinant of a block triangular matrix `[[A, B], [0, D]]` or
`[[A, 0], [C, D]]` (`Matrix.det_fromBlocks_zero₂₁`, `Matrix.det_fromBlocks_zero₁₂`). This file adds
the antidiagonal case: with square blocks of size `n`, `det [[0, B], [C, 0]] = (-1)ⁿ det B det C`.
It follows by factoring `[[0, B], [C, 0]] = [[B, 0], [0, C]] * J * [[1, 0], [0, -1]]`, where the
standard symplectic matrix `J` has determinant `1`. A block matrix `[[A, B], [B, A]]` is conjugate
by the unipotent `[[1, 0], [1, 1]]` to `[[A + B, B], [0, A - B]]`, so its determinant is
`det (A + B) * det (A - B)`; this computes the spectra of 2-lifts of graphs.

Schur's formula for commuting blocks: if `A * C = C * A`, then
`det [[A, B], [C, D]] = det (A * D - C * B)`, with no invertible block. Block multiplication gives
`[[1, 0], [-C, A]] * [[A, B], [C, D]] = [[A, B], [0, A * D - C * B]]`, so
`det A * det [[A, B], [C, D]] = det A * det (A * D - C * B)`. To cancel `det A`, replace `A` by
`X • 1 + A` over `R[X]`: it still commutes with `C`, and its determinant is monic, so it is not a
zero divisor. The evaluation at `X = 0` then gives the formula for `A`. With `A = 0` it gives
`det [[0, B], [C, D]] = (-1)ⁿ det B det C` for any `D`; for a Gram matrix of two lists of vectors
`F`, `G` whose first diagonal block `Fᴴ J F` is removed, this is `(-1)ⁿ det C star (det C)` for the
block `C = Fᴴ J G` of cross products.

It also computes two block determinants in which one pair of opposite blocks has a single nonzero
entry. If the off-diagonal blocks of `[[Z, C], [C', W]]` have the single entries `c` and `c'` at
the same diagonal position `(i, i)`, splitting the two rows through these entries gives
`det Z det W - c c' adj(Z)ᵢᵢ adj(W)ᵢᵢ`. Exchanging the two block columns turns
`[[S_a, Z], [W, S_b]]`, whose diagonal blocks have single entries `a` and `b` at the last corner of
`Fin (n + 1)`, into a matrix of that shape, and the corner entries of the adjugates are the leading
principal minors of order `n`.

## Main results

* `Matrix.det_fromBlocks_zero₁₁_zero₂₂`: the determinant of an antidiagonal block matrix
  `[[0, B], [C, 0]]` with square blocks of size `n` is `(-1)ⁿ det B det C`.
* `Matrix.det_fromBlocks_eq_det_add_mul_det_sub`: `det [[A, B], [B, A]] = det (A + B) det (A - B)`.
* `Matrix.det_mul_det_fromBlocks_of_commute`: `det A * det [[A, B], [C, D]]` equals
  `det A * det (A * D - C * B)` if `A` and `C` commute.
* `Matrix.det_fromBlocks_of_commute`: `det [[A, B], [C, D]] = det (A * D - C * B)` if `A` and `C`
  commute.
* `Matrix.det_fromBlocks_zero₁₁`: `det [[0, B], [C, D]] = (-1)ⁿ det B det C` for any `D`.
* `Matrix.det_conjTranspose_fromCols_mul_mul_fromCols_sub_fromBlocks`: for `Jᴴ = J`, the Gram
  matrix of two lists `F`, `G` with `Fᴴ J F` subtracted on the first diagonal block has
  determinant `(-1)ⁿ det C star (det C)`, `C = Fᴴ J G`.
* `Matrix.det_fromBlocks_one_one_one_neg_one`: `det [[1, 1], [1, -1]] = (-2)ⁿ` with square blocks
  of size `n`.
* `Matrix.det_fromBlocks_single₁₂_single₂₁`: the determinant of a block matrix whose off-diagonal
  blocks each have a single entry on the diagonal.
* `Matrix.det_fromBlocks_single₁₁_single₂₂`: the determinant of a block matrix whose diagonal blocks
  each have a single entry at the last corner, in terms of the determinants and the leading
  principal minors of the off-diagonal blocks.
* `Matrix.det_comp_map_of_eq_reindex_fromBlocks_diagonal`: if every `χ c` is, up to reindexing,
  the block sum of `ψ c` and the diagonal matrix of the `η t c`, then the determinant of the block
  matrix `(χ (M i j))_{i,j}` is that of `(ψ (M i j))_{i,j}` times the determinants of the
  `(η t (M i j))_{i,j}`.
* `Matrix.det_eq_prod_mul_det_submatrix_inr_inr`: a matrix on `l ⊕ m ⊕ n` whose rows on `l` are
  multiples `d i • eᵢ` of unit rows, whose `m × m` block is the identity and whose `n × m` block
  vanishes has determinant `∏ i, d i` times the determinant of its `n × n` block.
* `Matrix.det_fromRows_triangular`: the determinant of a matrix on `b ⊕ (k ⊕ (m ⊕ l))`, with
  `k` and `l` single lines, that is block upper triangular in the order `k, (b, m), l` is the
  product of the two line entries and the determinant of the `(b, m)` block.

## References

* G. P. H. Styan, *Schur complements and linear statistical models*, in Proceedings of the
  First International Tampere Seminar on Linear Statistical Models and their Applications
  (1983), Department of Mathematical Sciences, University of Tampere (1985), 37-75, (1.6),
  pp. 39-40.

## Provenance

`Matrix.det_fromBlocks_single₁₂_single₂₁` is adapted from the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/New/Spanning/Bessel/Basic.lean`, declaration `New.det_fromBlocks_single`.
`Matrix.det_comp_map_of_eq_reindex_fromBlocks_diagonal` follows
`New.Selmer.det_comp_map_eq_mul_prod` in grh-lean, file
`src/New/Congruences/FirstOrder/RibetMethod.lean`.
`Matrix.det_eq_prod_mul_det_submatrix_inr_inr` follows `New.Selmer.exists_rows_det_eq_pow_mul_det`
in grh-lean (at commit `72fead102f663d5c7a407964a13dc0cf9d977207`), file
`src/New/Congruences/FirstOrder/FittingBlock.lean`.
`Matrix.det_fromRows_triangular` is the determinant step of
`New.Exchange.mul_stdColDatum_triangularForm` in `src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean), stated there for square matrices with a different order of the blocks.
`Matrix.det_conjTranspose_fromCols_mul_mul_fromCols_sub_fromBlocks` generalizes the determinant
step of `New.Filling.abs_norm_det_gram_eq_abs_norm_subframeMinor_sq` in
`src/New/Spanning/RemainingTerms/OrthogonalLifts.lean` of the same repository and commit
(Copyright 2026 Anthropic, PBC).
-/

public section

namespace Matrix

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

/-- **The determinant of an antidiagonal block matrix.** With square blocks of size `n`,
`det [[0, B], [C, 0]] = (-1)ⁿ det B det C`. -/
@[simp]
theorem det_fromBlocks_zero₁₁_zero₂₂ (B C : Matrix l l R) :
    (fromBlocks 0 B C 0).det = (-1) ^ Fintype.card l * B.det * C.det := by
  -- `[[0, B], [C, 0]] = [[B, 0], [0, C]] * J * [[1, 0], [0, -1]]`, and `det J = 1`.
  have h : fromBlocks 0 B C 0 = fromBlocks B 0 0 C * (J l R * fromBlocks 1 0 0 (-1)) := by
    simp [J, fromBlocks_multiply]
  rw [h]
  simp [det_J, det_fromBlocks_zero₂₁, det_neg]
  ring

/-- The determinant of a block matrix `[[A, B], [B, A]]` with square blocks is
`det (A + B) * det (A - B)`. -/
theorem det_fromBlocks_eq_det_add_mul_det_sub (A B : Matrix l l R) :
    (fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  -- `[[A, B], [B, A]] = [[1, 0], [1, 1]] * [[A + B, B], [0, A - B]] * [[1, 0], [-1, 1]]`.
  have h : fromBlocks A B B A =
      fromBlocks 1 0 1 1 * fromBlocks (A + B) B 0 (A - B) * fromBlocks 1 0 (-1) 1 := by
    simp only [fromBlocks_multiply, fromBlocks_inj, one_mul, zero_mul, add_zero, mul_one,
      mul_zero, mul_neg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
  rw [h, det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp

/-- If the square blocks `A` and `C` commute, then
`det A * det [[A, B], [C, D]] = det A * det (A * D - C * B)`. This gives Schur's formula directly
when `det A` is regular. -/
theorem det_mul_det_fromBlocks_of_commute {A B C D : Matrix l l R} (hAC : Commute A C) :
    A.det * (fromBlocks A B C D).det = A.det * (A * D - C * B).det := by
  -- `[[1, 0], [-C, A]] * [[A, B], [C, D]] = [[A, B], [0, A * D - C * B]]`.
  have hM : fromBlocks 1 0 (-C) A * fromBlocks A B C D = fromBlocks A B 0 (A * D - C * B) := by
    rw [fromBlocks_multiply]
    congr 1 <;> simp [hAC.eq, neg_add_eq_sub]
  have hdet := congrArg det hM
  rwa [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul] at hdet

/-- **Schur's determinant formula for commuting blocks.** Over a commutative ring, if the square
blocks `A` and `C` commute, then `det [[A, B], [C, D]] = det (A * D - C * B)`. No block needs to
be invertible. -/
theorem det_fromBlocks_of_commute {A B C D : Matrix l l R} (hAC : Commute A C) :
    (fromBlocks A B C D).det = (A * D - C * B).det := by
  -- Over `R[X]`, `X • 1 + A` commutes with `C` and has a monic determinant, so it cancels.
  have hcomm : Commute
      ((Polynomial.X : Polynomial R) • (1 : Matrix l l (Polynomial R)) + A.map Polynomial.C)
      (C.map Polynomial.C) :=
    ((Commute.one_left _).smul_left _).add_left (hAC.map Polynomial.C.mapMatrix)
  have hreg := (Polynomial.Monic.def.2 (Polynomial.leadingCoeff_det_X_one_add_C A)).isRegular
  have hpoly := hreg.left
    (det_mul_det_fromBlocks_of_commute (B := B.map Polynomial.C) (D := D.map Polynomial.C) hcomm)
  -- Evaluate at `X = 0`.
  have hA :
      ((Polynomial.X : Polynomial R) • (1 : Matrix l l (Polynomial R)) + A.map Polynomial.C).map
        (Polynomial.evalRingHom 0) = A := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hmap (M : Matrix l l R) : (M.map Polynomial.C).map (Polynomial.evalRingHom 0) = M := by
    ext i j
    simp
  have heval := congrArg (Polynomial.evalRingHom 0) hpoly
  rw [RingHom.map_det, RingHom.map_det, map_sub, map_mul, map_mul] at heval
  simpa only [RingHom.mapMatrix_apply, fromBlocks_map, hA, hmap] using heval

/-- **The determinant of a block matrix with a zero corner.** With square blocks of size `n`,
`det [[0, B], [C, D]] = (-1)ⁿ det B det C`, whatever `D`. -/
theorem det_fromBlocks_zero₁₁ (B C D : Matrix l l R) :
    (fromBlocks 0 B C D).det = (-1) ^ Fintype.card l * B.det * C.det := by
  rw [det_fromBlocks_of_commute (Commute.zero_left C), Matrix.zero_mul, zero_sub, det_neg,
    det_mul]
  ring

/-- **The Gram determinant of two lists, corrected on the diagonal blocks.** Let `Jᴴ = J`, and let
`F` and `G` have `n` columns. The Gram matrix `(F | G)ᴴ J (F | G)` of the columns of `F` followed
by those of `G`, minus `Fᴴ J F` on the first diagonal block and any `W` on the second, has
determinant `(-1)ⁿ det C star (det C)`, where `C = Fᴴ J G`. -/
theorem det_conjTranspose_fromCols_mul_mul_fromCols_sub_fromBlocks [StarRing R] {m : Type*}
    [Fintype m] {J : Matrix m m R} (hJ : Jᴴ = J) (F G : Matrix m l R) (W : Matrix l l R) :
    ((fromCols F G)ᴴ * J * fromCols F G - fromBlocks (Fᴴ * J * F) 0 0 W).det =
      (-1) ^ Fintype.card l * (Fᴴ * J * G).det * star (Fᴴ * J * G).det := by
  have h_lower : Gᴴ * J * F = (Fᴴ * J * G)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hJ, Matrix.mul_assoc]
  have h_sub (A B C X : Matrix l l R) :
      fromBlocks A B C X - fromBlocks A 0 0 W = fromBlocks 0 B C (X - W) := by
    ext (i | i) (j | j) <;> simp
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
    h_lower, h_sub, det_fromBlocks_zero₁₁, det_conjTranspose]

/-- The determinant of the block matrix `[[1, 1], [1, -1]]` with square blocks of size `n` is
`(-2)ⁿ`. -/
theorem det_fromBlocks_one_one_one_neg_one :
    (fromBlocks 1 1 1 (-1) : Matrix (l ⊕ l) (l ⊕ l) R).det = (-2 : R) ^ Fintype.card l := by
  have hblock : (1 : Matrix l l R) * (-1) - 1 * 1 = (-2 : R) • 1 := by
    rw [Matrix.one_mul, Matrix.one_mul, neg_smul, two_smul, neg_add_rev, sub_eq_add_neg]
  rw [det_fromBlocks_of_commute (Commute.refl _), hblock, det_smul, det_one, mul_one]

/-! ### Block matrices with single-entry blocks -/

section Block

open _root_.Fin

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Determinant of a block matrix with single off-diagonal entries.** For square matrices `Z`,
`W` and scalars `c`, `c'`, the block matrix whose off-diagonal blocks have the single entries `c`
and `c'` at `(i, i)` has determinant `det Z * det W - c * c' * adj(Z)ᵢᵢ * adj(W)ᵢᵢ`. -/
theorem det_fromBlocks_single₁₂_single₂₁ (Z W : Matrix m m R) (i : m) (c c' : R) :
    (fromBlocks Z (single i i c) (single i i c') W).det =
      Z.det * W.det - c * c' * (Z.adjugate i i * W.adjugate i i) := by
  set C : Matrix m m R := single i i c
  set C' : Matrix m m R := single i i c'
  have h_zero (X : Matrix m m R) : (X.updateRow i 0).det = 0 :=
    det_eq_zero_of_row_eq_zero i (by simp)
  have h_minor (X : Matrix m m R) (d : R) :
      (X.updateRow i (Pi.single i d)).det = d * X.adjugate i i := by
    simp [adjugate_apply, ← det_updateRow_smul, ← Pi.single_smul']
  -- Split the row `inl i` and then the row `inr i` into its two blocks.
  have h_split_inl : (fromBlocks Z C C' W).det =
      (fromBlocks Z 0 C' W).det + (fromBlocks (Z.updateRow i 0) C C' W).det := by
    refine det_eq_add_of_row_eq_add (.inl i) (by ext (b | b) <;> simp [C, updateRow_apply]) ?_ ?_
    all_goals rintro (a | a) ha <;> ext (b | b) <;>
      simp_all [C, updateRow_apply, eq_comm]
  have h_split_inr : (fromBlocks (Z.updateRow i 0) C C' W).det =
      (fromBlocks (Z.updateRow i 0) C 0 W).det +
        (fromBlocks (Z.updateRow i 0) C C' (W.updateRow i 0)).det := by
    refine det_eq_add_of_row_eq_add (.inr i) (by ext (b | b) <;> simp [C', updateRow_apply]) ?_ ?_
    all_goals rintro (a | a) ha <;> ext (b | b) <;>
      simp_all [C', updateRow_apply, eq_comm]
  -- In the last term, exchange the two rows.
  have h_swap : fromBlocks (Z.updateRow i 0) C C' (W.updateRow i 0) =
      (fromBlocks (Z.updateRow i (Pi.single i c')) 0 0
        (W.updateRow i (Pi.single i c))).submatrix (Equiv.swap (.inl i) (.inr i)) id := by
    ext (a | a) (b | b) <;> by_cases ha : a = i <;>
      simp [C, C', updateRow_apply, single_apply, Pi.single_apply, ha, eq_comm (a := i),
        Equiv.swap_apply_of_ne_of_ne]
  rw [h_split_inl, h_split_inr, h_swap, det_permute, Equiv.Perm.sign_swap Sum.inl_ne_inr,
    det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, h_zero, h_minor, h_minor]
  push_cast
  ring

variable {n : ℕ}

/-- **Determinant of a block matrix with single diagonal entries.** For matrices `Z`, `W` indexed
by `Fin (n + 1)` and scalars `a`, `b`, the block matrix `[[S_a, Z], [W, S_b]]`, whose diagonal
blocks have the single entries `a` and `b` at the last corner, has determinant
`(-1) ^ (n + 1) * (det Z * det W - a * b * D(Z) * D(W))`, where `D` is the leading principal
minor of order `n`. -/
theorem det_fromBlocks_single₁₁_single₂₂ (Z W : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (a b : R) :
    (fromBlocks (single (last n) (last n) a) Z W (single (last n) (last n) b)).det =
      (-1) ^ (n + 1) * (Z.det * W.det - a * b *
        ((Z.submatrix castSucc castSucc).det * (W.submatrix castSucc castSucc).det)) := by
  -- Exchanging the two block columns gives a matrix of the shape of
  -- `det_fromBlocks_single₁₂_single₂₁`.
  have h : fromBlocks (single (last n) (last n) a) Z W (single (last n) (last n) b) =
      fromBlocks Z (single (last n) (last n) a) (single (last n) (last n) b) W *
        fromBlocks 0 1 1 0 := by
    simp [fromBlocks_multiply]
  rw [h, det_mul, det_fromBlocks_zero₁₁_zero₂₂, det_fromBlocks_single₁₂_single₂₁,
    adjugate_last_last_eq_det_submatrix_castSucc, adjugate_last_last_eq_det_submatrix_castSucc]
  simp only [Fintype.card_fin, det_one, mul_one]
  ring

end Block

/-- Suppose that every matrix `χ c` is, after reindexing along `e : r ⊕ T ≃ σ`, the block sum of
`ψ c` and of the diagonal matrix of the scalars `η t c`. Then for a square matrix `M` over `A`, the
determinant of the block matrix `(χ (M i j))_{i,j}` is the determinant of `(ψ (M i j))_{i,j}` times
the product over `t` of the determinants of `(η t (M i j))_{i,j}`. -/
theorem det_comp_map_of_eq_reindex_fromBlocks_diagonal {ι r T σ A : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype r] [DecidableEq r] [Fintype T] [DecidableEq T] [Fintype σ]
    [DecidableEq σ] {e : r ⊕ T ≃ σ} {χ : A → Matrix σ σ R} {ψ : A → Matrix r r R}
    {η : T → A → R} (M : Matrix ι ι A)
    (hχ : ∀ c, χ c = reindex e e (fromBlocks (ψ c) 0 0 (diagonal fun t ↦ η t c))) :
    (comp ι ι σ σ R (M.map χ)).det =
      (comp ι ι r r R (M.map ψ)).det * ∏ t, (M.map (η t)).det := by
  let e' : ι × r ⊕ ι × T ≃ ι × σ :=
    (Equiv.prodSumDistrib ι r T).symm.trans (.prodCongr (.refl ι) e)
  have h : (comp ι ι σ σ R (M.map χ)).submatrix e' e' =
      fromBlocks (comp ι ι r r R (M.map ψ)) 0 0 (blockDiagonal fun t ↦ M.map (η t)) := by
    ext1 (a | a) (b | b) <;> simp [e', hχ, blockDiagonal, diagonal]
  rw [← det_submatrix_equiv_self e', h, det_fromBlocks_zero₂₁, det_blockDiagonal]

/-- **A block triangular determinant.** Let `P` be a square matrix on `l ⊕ m ⊕ n` whose rows on
`l` are the multiples `d i • eᵢ` of the unit rows, whose `m × m` block is the identity and whose
`n × m` block is zero. Then `det P` is `∏ i, d i` times the determinant of the `n × n` block. -/
theorem det_eq_prod_mul_det_submatrix_inr_inr {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (P : Matrix (l ⊕ m ⊕ n) (l ⊕ m ⊕ n) R) (d : l → R)
    (hl : ∀ i, P (.inl i) = Pi.single (.inl i) (d i))
    (hm : ∀ i j, P (.inr (.inl i)) (.inr (.inl j)) = (1 : Matrix m m R) i j)
    (hnm : ∀ k j, P (.inr (.inr k)) (.inr (.inl j)) = 0) :
    P.det = (∏ i, d i) * (P.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)).det := by
  have h : P = fromBlocks (diagonal d) 0 P.toBlocks₂₁ (fromBlocks 1 P.toBlocks₂₂.toBlocks₁₂ 0
      (P.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr))) := by
    ext (v | i | k) (v' | j | k')
    · simp [hl, diagonal_apply, Pi.single_apply, eq_comm]
    · simp [hl]
    · simp [hl]
    · simp [toBlocks₂₁]
    · simp [hm]
    · simp [toBlocks₁₂, toBlocks₂₂]
    · simp [toBlocks₂₁]
    · simp [hnm]
    · simp
  rw [congrArg det h, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_diagonal, det_one, one_mul]

/-- **A determinant with two pivot lines.** The determinant of `(s; x)` for
`s = (y_b, 0, y_m, 0)` and `x` with rows `(r_b, c₁, r_m, c₂)`, `(Y_b, 0, Y_m, v)` and
`(0, 0, 0, c₃)` is `c₁ c₃ det (y; Y)`: in the order `k, (b, m), l` of rows and columns the matrix
is block upper triangular. -/
theorem det_fromRows_triangular {b m : Type*} [Fintype b] [DecidableEq b] [Fintype m]
    [DecidableEq m] (y_b : Matrix b b R) (y_m : Matrix b m R) (c₁ c₂ c₃ : R) (r_b : b → R)
    (r_m : m → R) (Y_b : Matrix m b R) (Y_m : Matrix m m R) (v : m → R) :
    (fromRows (fromCols y_b (fromCols 0 (fromCols y_m 0)))
        (fromRows (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
          (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
            (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃)))))).det =
      c₁ * c₃ * (fromRows (fromCols y_b y_m) (fromCols Y_b Y_m)).det := by
  -- Reorder the rows and the columns as `k, (b, m), l`.
  let e : Unit ⊕ ((b ⊕ m) ⊕ Unit) ≃ b ⊕ (Unit ⊕ (m ⊕ Unit)) :=
    { toFun := Sum.elim (fun _ ↦ .inr (.inl ()))
        (Sum.elim (Sum.elim .inl fun j ↦ .inr (.inr (.inl j))) fun _ ↦ .inr (.inr (.inr ())))
      invFun := Sum.elim (fun i ↦ .inr (.inl (.inl i)))
        (Sum.elim (fun _ ↦ .inl ())
          (Sum.elim (fun j ↦ .inr (.inl (.inr j))) fun _ ↦ .inr (.inr ())))
      -- Both composites are the identity on each of the four summands.
      left_inv := by rintro (_ | (_ | _) | _) <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }
  rw [← det_submatrix_equiv_self e]
  have h_blocks : (fromRows (fromCols y_b (fromCols 0 (fromCols y_m 0)))
        (fromRows (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
          (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
            (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃)))))).submatrix e e =
      fromBlocks (of fun _ _ ↦ c₁) (of fun _ ↦ Sum.elim (Sum.elim r_b r_m) fun _ ↦ c₂) 0
        (fromBlocks (fromRows (fromCols y_b y_m) (fromCols Y_b Y_m))
          (fromRows 0 (of fun i _ ↦ v i)) 0 (of fun _ _ ↦ c₃)) := by
    ext (_ | (i | i) | _) (_ | (j | j) | _) <;> simp [e]
  rw [h_blocks, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_unique (of fun _ _ ↦ c₁ : Matrix Unit Unit R),
    det_unique (of fun _ _ ↦ c₃ : Matrix Unit Unit R),
    of_apply, of_apply]
  ring

end Matrix
