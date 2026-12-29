/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Int
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.AbsoluteValue.LogTwo
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import TauCeti.Analysis.AbsoluteValue.LinearForms

/-!
# Entrywise absolute-value bounds for matrices

This file bounds the determinant, the entries of a product and the entries of the adjugate of a
matrix through entrywise bounds, starting with the `ℓ¹` and ultrametric forms of Hadamard's
determinant bound.

For a square matrix `A` and an absolute value `abv`, the absolute value of the determinant is at
most the product over the rows of the `ℓ¹` norms of the rows:
`abv A.det ≤ ∏ i, ∑ j, abv (A i j)`, and the same holds with columns in place of rows. When `abv`
is nonarchimedean (`IsNonarchimedean abv`), the ultrametric inequality on the Leibniz sum replaces
the `ℓ¹` sum by an entrywise row or column bound: if `abv (A i j) ≤ b i` (or `b j`), then
`abv A.det ≤ ∏ i, b i` (or `∏ j, b j`). For an arbitrary absolute value, the same entrywise row
or column bounds give `abv A.det ≤ n! · ∏ i, b i`, one factor for each of the `n!` permutations.

The proof is the Leibniz expansion. Each permutation contributes one product
`∏ i, abv (A i (σ i))`, and expanding the product of the row sums gives the sum of
`∏ i, abv (A i (f i))` over *all* maps `f`, of which the permutations are a part. In the
nonarchimedean case, `IsNonarchimedean.finset_image_add_of_nonempty` bounds `abv A.det` by a single
permutation term instead of the sum. These bounds complement Mathlib's `Matrix.det_le`, which
bounds the determinant by `n! · x ^ n` from a uniform entrywise bound `x`; the factorial row form
keeps a separate bound for each row, and the `ℓ¹` form is sharper when the rows have very different
sizes, as for the logarithmic embeddings of a family of units in
the bound on the regulator.

Over a linearly ordered commutative ring, the same entrywise reasoning bounds `|·|` of the entries
of a matrix product by the inner dimension times the product of the entrywise bounds, and of the
entries of an adjugate, which are determinants, through the factorial bound. Every finite matrix
is bounded entrywise, so multiplying a family of matrices by fixed factors on both sides keeps it
bounded entrywise. For a nonarchimedean absolute value the inner dimension does not enter, and
factors with entries in the unit ball preserve the entrywise bound itself.

## Main results

* `Matrix.abv_det_le_prod_sum_abv`: `abv A.det ≤ ∏ i, ∑ j, abv (A i j)`, the row form.
* `Matrix.abv_det_le_prod_sum_abv'`: `abv A.det ≤ ∏ j, ∑ i, abv (A i j)`, the column form.
* `Matrix.abs_det_le_prod_sum_abs` and `Matrix.abs_det_le_prod_sum_abs'`: the same bounds for
  `|·|` over a linearly ordered commutative ring.
* `Matrix.abv_det_one_add_le_prod_one_add_sum_abv` and
  `Matrix.abv_det_one_add_le_prod_one_add_sum_abv'`: for a perturbation of the identity,
  `abv (1 + E).det ≤ ∏ i, (1 + ∑ j, abv (E i j))`, and the column form.
* `Matrix.abs_det_one_add_le_prod_one_add_sum_abs` and
  `Matrix.abs_det_one_add_le_prod_one_add_sum_abs'`: the same bounds for `|·|`.
* `Matrix.abv_det_le_prod_of_le` and `Matrix.abv_det_le_prod_of_le'`: for nonarchimedean `abv`,
  entrywise row bounds `b i` or column bounds `b j` give `abv A.det ≤ ∏ i, b i` and
  `abv A.det ≤ ∏ j, b j`.
* `Matrix.abv_det_le_one_of_isNonarchimedean`, `Matrix.abv_det_eq_one_of_mul_eq_one`: unit-ball
  determinant specializations for a nonarchimedean absolute value.
* `Matrix.abv_det_le_factorial_mul_of_forall_perm`: a bound on each permutation product gives
  the same bound on the determinant, multiplied by the factorial of the matrix size.
* `Matrix.abv_det_le_factorial_prod` and `Matrix.abv_det_le_factorial_prod'`: for any absolute
  value, entrywise row bounds `b i` or column bounds `b j` give
  `abv A.det ≤ n! · ∏ i, b i` and `abv A.det ≤ n! · ∏ j, b j`.
* `Matrix.abv_cramer_apply_le`: entrywise bounds `M` on `A` and `M'` on `b` give
  `abv (cramer A b i) ≤ n! · M ^ (n - 1) · M'`.
* `Matrix.abs_mul_apply_le` and `Matrix.abs_adjugate_apply_le`: entrywise bounds on `|·|` for a
  product of two matrices and for the adjugate of a square matrix.
* `Matrix.abv_mul_mul_apply_le_of_isNonarchimedean`: for nonarchimedean `abv`, multiplying on both
  sides by matrices with entries in the unit ball preserves an entrywise bound.
  Multiplying by such matrices also preserves an entrywise bound on the difference of two matrices
  (`Matrix.abv_mul_mul_apply_sub_mul_mul_apply_le_of_isNonarchimedean`).
* `Matrix.sup_logTwo_mul_mul_le_of_isNonarchimedean`: for nonarchimedean `abv`, such
  multiplications do not increase the largest `log₂ (abv x)` over the entries `x`.
* `Matrix.abv_one_apply_le_one`: the entries of the identity matrix are in the unit ball.
* `Matrix.abv_kronecker_apply_le`: entrywise bounds for two matrices multiply to one for their
  Kronecker product.
* `Matrix.abv_blockDiagonal'_apply_le`: a common entrywise bound for a family of matrices bounds the
  entries of their block diagonal matrix.
* `Matrix.abs_mulVec_le`: the entrywise triangle inequality `|A *ᵥ v| ≤ |A| *ᵥ |v|`.
* `Matrix.abs_mul_apply_le_mul_apply`: entrywise bounds `|A| ≤ P` and `|B| ≤ Q` along a row and
  a column give `|(A * B) i j| ≤ (P * Q) i j`.
* `Matrix.one_add_map_abs_nonneg` and `Matrix.abs_one_add_mulVec_le`: `1 + |F|` is entrywise
  nonnegative, and `|(1 + F) *ᵥ v| ≤ (1 + |F|) *ᵥ |v|`.
* `Matrix.map_abs_pow_mulVec_one_apply_le`: absolute row sums at most `α` bound the row sums of
  `|A| ^ k` by `α ^ k`.
* `Matrix.exists_abs_apply_le` and `Matrix.exists_abs_mul_mul_apply_le`: a finite matrix is
  bounded entrywise, and fixed factors on both sides preserve the entrywise boundedness of a
  family of matrices.
-/

public section

open Equiv Finset

namespace Matrix

variable {R S : Type*} [CommRing R]
  [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Hadamard's bound, `ℓ¹` column form.** The absolute value of a determinant is at most the
product of the `ℓ¹` norms of the columns. -/
theorem abv_det_le_prod_sum_abv' (A : Matrix n n R) (abv : AbsoluteValue R S) :
    abv A.det ≤ ∏ j, ∑ i, abv (A i j) := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim A.det 0, map_zero]
    exact prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abv.nonneg _
  calc
    abv A.det ≤ ∑ σ : Perm n, abv (Perm.sign σ • ∏ i, A (σ i) i) := by
      rw [det_apply]
      exact abv.sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, abv (A (σ i) i) :=
      sum_congr rfl fun σ _ => by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ f : n → n, ∏ i, abv (A (f i) i) :=
      sum_le_sum_of_injOn (⇑) (DFunLike.coe_injective.injOn) (subset_univ _)
        (fun _ _ => le_rfl) fun _ _ _ => prod_nonneg fun _ _ => abv.nonneg _
    _ = ∏ j, ∑ i, abv (A i j) := (Fintype.prod_sum fun j i => abv (A i j)).symm

/-- **Hadamard's bound, `ℓ¹` row form.** The absolute value of a determinant is at most the
product of the `ℓ¹` norms of the rows. -/
theorem abv_det_le_prod_sum_abv (A : Matrix n n R) (abv : AbsoluteValue R S) :
    abv A.det ≤ ∏ i, ∑ j, abv (A i j) := by
  simpa only [det_transpose, transpose_apply] using abv_det_le_prod_sum_abv' Aᵀ abv

/-- **Hadamard's bound, `ℓ¹` column form, for `|·|`.** Over a linearly ordered commutative ring,
`|det A|` is at most the product of the `ℓ¹` norms of the columns of `A`. -/
theorem abs_det_le_prod_sum_abs' (A : Matrix n n S) : |A.det| ≤ ∏ j, ∑ i, |A i j| :=
  abv_det_le_prod_sum_abv' A AbsoluteValue.abs

/-- **Hadamard's bound, `ℓ¹` row form, for `|·|`.** Over a linearly ordered commutative ring,
`|det A|` is at most the product of the `ℓ¹` norms of the rows of `A`. -/
theorem abs_det_le_prod_sum_abs (A : Matrix n n S) : |A.det| ≤ ∏ i, ∑ j, |A i j| :=
  abv_det_le_prod_sum_abv A AbsoluteValue.abs

/-- **Hadamard's bound for a perturbation of the identity, row form.** For an absolute value `abv`,
`abv (1 + E).det ≤ ∏ i, (1 + ∑ j, abv (E i j))`. -/
theorem abv_det_one_add_le_prod_one_add_sum_abv (E : Matrix n n R) (abv : AbsoluteValue R S) :
    abv (1 + E).det ≤ ∏ i, (1 + ∑ j, abv (E i j)) := by
  refine (abv_det_le_prod_sum_abv _ abv).trans <|
    prod_le_prod₀ (fun i _ ↦ sum_nonneg fun j _ ↦ abv.nonneg _) fun i _ ↦ ?_
  have hone : ∑ j, abv ((1 : Matrix n n R) i j) ≤ 1 := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · have h0 (x : R) : abv x = 0 := by rw [Subsingleton.elim x 0, map_zero]
      simp [h0]
    · simp [Matrix.one_apply, apply_ite abv]
  calc ∑ j, abv ((1 + E) i j) ≤ ∑ j, (abv ((1 : Matrix n n R) i j) + abv (E i j)) :=
        sum_le_sum fun j _ ↦ abv.add_le _ _
    _ ≤ 1 + ∑ j, abv (E i j) := by
      rw [sum_add_distrib]
      gcongr

/-- **Hadamard's bound for a perturbation of the identity, column form.** For an absolute value
`abv`, `abv (1 + E).det ≤ ∏ j, (1 + ∑ i, abv (E i j))`. -/
theorem abv_det_one_add_le_prod_one_add_sum_abv' (E : Matrix n n R) (abv : AbsoluteValue R S) :
    abv (1 + E).det ≤ ∏ j, (1 + ∑ i, abv (E i j)) := by
  rw [← det_transpose, transpose_add, transpose_one]
  simpa only [transpose_apply] using abv_det_one_add_le_prod_one_add_sum_abv Eᵀ abv

/-- **Hadamard's bound for a perturbation of the identity, row form, for `|·|`.** Over a linearly
ordered commutative ring, `|det (1 + E)| ≤ ∏ i, (1 + ∑ j, |E i j|)`. -/
theorem abs_det_one_add_le_prod_one_add_sum_abs (E : Matrix n n S) :
    |(1 + E).det| ≤ ∏ i, (1 + ∑ j, |E i j|) :=
  abv_det_one_add_le_prod_one_add_sum_abv E AbsoluteValue.abs

/-- **Hadamard's bound for a perturbation of the identity, column form, for `|·|`.** Over a
linearly ordered commutative ring, `|det (1 + E)| ≤ ∏ j, (1 + ∑ i, |E i j|)`. -/
theorem abs_det_one_add_le_prod_one_add_sum_abs' (E : Matrix n n S) :
    |(1 + E).det| ≤ ∏ j, (1 + ∑ i, |E i j|) :=
  abv_det_one_add_le_prod_one_add_sum_abv' E AbsoluteValue.abs

/-- **Ultrametric Hadamard bound, column form.** For a nonarchimedean absolute value `abv`, if
column `j` of `A` is bounded entrywise in `abv` by `b j`, then `abv A.det ≤ ∏ j, b j`. -/
theorem abv_det_le_prod_of_le' (A : Matrix n n R) {abv : AbsoluteValue R S}
    (habv : IsNonarchimedean abv) {b : n → S} (hA : ∀ i j, abv (A i j) ≤ b j) :
    abv A.det ≤ ∏ j, b j := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim A.det 0, map_zero]
    rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
    · simp
    · exact prod_nonneg fun j _ ↦ (abv.nonneg (A i₀ j)).trans (hA i₀ j)
  rw [det_apply]
  obtain ⟨σ, -, hσ⟩ := habv.finset_image_add_of_nonempty _ (univ_nonempty (α := Perm n))
  refine hσ.trans ?_
  rw [abv.map_units_int_smul, abv.map_prod]
  gcongr with j
  exact hA (σ j) j

/-- **Ultrametric Hadamard bound, row form.** For a nonarchimedean absolute value `abv`, if row `i`
of `A` is bounded entrywise in `abv` by `b i`, then `abv A.det ≤ ∏ i, b i`. -/
theorem abv_det_le_prod_of_le (A : Matrix n n R) {abv : AbsoluteValue R S}
    (habv : IsNonarchimedean abv) {b : n → S} (hA : ∀ i j, abv (A i j) ≤ b i) :
    abv A.det ≤ ∏ i, b i := by
  simpa only [det_transpose, transpose_apply] using
    abv_det_le_prod_of_le' Aᵀ habv fun i j => hA j i

/-- A square matrix with entries in the nonarchimedean unit ball has determinant in the unit
ball. -/
theorem abv_det_le_one_of_isNonarchimedean {A : Matrix n n R} {abv : AbsoluteValue R S}
    (habv : IsNonarchimedean abv) (hA : ∀ i j, abv (A i j) ≤ 1) :
    abv A.det ≤ 1 :=
  (A.abv_det_le_prod_of_le' habv hA).trans_eq prod_const_one

/-- If `A * B = 1` and both `A` and `B` have entries in the nonarchimedean unit ball, then
`abv A.det = 1`. -/
theorem abv_det_eq_one_of_mul_eq_one [Nontrivial R] {A B : Matrix n n R} {abv : AbsoluteValue R S}
    (habv : IsNonarchimedean abv) (hAB : A * B = 1) (hA : ∀ i j, abv (A i j) ≤ 1)
    (hB : ∀ i j, abv (B i j) ≤ 1) :
    abv A.det = 1 := by
  refine le_antisymm (A.abv_det_le_one_of_isNonarchimedean habv hA) ?_
  have hmul : abv A.det * abv B.det = 1 := by
    rw [← map_mul, ← det_mul, hAB, det_one, map_one]
  calc (1 : S) = abv A.det * abv B.det := hmul.symm
    _ ≤ abv A.det * 1 :=
      mul_le_mul_of_nonneg_left (B.abv_det_le_one_of_isNonarchimedean habv hB) (abv.nonneg _)
    _ = abv A.det := mul_one _

/-- A uniform bound on the absolute values of all permutation products bounds the determinant
by the same bound times the factorial of the matrix size. Unlike an entrywise bound, this can
retain correlations between the factors in each permutation product. -/
theorem abv_det_le_factorial_mul_of_forall_perm (A : Matrix n n R) (abv : AbsoluteValue R S)
    {B : S} (hA : ∀ σ : Perm n, ∏ i, abv (A (σ i) i) ≤ B) :
    abv A.det ≤ (Fintype.card n).factorial * B := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim A.det 0, map_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      ((prod_nonneg fun _ _ ↦ abv.nonneg _).trans (hA 1))
  calc
    abv A.det ≤ ∑ σ : Perm n, abv (Perm.sign σ • ∏ i, A (σ i) i) := by
      rw [det_apply]
      exact abv.sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, abv (A (σ i) i) :=
      sum_congr rfl fun σ _ ↦ by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ _σ : Perm n, B := sum_le_sum fun σ _ ↦ hA σ
    _ = (Fintype.card n).factorial * B := by simp [Fintype.card_perm]

/-- **Factorial determinant bound, column form.** If column `j` of `A` is bounded entrywise in
`abv` by `b j`, then `abv A.det ≤ n! · ∏ j, b j`, where `n` is the size of the matrix. This
refines Mathlib's uniform `Matrix.det_le` to column-dependent bounds. -/
theorem abv_det_le_factorial_prod' (A : Matrix n n R) (abv : AbsoluteValue R S) {b : n → S}
    (hA : ∀ i j, abv (A i j) ≤ b j) :
    abv A.det ≤ (Fintype.card n).factorial * ∏ j, b j :=
  abv_det_le_factorial_mul_of_forall_perm A abv fun σ ↦ by gcongr with j; exact hA (σ j) j

/-- **Factorial determinant bound, row form.** If row `i` of `A` is bounded entrywise in `abv` by
`b i`, then `abv A.det ≤ n! · ∏ i, b i`, where `n` is the size of the matrix. This refines
Mathlib's uniform `Matrix.det_le` to row-dependent bounds. -/
theorem abv_det_le_factorial_prod (A : Matrix n n R) (abv : AbsoluteValue R S) {b : n → S}
    (hA : ∀ i j, abv (A i j) ≤ b i) :
    abv A.det ≤ (Fintype.card n).factorial * ∏ i, b i := by
  simpa only [det_transpose, transpose_apply] using
    abv_det_le_factorial_prod' Aᵀ abv fun i j ↦ hA j i

/-- **Cramer's rule with bounded entries.** If every entry of `A` has `abv` at most `M` and every
entry of `b` has `abv` at most `M'`, then every entry of `cramer A b` has `abv` at most
`n! · M ^ (n - 1) · M'`, where `n` is the size of the matrix. When `A` is invertible, the solution
of `A x = b` is `(det A)⁻¹ • cramer A b`. -/
theorem abv_cramer_apply_le {A : Matrix n n R} {b : n → R} {abv : AbsoluteValue R S} {M M' : S}
    (hA : ∀ i j, abv (A i j) ≤ M) (hb : ∀ i, abv (b i) ≤ M') (i : n) :
    abv (cramer A b i) ≤ (Fintype.card n).factorial * (M ^ (Fintype.card n - 1) * M') := by
  rw [cramer_apply]
  -- Column `i` of `A.updateCol i b` is `b`; the other columns are those of `A`.
  refine (abv_det_le_factorial_prod' _ abv (b := fun j ↦ if j = i then M' else M)
    fun k j ↦ ?_).trans_eq ?_
  · by_cases h : j = i
    · simpa [h] using hb k
    · simpa [h] using hA k j
  · rw [Fintype.prod_eq_mul_prod_compl i, prod_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hj)]
    simp [card_compl, mul_comm M']

/-- **Integral factors preserve an entrywise bound.** For a nonarchimedean absolute value `abv`, if
the entries of `A` have `abv` at most `ε ≥ 0`, and row `i` of `P` and column `j` of `Q` have entries
in the unit ball, then `abv ((P * A * Q) i j) ≤ ε`. The matrices may be rectangular. -/
theorem abv_mul_mul_apply_le_of_isNonarchimedean {R S l m o p : Type*} [Semiring R] [Semiring S]
    [LinearOrder S] [IsOrderedRing S] [Fintype m] [Fintype o] {abv : AbsoluteValue R S}
    (habv : IsNonarchimedean abv) {P : Matrix l m R} {A : Matrix m o R} {Q : Matrix o p R} {ε : S}
    (hε : 0 ≤ ε) {i : l} {j : p} (hP : ∀ k, abv (P i k) ≤ 1) (hA : ∀ k k', abv (A k k') ≤ ε)
    (hQ : ∀ k, abv (Q k j) ≤ 1) : abv ((P * A * Q) i j) ≤ ε := by
  rw [Matrix.mul_apply']
  refine (abv.apply_dotProduct_le_mul_of_isNonarchimedean habv hε zero_le_one (fun k ↦ ?_)
    hQ).trans_eq (mul_one ε)
  rw [Matrix.mul_apply']
  exact (abv.apply_dotProduct_le_mul_of_isNonarchimedean habv zero_le_one hε hP
    fun k' ↦ hA k' k).trans_eq (one_mul ε)

/-- **Integral factors do not increase the largest entry.** For a nonarchimedean absolute value
`abv`, if the entries of `P` and `Q` are in the unit ball, the largest `log₂ (abv x)` over the
entries `x` of `P * A * Q` is at most the largest over the entries of `A`. -/
theorem sup_logTwo_mul_mul_le_of_isNonarchimedean {R l m o p : Type*} [Semiring R] [Fintype l]
    [Fintype m] [Fintype o] [Fintype p] {abv : AbsoluteValue R ℝ} (habv : IsNonarchimedean abv)
    {P : Matrix l m R} {A : Matrix m o R} {Q : Matrix o p R} (hP : ∀ i k, abv (P i k) ≤ 1)
    (hQ : ∀ k j, abv (Q k j) ≤ 1) :
    univ.sup (fun x : l × p ↦ abv.logTwo ((P * A * Q) x.1 x.2)) ≤
      univ.sup fun x : m × o ↦ abv.logTwo (A x.1 x.2) := by
  refine Finset.sup_le fun x _ ↦ ?_
  rcases isEmpty_or_nonempty (m × o) with h | h
  · -- without entries, `A` and so `P * A * Q` vanish
    have hA : A = 0 := Matrix.ext fun i j ↦ (h.false (i, j)).elim
    simp [hA]
  obtain ⟨q, -, hq⟩ := univ.exists_max_image (fun q : m × o ↦ abv (A q.1 q.2)) univ_nonempty
  refine (AbsoluteValue.logTwo_le_logTwo_iff.2 ?_).trans
    (le_sup (f := fun x : m × o ↦ abv.logTwo (A x.1 x.2)) (mem_univ q))
  exact abv_mul_mul_apply_le_of_isNonarchimedean habv (abv.nonneg _) (hP x.1)
    (fun i j ↦ hq (i, j) (mem_univ _)) fun j ↦ hQ j x.2

/-- The entries of the identity matrix have absolute value at most `1`. -/
theorem abv_one_apply_le_one {R S m : Type*} [Semiring R] [Semiring S] [LinearOrder S]
    [IsStrictOrderedRing S] [DecidableEq m] (abv : AbsoluteValue R S) (i j : m) :
    abv ((1 : Matrix m m R) i j) ≤ 1 := by
  rcases subsingleton_or_nontrivial R
  · simp [Subsingleton.elim ((1 : Matrix m m R) i j) 0]
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- **Integral factors preserve approximations.** For a nonarchimedean absolute value `abv`, if the
entries of `A - B` have `abv` at most `ε ≥ 0`, and row `i` of `P` and column `j` of `Q` have entries
in the unit ball, then the `(i, j)` entries of `P * A * Q` and `P * B * Q` differ by an element of
`abv` at most `ε`. -/
theorem abv_mul_mul_apply_sub_mul_mul_apply_le_of_isNonarchimedean {R S l m o p : Type*} [Ring R]
    [Semiring S] [LinearOrder S] [IsOrderedRing S] [Fintype m] [Fintype o] {abv : AbsoluteValue R S}
    (habv : IsNonarchimedean abv) {P : Matrix l m R} {A B : Matrix m o R} {Q : Matrix o p R} {ε : S}
    (hε : 0 ≤ ε) {i : l} {j : p} (hP : ∀ k, abv (P i k) ≤ 1)
    (hAB : ∀ k k', abv (A k k' - B k k') ≤ ε) (hQ : ∀ k, abv (Q k j) ≤ 1) :
    abv ((P * A * Q) i j - (P * B * Q) i j) ≤ ε := by
  rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact abv_mul_mul_apply_le_of_isNonarchimedean habv hε hP
    (fun k k' ↦ by rw [Matrix.sub_apply]; exact hAB k k') hQ

/-- If the entries of all the matrices `M t` have `abv` at most `a ≥ 0`, so do the entries of the
block diagonal matrix with blocks `M t`. -/
theorem abv_blockDiagonal'_apply_le {R S τ : Type*} [Semiring R] [Semiring S] [PartialOrder S]
    [DecidableEq τ] {l m : τ → Type*} {abv : AbsoluteValue R S} {M : ∀ t, Matrix (l t) (m t) R}
    {a : S} (ha : 0 ≤ a) (h : ∀ t i j, abv (M t i j) ≤ a) (x : Σ t, l t) (y : Σ t, m t) :
    abv (blockDiagonal' M x y) ≤ a := by
  obtain ⟨t, i⟩ := x
  obtain ⟨s, j⟩ := y
  by_cases hts : t = s
  · subst hts
    rw [blockDiagonal'_apply_eq]
    exact h t i j
  · rwa [blockDiagonal'_apply_ne _ _ _ hts, map_zero]

open scoped Kronecker in
/-- Bounds `a` and `b` on the absolute values of an entry of `P` and an entry of `Q` give the bound
`a * b` for their product, an entry of the Kronecker product `P ⊗ₖ Q`. -/
theorem abv_kronecker_apply_le {R S l m o p : Type*} [Semiring R] [Semiring S] [PartialOrder S]
    [IsOrderedRing S] {abv : AbsoluteValue R S} {P : Matrix l m R} {Q : Matrix o p R} {a b : S}
    {i : l × o} {j : m × p} (hP : abv (P i.1 j.1) ≤ a) (hQ : abv (Q i.2 j.2) ≤ b) :
    abv ((P ⊗ₖ Q) i j) ≤ a * b := by
  rw [kroneckerMap_apply, map_mul]
  exact mul_le_mul hP hQ (abv.nonneg _) ((abv.nonneg _).trans hP)

/-- The matrix `1 + |F|` is entrywise nonnegative. -/
theorem one_add_map_abs_nonneg {T ι : Type*} [AddCommGroup T] [LinearOrder T]
    [IsOrderedAddMonoid T] [One T] [ZeroLEOneClass T] [DecidableEq ι]
    (F : Matrix ι ι T) (i j : ι) : 0 ≤ (1 + F.map abs) i j :=
  add_nonneg (zero_le_one_elem i j) (abs_nonneg _)

section OrderedRing

variable {T : Type*} [Ring T] [LinearOrder T] [IsOrderedRing T]

/-- The entrywise triangle inequality for a matrix–vector product: `|A v| ≤ |A| |v|`, that is,
`|(A *ᵥ v) i| ≤ ∑ j, |A i j| |v j|` for every `i`. -/
theorem abs_mulVec_le {l m : Type*} [Fintype m] (A : Matrix l m T) (v : m → T) :
    |A *ᵥ v| ≤ A.map abs *ᵥ |v| := fun i ↦ by
  simpa only [Pi.abs_apply, mulVec, dotProduct, map_apply, abs_mul] using
    abs_sum_le_sum_abs (fun j ↦ A i j * v j) univ

/-- The entrywise bound `|(1 + F) *ᵥ v| ≤ (1 + |F|) *ᵥ |v|`. -/
theorem abs_one_add_mulVec_le (F : Matrix n n T) (v : n → T) :
    |(1 + F) *ᵥ v| ≤ (1 + F.map abs) *ᵥ |v| := by
  simp only [add_mulVec, one_mulVec]
  exact fun i ↦ (abs_add_le _ _).trans (add_le_add_right (abs_mulVec_le F v i) _)

/-- Entrywise bounds `|A i k| ≤ P i k` along row `i` and `|B k j| ≤ Q k j` along column `j`
bound the entry `|(A * B) i j|` by `(P * Q) i j`. -/
theorem abs_mul_apply_le_mul_apply {l m o : Type*} [Fintype m] {A P : Matrix l m T}
    {B Q : Matrix m o T} {i : l} {j : o} (hA : ∀ k, |A i k| ≤ P i k)
    (hB : ∀ k, |B k j| ≤ Q k j) : |(A * B) i j| ≤ (P * Q) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hA k) (hB k) (abs_nonneg _) ((abs_nonneg _).trans (hA k))

/-- Entrywise bounds `|A i k| ≤ C` and `|B k j| ≤ D` bound every entry of `A * B` by `m · C · D`,
where `m` is the number of columns of `A`. -/
theorem abs_mul_apply_le {l m o : Type*} [Fintype m] {A : Matrix l m T} {B : Matrix m o T}
    {C D : T} (hA : ∀ i k, |A i k| ≤ C) (hB : ∀ k j, |B k j| ≤ D) (i : l) (j : o) :
    |(A * B) i j| ≤ Fintype.card m * (C * D) := by
  simpa [Matrix.mul_apply, Matrix.of_apply] using
    abs_mul_apply_le_mul_apply (P := Matrix.of fun _ _ ↦ C) (Q := Matrix.of fun _ _ ↦ D)
      (hA i) (fun k ↦ hB k j)

end OrderedRing

/-- If every absolute row sum `∑ j, |A i j|` of a square matrix `A` is at most `α`, then every row
sum of the `k`-th power of its entrywise absolute value `|A|` is at most `α ^ k`. -/
theorem map_abs_pow_mulVec_one_apply_le {T : Type*} [Ring T] [LinearOrder T]
    [IsStrictOrderedRing T] {A : Matrix n n T} {α : T} (hA : ∀ i, ∑ j, |A i j| ≤ α) (k : ℕ)
    (i : n) : (A.map abs ^ k *ᵥ 1) i ≤ α ^ k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hα₀ : 0 ≤ α := (sum_nonneg fun j _ ↦ abs_nonneg (A i j)).trans (hA i)
    rw [pow_succ', ← mulVec_mulVec, pow_succ']
    generalize A.map abs ^ k *ᵥ 1 = u at ih ⊢
    simp only [mulVec, dotProduct, map_apply]
    calc ∑ j, |A i j| * u j ≤ ∑ j, |A i j| * α ^ k :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _)
      _ ≤ α * α ^ k := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hA i) (pow_nonneg hα₀ k)

/-- A matrix with finitely many rows and columns is bounded entrywise in absolute value. -/
theorem exists_abs_apply_le {l m : Type*} [Finite l] [Finite m] (A : Matrix l m S) :
    ∃ C, ∀ i j, |A i j| ≤ C := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : l × m ↦ |A p.1 p.2|
  exact ⟨C, fun i j ↦ hC (i, j)⟩

/-- Multiplying by fixed matrices on both sides preserves the entrywise boundedness in absolute
value of a family of matrices. -/
theorem exists_abs_mul_mul_apply_le {ι l m o p : Type*} [Finite l] [Fintype m] [Fintype o]
    [Finite p] {F : ι → Matrix m o S} (P : Matrix l m S) (Q : Matrix o p S)
    (hF : ∃ C, ∀ x i j, |F x i j| ≤ C) : ∃ C, ∀ x i j, |(P * F x * Q) i j| ≤ C := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨c, hc⟩ := exists_abs_apply_le P
  obtain ⟨d, hd⟩ := exists_abs_apply_le Q
  exact ⟨_, fun x ↦ abs_mul_apply_le (abs_mul_apply_le hc (hC x)) hd⟩

/-- An entrywise bound `|A i j| ≤ C` bounds every entry of the adjugate of `A` by
`n! · (max C 1) ^ n`, where `n` is the size of the matrix: each entry of the adjugate is the
determinant of `A` with one row replaced by a standard basis vector. -/
theorem abs_adjugate_apply_le {A : Matrix n n S} {C : S} (hA : ∀ i j, |A i j| ≤ C) (i j : n) :
    |adjugate A i j| ≤ (Fintype.card n).factorial * max C 1 ^ Fintype.card n := by
  rw [adjugate_apply]
  calc _ ≤ (Fintype.card n).factorial * ∏ _k : n, max C 1 :=
        abv_det_le_factorial_prod _ AbsoluteValue.abs fun k l ↦ ?_
    _ = _ := by rw [prod_const, card_univ]
  rw [AbsoluteValue.abs_apply, updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact (hA k l).trans (le_max_left _ _)

end Matrix
