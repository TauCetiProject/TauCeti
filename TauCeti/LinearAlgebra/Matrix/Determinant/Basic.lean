/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# Basic determinant formulas

Additions to Mathlib's `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`.

Mathlib computes the determinant of a matrix indexed by a singleton type (`Matrix.det_unique`)
and of a `Fin 2`-indexed matrix (`Matrix.det_fin_two`). A two-by-two matrix also arises indexed
by `m ⊕ n` with `m` and `n` singletons, for instance as `fromBlocks` of four `1 × 1` blocks or on
the `l ⊕ l` index of the standard symplectic form `Matrix.J l R`. `Matrix.det_sum_unique` gives
its determinant in coordinates, so that such a matrix need not be reindexed along `Fin 2` by hand.

A first column of ones lets a square matrix drop one size: subtracting each row from its
successor (`Matrix.det_eq_of_forall_row_eq_smul_add_pred`) leaves a single `1` in that column, and
expanding along it (`Matrix.det_succ_column_zero`) leaves the matrix of consecutive row
differences of the remaining columns.

For a difference system `σY = AY` and an invertible matrix `G`, the substitution `Z = GY`
changes the system matrix to `σ.mapMatrix G * A * G⁻¹`. Its determinant is multiplied by
`σ (det G) / det G`, so the determinant system undergoes a rank-one gauge change. If `M` is
invertible and `M g(Q) = h(Q)` for two ring homomorphisms `g` and `h`, applied to the entries of a
square matrix `Q`, then `g (det Q)` and `h (det Q)` are associated.

## Main results

* `Matrix.exists_perm_forall_ne_zero_of_det_ne_zero`: a square matrix with nonzero determinant has
  a permutation diagonal of nonzero entries.
* `Matrix.exists_equiv_forall_ne_zero_of_mul_eq_one`: an invertible rectangular matrix over
  a nontrivial commutative ring has nonzero entries along some bijection between its columns and its
  rows.
* `Matrix.det_eq_prod_diag_of_forall_ne_zero_le`: a square matrix whose nonzero entries move
  weakly down from left to right has the product of its diagonal entries as determinant.
* `Matrix.exists_det_submatrix_succAbove_ne_zero_of_det_ne_zero`: a square matrix with nonzero
  determinant has a nonzero cofactor in every column.
* `Matrix.ne_zero_of_det_ne_zero`, `Matrix.fromBlocks_zero_ne_zero_of_det_ne_zero`: a square
  matrix over a nonempty index type with nonzero determinant, and the degenerate block matrix
  `fromBlocks D 0 0 0` built from one, are nonzero.
* `Matrix.det_updateRow_updateRow_swap`: exchanging the vectors in two prescribed rows reverses
  the determinant.
* `Matrix.det_updateRow_one`: replacing row `k` of the identity matrix by `v` produces determinant
  `v k`.
* `Matrix.det_eq_add_of_row_eq_add`: additivity of the determinant in one row, for matrices that
  agree in every other row.
* `Matrix.det_mul_offDiag_row_eq_det_mul_offDiag_col`: multiplying the off-diagonal entries of
  row `r` by `x` gives the same determinant as multiplying the off-diagonal entries of column `r`
  by `x`.
* `Matrix.det_mapMatrix_mul_mul_nonsing_inv`: the determinant under twisted gauge change, with
  the formula also valid for singular `G` using totalized inversion and division.
* `Matrix.associated_map_det_of_mul_map_eq`: the determinant of a solution of `M g(Q) = h(Q)`.
* `Matrix.det_mem_nonZeroDivisors_of_isUnit_map`: a matrix which becomes invertible under an
  injective ring homomorphism has a nonzerodivisor as determinant.
* `Matrix.det_sum_unique`: the determinant of a matrix on `m ⊕ n`, for singletons `m` and `n`.
* `Matrix.det_transpose_of_cons_cons`: the determinant of the `2 × 2` matrix with columns `u` and
  `v` is `u₀ v₁ - u₁ v₀`.
* `Matrix.mulVec_area_fin_two`: a `2 × 2` matrix scales the area form `x₀ y₁ - x₁ y₀` by its
  determinant.
* `Matrix.detRowAlternating_fin_two`: the determinant of two rows `a, b` of length two, as an
  alternating map of the rows, is `a 0 * b 1 - a 1 * b 0`.
* `Matrix.det_succ_eq_mul_det_submatrix_of_column_zero`: a square matrix whose first column is
  zero below the first row has determinant `M 0 0` times the determinant of its lower-right minor.
* `Matrix.det_eq_det_of_col_zero_eq_one`: a square matrix whose first column is constant `1` has
  the determinant of its consecutive row differences on the remaining columns.
* `Matrix.det_eq_det_of_sum_row_eq_one`: a square matrix whose rows sum to `1` has the determinant
  of the differences of its rows with the first row on the remaining columns.
* `Matrix.det_of_sum_rows`: the determinant of a matrix whose rows are sums over finite sets is the
  sum, over the choices of one summand in each row, of the determinants of the resulting matrices.
* `Matrix.det_sum_eq_sum_det`: the multilinear expansion of the determinant of a sum of matrices by
  columns.
* `Matrix.det_submatrix_ne_zero_of_map`: a minor whose image under a ring homomorphism is nonzero
  is nonzero, and `Matrix.det_submatrix_map_ne_zero_iff` is the converse for an injective one.
* `Matrix.exists_isUnit_det_row_eq`: any row with a unit entry extends to a matrix with unit
  determinant.
* `Matrix.isUnit_det_mul_add_one_sub`: for an idempotent `P` commuting with an invertible `g`,
  the matrix `P * g + 1 - P` has invertible determinant.
* `Matrix.det_one_add_mul_conj_sub_one`: the determinant `det (1 + Q (M - 1))` of the compression
  of `M` to `Q` is unchanged when `M` is conjugated by an invertible matrix commuting with `Q`.
* `Matrix.isUnit_det_map_intCast`: an integer matrix with nonzero determinant has unit
  determinant over every field of characteristic zero.
* `Matrix.intCast_det_one_sub`: the determinant of `1 - M` for an integer matrix `M`, cast to a
  commutative ring, is the determinant of `1 - M` over that ring.
* `Matrix.map_ne_zero_of_det_eq`, `Matrix.det_map_eq_zero_of_det_eq`: an integral matrix of
  determinant `p` is singular modulo `p`, and for two-by-two matrices and `p > 1` it is nonzero
  modulo `p`.
* `Matrix.det_one_sub_pow`: `det (1 - Aᵏ) = det (1 + A + ⋯ + Aᵏ⁻¹) det (1 - A)`, so
  `det (1 - A)` divides `det (1 - Aᵏ)` (`Matrix.det_one_sub_dvd_det_one_sub_pow`). Hence
  `det (1 - Aⁿᵏ) ≠ 0` gives `det (1 - Aⁿ) ≠ 0` (`Matrix.det_one_sub_pow_ne_zero_of_mul`) and
  `det (1 - Aⁿ) ≠ 0` gives `det (1 - A) ≠ 0` (`Matrix.det_one_sub_ne_zero_of_pow`).
* `Matrix.det_one_sub_sub_one_mem`: if the entries of `A` lie in an ideal `I`, then
  `det (1 - A) - 1 ∈ I`.
* `Matrix.det_ne_zero_of_sub_one_mem`: a matrix congruent to `1` modulo a proper ideal has nonzero
  determinant.
* `Matrix.det_of_comp_eq_zero_of_not_injective`: a matrix whose row `i` is `f (x i)` for a
  non-injective `x` has two equal rows, hence determinant zero.
* `RingHom.det_map_ne_zero_of_isUnit_det`: the image of a matrix with unit determinant under a ring
  homomorphism to a nontrivial commutative ring has nonzero determinant.
* `RingHom.det_map_eq_one`: the image of a matrix of determinant one under a ring homomorphism has
  determinant one.
* `RingHom.map_det_one_sub`: a ring homomorphism sends `det (1 - A)` to `det (1 - f A)`.
* `Matrix.isUnit_det_one_add_smul`: a matrix congruent to `1` modulo an element of the Jacobson
  radical has unit determinant.

## Provenance

`Matrix.det_eq_add_of_row_eq_add` is adapted from the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/New/Spanning/Bessel/Basic.lean`, declaration `New.det_eq_add_of_row_eq_add`.
-/

public section

namespace Matrix

/-- **Leibniz expansion.** A square matrix with nonzero determinant has a permutation diagonal of
nonzero entries: some permutation `σ` has `A (σ i) i ≠ 0` for every `i`. -/
theorem exists_perm_forall_ne_zero_of_det_ne_zero {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} (h : A.det ≠ 0) : ∃ σ : Equiv.Perm n, ∀ i, A (σ i) i ≠ 0 := by
  rw [det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ, fun i hi => hσ (by
    rw [Finset.prod_eq_zero (f := fun i => A (σ i) i) (Finset.mem_univ i) hi, smul_zero])⟩

/-- If `B` and `C` are mutually inverse rectangular matrices over a nontrivial commutative ring,
some bijection `e` between the columns and the rows of `B` has `B (e i) i ≠ 0` for every `i`. -/
theorem exists_equiv_forall_ne_zero_of_mul_eq_one {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] [Nontrivial R] {B : Matrix m n R}
    {C : Matrix n m R} (hBC : B * C = 1) (hCB : C * B = 1) : ∃ e : n ≃ m, ∀ i, B (e i) i ≠ 0 := by
  let e : n ≃ m := Fintype.equivOfCardEq (square_of_invertible _ _ hCB hBC)
  have h : B.submatrix e id * C.submatrix id e = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hBC, submatrix_one_equiv]
  obtain ⟨σ, hσ⟩ :=
    exists_perm_forall_ne_zero_of_det_ne_zero (isUnit_det_of_right_inverse h).ne_zero
  exact ⟨σ.trans e, hσ⟩

/-- A square matrix whose nonzero entries move weakly down from left to right, in the sense that a
nonzero entry in column `j` lies in no lower row than a nonzero entry in a later column `j'`, has
the product of its diagonal entries as determinant: only the identity permutation contributes to
the Leibniz expansion. -/
theorem det_eq_prod_diag_of_forall_ne_zero_le {n R : Type*} [Fintype n] [DecidableEq n]
    [LinearOrder n] [CommRing R] {A : Matrix n n R}
    (h : ∀ ⦃i i' j j' : n⦄, j < j' → A i j ≠ 0 → A i' j' ≠ 0 → i ≤ i') :
    A.det = ∏ i, A i i := by
  rw [det_apply', Finset.sum_eq_single 1 (fun σ _ hσ ↦ ?_) (by simp)]
  · simp
  · -- A nonzero term has `σ` strictly increasing, hence `σ = 1`.
    by_contra hne
    have hσ' : ∀ i, A (σ i) i ≠ 0 := fun i hi ↦
      hne (by rw [Finset.prod_eq_zero (f := fun i ↦ A (σ i) i) (Finset.mem_univ i) hi, mul_zero])
    have hmono : StrictMono σ := fun j j' hjj' ↦
      (h hjj' (hσ' j) (hσ' j')).lt_of_ne (σ.injective.ne hjj'.ne)
    exact hσ (Equiv.ext fun i ↦ congrFun hmono.eq_id i)

/-- A square matrix over a nonempty index type with nonzero determinant is nonzero. -/
theorem ne_zero_of_det_ne_zero {n R : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [CommRing R] {A : Matrix n n R} (h : A.det ≠ 0) : A ≠ 0 :=
  fun h0 ↦ h (by rw [h0, det_zero])

/-- **Laplace expansion along a column.** If a square matrix has nonzero determinant, then every
column `j` has a nonzero cofactor: the minor without some row `i` and the column `j` is nonzero. -/
theorem exists_det_submatrix_succAbove_ne_zero_of_det_ne_zero {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : A.det ≠ 0) (j : Fin (n + 1)) :
    ∃ i : Fin (n + 1), (A.submatrix i.succAbove j.succAbove).det ≠ 0 := by
  rw [det_succ_column A j] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, right_ne_zero_of_mul hi⟩

/-- The degenerate block matrix `fromBlocks D 0 0 0`, with `D` square over a nonempty index type
and `det D ≠ 0`, is nonzero. -/
theorem fromBlocks_zero_ne_zero_of_det_ne_zero {m n R : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [CommRing R] {D : Matrix m m R} (h : D.det ≠ 0) :
    fromBlocks D 0 0 (0 : Matrix n n R) ≠ 0 :=
  fun h0 ↦ ne_zero_of_det_ne_zero h (fromBlocks_inj.mp (h0.trans fromBlocks_zero.symm)).1

variable {m n R : Type*} [Unique m] [Unique n] [DecidableEq m] [DecidableEq n] [Fintype m]
  [Fintype n] [CommRing R]

/-- The determinant of a matrix indexed by `m ⊕ n`, for singleton types `m` and `n`, is the
two-by-two determinant of its entries. -/
theorem det_sum_unique (A : Matrix (m ⊕ n) (m ⊕ n) R) :
    A.det = A (Sum.inl default) (Sum.inl default) * A (Sum.inr default) (Sum.inr default)
      - A (Sum.inl default) (Sum.inr default) * A (Sum.inr default) (Sum.inl default) := by
  -- Reindex along `Fin 2 ≃ m ⊕ n`. It sends `0` to `Sum.inl default` and `1` to `Sum.inr default`
  -- by definition, so `det_fin_two` is the claim up to `rfl`; `simp` cannot see through the
  -- numerals `0, 1 : Fin 2` to evaluate `finSumFinEquiv.symm` on them.
  rw [← det_submatrix_equiv_self (finSumFinEquiv.symm.trans <|
    (Equiv.ofUnique (Fin 1) m).sumCongr (Equiv.ofUnique (Fin 1) n)) A, det_fin_two]
  rfl

end Matrix

namespace Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The determinant of the `2 × 2` matrix with columns `u` and `v` is `u₀ v₁ - u₁ v₀`. -/
theorem det_transpose_of_cons_cons (u v : Fin 2 → R) :
    (of ![u, v])ᵀ.det = u 0 * v 1 - u 1 * v 0 := by
  rw [det_transpose, det_fin_two]
  simp only [of_apply, cons_val_zero, cons_val_one]

/-- A two-by-two matrix scales the area form `x₀ y₁ - x₁ y₀` on `R²` by its determinant. -/
theorem mulVec_area_fin_two (g : Matrix (Fin 2) (Fin 2) R) (x y : Fin 2 → R) :
    (g *ᵥ x) 0 * (g *ᵥ y) 1 - (g *ᵥ x) 1 * (g *ᵥ y) 0 = g.det * (x 0 * y 1 - x 1 * y 0) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

/-- The determinant of two rows of length two, as an alternating map of the rows:
`detRowAlternating ![a, b] = a 0 * b 1 - a 1 * b 0`. This is `Matrix.det_fin_two` read through
`Matrix.detRowAlternating`, whose value on a matrix is its determinant by definition. -/
theorem detRowAlternating_fin_two (a b : Fin 2 → R) :
    detRowAlternating ![a, b] = a 0 * b 1 - a 1 * b 0 :=
  det_fin_two (of ![a, b])

/-- If the column `0` of `M` is zero below the row `0`, then the determinant of `M` is `M 0 0`
times the determinant of the minor `M.submatrix Fin.succ Fin.succ`. -/
theorem det_succ_eq_mul_det_submatrix_of_column_zero (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hcol : ∀ i : Fin n, M i.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [hcol, Fin.succAbove_zero]

/-- **Expanding along a constant column `1`.** If the first column of a square matrix `N` is
constant equal to `1`, then `det N` is the determinant of the matrix of consecutive row
differences `N (i + 1) (j + 1) - N i (j + 1)` of the remaining columns.

Subtracting each row from its successor leaves `1` as the only nonzero entry of the first column,
in the first row, and the minor of that entry is the matrix of differences. -/
theorem det_eq_det_of_col_zero_eq_one (N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hN : ∀ i, N i 0 = 1) :
    N.det = (of fun i j : Fin n => N i.succ j.succ - N i.castSucc j.succ).det := by
  rw [det_eq_of_forall_row_eq_smul_add_pred (A := N)
    (B := of (Fin.cons (N 0) fun i => N i.succ - N i.castSucc)) (fun _ => 1) (fun _ => rfl)
    (fun _ _ => by simp), det_succ_column_zero, Fin.sum_univ_succ]
  simp [hN, submatrix]

/-- **Subtracting the first row from the others.** If every row of a square matrix `N` sums to
`1`, then `det N` is the determinant of the matrix of differences `N (i + 1) (j + 1) - N 0 (j + 1)`
of its rows with the first row, on the remaining columns.

After subtracting the first row from the others, the rows `1, …, n` sum to `0`. Replacing the first
column by the sum of all columns then leaves `1` as the only nonzero entry of that column, in the
first row, and the minor of that entry is the matrix of differences. -/
theorem det_eq_det_of_sum_row_eq_one (N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hN : ∀ i, ∑ j, N i j = 1) :
    N.det = (of fun i j : Fin n => N i.succ j.succ - N 0 j.succ).det := by
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    of fun i j => Fin.cases (N 0 j) (fun l => N l.succ j - N 0 j) i
  have hNB : N.det = B.det := by
    refine det_eq_of_forall_row_eq_smul_add_const (Fin.cases 0 fun _ => 1) 0 rfl fun i j => ?_
    induction i using Fin.cases <;> simp [B]
  have hcol : (fun i => ∑ j, (1 : R) • B i j) = Pi.single 0 1 := by
    funext i
    induction i using Fin.cases with
    | zero => simp [B, hN]
    | succ l => simp [B, Finset.sum_sub_distrib, hN]
  have hT := det_updateCol_sum B 0 fun _ => 1
  rw [hcol, one_smul] at hT
  rw [hNB, ← hT, det_succ_column_zero, Fin.sum_univ_succ]
  simp [submatrix, B]

end Matrix

namespace Matrix

/-- Interchanging the rows occupied by two prescribed vectors reverses the determinant. -/
theorem det_updateRow_updateRow_swap {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (j k : ι)
    (a b : ι → R) (h : j ≠ k) :
    ((A.updateRow j a).updateRow k b).det =
      -((A.updateRow k a).updateRow j b).det := by
  let M := (A.updateRow k a).updateRow j b
  have hkj : k ≠ j := Ne.symm h
  have he :
      M.submatrix (Equiv.swap j k) id =
        (A.updateRow j a).updateRow k b := by
    ext r l
    by_cases hrj : r = j
    · subst r
      simp [M, Matrix.submatrix_apply, Matrix.updateRow_apply, h, hkj]
    · by_cases hrk : r = k
      · subst r
        simp [M, Matrix.submatrix_apply, Matrix.updateRow_apply]
      · simp [M, Matrix.submatrix_apply, Matrix.updateRow_apply, hrj, hrk,
          Equiv.swap_apply_of_ne_of_ne hrj hrk]
  rw [← he, Matrix.det_permute]
  simp [M, Equiv.Perm.sign_swap h]

/-- The determinant of a square matrix whose row `i` is the sum of the rows `i` of two matrices
that agree with it in every other row is the sum of their determinants. -/
theorem det_eq_add_of_row_eq_add {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {A B C : Matrix m m R} (i : m)
    (h_row : A i = B i + C i) (hB : ∀ j ≠ i, B j = A j) (hC : ∀ j ≠ i, C j = A j) :
    A.det = B.det + C.det := by
  have h_update (X : Matrix m m R) (hX : ∀ j ≠ i, X j = A j) : A.updateRow i (X i) = X := by
    ext j k
    by_cases hj : j = i <;> simp [updateRow_apply, hj, hX]
  conv_lhs => rw [← updateRow_eq_self A i, h_row, det_updateRow_add, h_update B hB, h_update C hC]

/-- **Moving a scalar from a row to a column.** Multiplying the off-diagonal entries of row `r` by
`x` gives the same determinant as multiplying the off-diagonal entries of column `r` by `x`. -/
theorem det_mul_offDiag_row_eq_det_mul_offDiag_col {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (M : Matrix n n R) (r : n) (x : R) :
    det (of fun i j ↦ if i = r ∧ j ≠ r then x * M i j else M i j) =
      det (of fun i j ↦ if j = r ∧ i ≠ r then x * M i j else M i j) := by
  -- For a unit `x` the two matrices are conjugate by a diagonal matrix. In general the
  -- conjugation is carried out over `R[X]`, where `X` is regular, and evaluated at `x`.
  let K : Matrix n n (Polynomial R) := of fun i j ↦
    if i = r ∧ j ≠ r then Polynomial.X * Polynomial.C (M i j) else Polynomial.C (M i j)
  let H : Matrix n n (Polynomial R) := of fun i j ↦
    if j = r ∧ i ≠ r then Polynomial.X * Polynomial.C (M i j) else Polynomial.C (M i j)
  let D : Matrix n n (Polynomial R) := diagonal fun i ↦ if i = r then Polynomial.X else 1
  have hKD : K * D = D * H := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hi : i = r <;> by_cases hj : j = r <;> simp [K, H, hi, hj, Polynomial.X_mul]
  have hdet : K.det = H.det := by
    have h := congrArg det hKD
    simp only [det_mul, D, det_diagonal, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
    exact Polynomial.monic_X.isRegular.left ((mul_comm _ _).trans h)
  have hK : (Polynomial.evalRingHom x).mapMatrix K =
      of fun i j ↦ if i = r ∧ j ≠ r then x * M i j else M i j := by
    ext i j
    by_cases h : i = r ∧ j ≠ r <;> simp [K, h, mul_comm x]
  have hH : (Polynomial.evalRingHom x).mapMatrix H =
      of fun i j ↦ if j = r ∧ i ≠ r then x * M i j else M i j := by
    ext i j
    by_cases h : j = r ∧ i ≠ r <;> simp [H, h, mul_comm x]
  rw [← hK, ← hH, ← RingHom.map_det, ← RingHom.map_det, hdet]

/-- **A nonzero minor lifts along a ring homomorphism.** If the minor of `A.map f` on rows `r` and
columns `c` is nonzero, so is the minor of `A` on the same rows and columns. No injectivity of `f`
is needed: the image of the minor of `A` is the minor of `A.map f` (`RingHom.map_det_submatrix`). -/
theorem det_submatrix_ne_zero_of_map {m n R S l : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    [CommRing S] (f : R →+* S) {A : Matrix m n R} {r : l → m} {c : l → n}
    (h : ((A.map f).submatrix r c).det ≠ 0) : (A.submatrix r c).det ≠ 0 := by
  rw [← f.map_det_submatrix] at h
  exact ne_of_apply_ne f (by rwa [map_zero])

/-- Along an injective ring homomorphism `f`, a minor of `A.map f` is nonzero exactly when the
minor of `A` on the same rows and columns is nonzero. -/
theorem det_submatrix_map_ne_zero_iff {m n R S l : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    [CommRing S] {f : R →+* S} (hf : Function.Injective f) {A : Matrix m n R} {r : l → m}
    {c : l → n} : ((A.map f).submatrix r c).det ≠ 0 ↔ (A.submatrix r c).det ≠ 0 := by
  rw [← f.map_det_submatrix, map_ne_zero_iff f hf]

/-- An integer matrix with nonzero determinant has unit determinant over every field of
characteristic zero. -/
theorem isUnit_det_map_intCast {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [CharZero K]
    {A : Matrix n n ℤ} (hA : A.det ≠ 0) : IsUnit (A.map ((↑) : ℤ → K)).det := by
  rw [← Int.cast_det]
  exact (Int.cast_ne_zero.2 hA).isUnit

/-- The determinant of `1 - M` for an integer matrix `M`, cast to a commutative ring `R`, is the
determinant of `1 - M` computed over `R`. -/
theorem intCast_det_one_sub {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n ℤ) : (((1 - M).det : ℤ) : R) = (1 - M.map (Int.castRingHom R)).det := by
  rw [← eq_intCast (Int.castRingHom R), RingHom.map_det, map_sub, map_one, RingHom.mapMatrix_apply]

/-- An integral two-by-two matrix of determinant `p > 1` is nonzero modulo `p`: otherwise its
determinant would be divisible by `p²`. -/
theorem map_ne_zero_of_det_eq {p : ℕ} (hp : 1 < p) {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.det = p) : A.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  have hdvd (i j : Fin 2) : (p : ℤ) ∣ A i j := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using congrFun (congrFun h i) j
  obtain ⟨a, ha⟩ := hdvd 0 0
  obtain ⟨b, hb⟩ := hdvd 0 1
  obtain ⟨c, hc⟩ := hdvd 1 0
  obtain ⟨d, hd⟩ := hdvd 1 1
  rw [det_fin_two, ha, hb, hc, hd] at hA
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hp).ne'
  have h1 : (p : ℤ) * (p * (a * d - b * c)) = p * 1 := by linear_combination hA
  have h1' : (p : ℤ) ∣ 1 := ⟨a * d - b * c, (mul_left_cancel₀ hp0 h1).symm⟩
  exact hp.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1')

/-- An integral square matrix of determinant `p` is singular modulo `p`. -/
theorem det_map_eq_zero_of_det_eq {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    {A : Matrix n n ℤ} (hA : A.det = p) : (A.map (Int.castRingHom (ZMod p))).det = 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hA, map_natCast, ZMod.natCast_self]

/-- Since `1 - Aᵏ = (1 + A + ⋯ + Aᵏ⁻¹) (1 - A)`, the determinant of `1 - Aᵏ` is
`det (1 + A + ⋯ + Aᵏ⁻¹) det (1 - A)`. -/
theorem det_one_sub_pow {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (k : ℕ) :
    (1 - A ^ k).det = (∑ i ∈ Finset.range k, A ^ i).det * (1 - A).det := by
  rw [← geom_sum_mul_neg, det_mul]

/-- The determinant of `1 - A` divides the determinant of `1 - Aᵏ`. -/
theorem det_one_sub_dvd_det_one_sub_pow {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (k : ℕ) : (1 - A).det ∣ (1 - A ^ k).det :=
  Dvd.intro_left _ (det_one_sub_pow A k).symm

/-- If `det (1 - A ^ k) ≠ 0`, then `det (1 - A) ≠ 0`. -/
theorem det_one_sub_ne_zero_of_pow {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} {k : ℕ} (h : (1 - A ^ k).det ≠ 0) : (1 - A).det ≠ 0 :=
  ne_zero_of_dvd_ne_zero h (det_one_sub_dvd_det_one_sub_pow A k)

/-- If `det (1 - A ^ (m * k)) ≠ 0`, then `det (1 - A ^ m) ≠ 0`. -/
theorem det_one_sub_pow_ne_zero_of_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} {m k : ℕ} (h : (1 - A ^ (m * k)).det ≠ 0) : (1 - A ^ m).det ≠ 0 := by
  rw [pow_mul] at h
  exact det_one_sub_ne_zero_of_pow h

/-- A ring homomorphism sends `det (1 - A)` to `det (1 - f A)`. -/
theorem _root_.RingHom.map_det_one_sub {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) (A : Matrix ι ι R) : f (1 - A).det = (1 - A.map f).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub,
    Matrix.map_one _ (map_zero _) (map_one _)]
  exact map_sub _

/-- A matrix congruent to `1` modulo an ideal has determinant congruent to `1`: if every entry of
`A` lies in the ideal `I`, then `det (1 - A) - 1 ∈ I`. -/
theorem det_one_sub_sub_one_mem {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {I : Ideal R} {A : Matrix n n R} (hA : ∀ i j, A i j ∈ I) : (1 - A).det - 1 ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, RingHom.map_det_one_sub]
  have : A.map (Ideal.Quotient.mk I) = 0 := by
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hA i j)
  simp [this]

/-- A matrix congruent to `1` modulo a proper ideal has nonzero determinant: if every entry of
`A - 1` lies in the ideal `I ≠ ⊤`, then `det A ≠ 0`. -/
theorem det_ne_zero_of_sub_one_mem {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {I : Ideal R} (hI : I ≠ ⊤) {A : Matrix n n R} (hA : ∀ i j, (A - 1) i j ∈ I) : A.det ≠ 0 := by
  intro h0
  have h := det_one_sub_sub_one_mem (I := I) (A := 1 - A) fun i j ↦ by
    rw [← neg_sub, Matrix.neg_apply]
    exact I.neg_mem (hA i j)
  rw [sub_sub_cancel, h0, zero_sub, I.neg_mem_iff] at h
  exact I.ne_top_iff_one.1 hI h

/-- **Multilinearity of the determinant in all rows at once.** The determinant of a matrix whose
`i`-th row is a sum over a finite set `A i` is the sum, over the choices of one summand in each
row, of the determinants of the resulting matrices. -/
theorem det_of_sum_rows {ι R : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : ∀ i, Finset (κ i)) (g : ∀ i, κ i → ι → R) :
    (Matrix.of fun i j => ∑ t ∈ A i, g i t j).det
      = ∑ y ∈ Fintype.piFinset A, (Matrix.of fun i j => g i (y i) j).det := by
  have key := (detRowAlternating (R := R) (n := ι)).toMultilinearMap.map_sum_finset
    (A := A) (g := g)
  have hrow : (fun i => ∑ t ∈ A i, g i t) = fun i j => ∑ t ∈ A i, g i t j := by
    funext i j
    exact Finset.sum_apply j _ _
  rw [hrow] at key
  exact key

/-- **Multilinear expansion of the determinant of a sum.** The determinant of `∑ i, G i` is the
sum, over all choices `f` of a summand `G (f j)` for every column `j`, of the determinant of the
matrix whose column `j` is that of `G (f j)`. -/
theorem det_sum_eq_sum_det {m ι R : Type*} [Fintype m] [DecidableEq m] [CommRing R] [Fintype ι]
    (G : ι → Matrix m m R) :
    (∑ i, G i).det = ∑ f : m → ι, (of fun i j ↦ G (f j) i j).det := by
  -- This is the expansion by rows `Matrix.det_of_sum_rows`, for the transposed matrices.
  have hrows : (∑ i, G i)ᵀ = of fun j l ↦ ∑ i ∈ Finset.univ, G i l j := by
    ext j l
    simp [Matrix.sum_apply]
  rw [← det_transpose, hrows, det_of_sum_rows (fun _ ↦ Finset.univ) fun j i l ↦ G i l j,
    Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← det_transpose]
  exact congrArg det (by ext i j; simp)

/-- **Completing a row with a unit entry to a matrix with unit determinant.** If `f j₀` is a unit
in `R`, then `f` is row `i₀` of a square matrix over `R` with unit determinant. -/
theorem exists_isUnit_det_row_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (i₀ : ι) {f : ι → R} {j₀ : ι} (hj₀ : IsUnit (f j₀)) :
    ∃ A : Matrix ι ι R, IsUnit A.det ∧ A i₀ = f := by
  let M : Matrix ι ι R := (1 : Matrix ι ι R).updateRow j₀ f
  have hsum : (∑ k, f k • (1 : Matrix ι ι R) k) = f := by ext m; simp [Matrix.one_apply]
  have hMdet : M.det = f j₀ := by
    simpa [M, hsum] using det_updateRow_sum (1 : Matrix ι ι R) j₀ f
  refine ⟨M.submatrix (Equiv.swap i₀ j₀) id, ?_, by ext m; simp [M]⟩
  rw [det_permute, hMdet]
  exact ((Int.castRingHom R).isUnit_map (Units.isUnit _)).mul hj₀

/-- For an idempotent matrix `P` commuting with an invertible matrix `g`, the matrix
`P * g + 1 - P`, which acts as `g` on the range of `P` and as the identity on that of `1 - P`, has
invertible determinant. -/
theorem isUnit_det_mul_add_one_sub {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {P g : Matrix n n R} (hP : IsIdempotentElem P) (hg : IsUnit g) (hPg : Commute P g) :
    IsUnit (P * g + 1 - P).det :=
  (isUnit_iff_isUnit_det _).1 (hP.isUnit_mul_add_one_sub hg hPg)

/-- The determinant `det (1 + Q (M - 1))` of the compression of `M` to `Q` is invariant under
conjugation of `M` by an invertible matrix commuting with `Q`. -/
theorem det_one_add_mul_conj_sub_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {Q U : Matrix n n R} (hU : IsUnit U) (hQU : Commute Q U) (M : Matrix n n R) :
    (1 + Q * (U * M * U⁻¹ - 1)).det = (1 + Q * (M - 1)).det := by
  have hUU : U * U⁻¹ = 1 := mul_nonsing_inv U ((isUnit_iff_isUnit_det U).mp hU)
  rw [← det_conj hU (1 + Q * (M - 1))]
  congr 1
  calc 1 + Q * (U * M * U⁻¹ - 1) = U * U⁻¹ + Q * U * M * U⁻¹ - Q * U * U⁻¹ := by
        rw [Matrix.mul_assoc Q U U⁻¹, hUU]
        noncomm_ring
    _ = U * (1 + Q * (M - 1)) * U⁻¹ := by
        rw [hQU.eq]
        noncomm_ring

/-- A matrix congruent to `1` modulo an element of the Jacobson radical is invertible. -/
theorem isUnit_det_one_add_smul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {r : R}
    (hr : r ∈ Ring.jacobson R) (D : Matrix n n R) : IsUnit (1 + r • D).det := by
  refine Ideal.isUnit_of_sub_one_mem_jacobson _ ?_
  rw [det_one_add_smul, add_assoc, add_sub_cancel_left]
  exact (Ring.jacobson R).add_mem (Ideal.mul_mem_left _ _ hr)
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hr 2 two_pos))

/-- Replacing row `k` of the identity matrix by `v` produces determinant `v k`. -/
@[simp]
theorem det_updateRow_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (k : n) (v : n → R) :
    ((1 : Matrix n n R).updateRow k v).det = v k := by
  rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one, one_apply_eq_self]

/-- Replacing the top-left entry by `z` makes the determinant affine in `z`, with the
determinant of the complementary minor as its slope. -/
theorem det_updateRow_zero_update_zero {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (z : R) :
    (A.updateRow 0 (Function.update (A 0) 0 z)).det =
      z * (A.submatrix Fin.succ Fin.succ).det +
        (A.updateRow 0 (Function.update (A 0) 0 0)).det := by
  have hentry (v : R) (j : Fin n) : Function.update (A 0) 0 v j.succ = A 0 j.succ :=
    Function.update_of_ne (Fin.succ_ne_zero j) v (A 0)
  rw [det_succ_row_zero (A.updateRow 0 (Function.update (A 0) 0 z)),
    det_succ_row_zero (A.updateRow 0 (Function.update (A 0) 0 0)),
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [← Fin.succAbove_zero, submatrix_updateRow_succAbove]
  simp only [Fin.succAbove_zero, updateRow_self, Function.update_self, hentry, Fin.val_zero,
    pow_zero, one_mul, zero_mul, zero_add]

/-- A square matrix whose row `i` is `f (x i)` has determinant zero when `x` is not injective: two
equal values of `x` give two equal rows. -/
theorem det_of_comp_eq_zero_of_not_injective {n α R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (f : α → n → R) {x : n → α} (hx : ¬Function.Injective x) :
    det (of fun i j => f (x i) j) = 0 :=
  detRowAlternating.map_eq_zero_of_not_injective _ fun h =>
    hx (Function.Injective.of_comp (f := f) h)

/-- Under the gauge change `A ↦ σ.mapMatrix G * A * G⁻¹`, the determinant becomes
`σ (det G) * det A / det G`. A coefficient endomorphism `σ` suffices, and the identity
also holds for singular `G` with totalized matrix inversion and division.
For the gauge action on q-difference systems, see
[Sauloy, §1.1.2](https://www.numdam.org/item/10.1016/j.ansens.2002.10.001/). -/
theorem det_mapMatrix_mul_mul_nonsing_inv {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A G : Matrix n n K) (σ : K →+* K) :
    (σ.mapMatrix G * A * G⁻¹).det = σ G.det * A.det / G.det := by
  simp only [det_mul, ← σ.map_det, det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]

/-- If a square matrix `Q` satisfies `M * g(Q) = h(Q)` for an invertible matrix `M` and two ring
homomorphisms `g` and `h`, then `h (det Q)` and `g (det Q)` are associated. -/
theorem associated_map_det_of_mul_map_eq {R S κ : Type*} [CommRing R] [CommRing S] [Fintype κ]
    [DecidableEq κ] {g h : R →+* S} {M : Matrix κ κ S} (hM : IsUnit M) {Q : Matrix κ κ R}
    (hQ : M * Q.map g = Q.map h) : Associated (h Q.det) (g Q.det) := by
  rw [h.map_det, g.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← hQ, det_mul]
  exact associated_unit_mul_left _ _ ((isUnit_iff_isUnit_det M).1 hM)

/-- A matrix which becomes invertible under an injective ring homomorphism has a nonzerodivisor as
determinant. -/
theorem det_mem_nonZeroDivisors_of_isUnit_map {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Injective f) {A : Matrix n n R}
    (hA : IsUnit (A.map f)) : A.det ∈ nonZeroDivisors R := by
  refine mem_nonZeroDivisors_of_injective hf ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  exact ((isUnit_iff_isUnit_det _).mp hA).mem_nonZeroDivisors

end Matrix

namespace RingHom

/-- The image of a matrix with unit determinant under a ring homomorphism to a nontrivial
commutative ring has nonzero determinant. -/
theorem det_map_ne_zero_of_isUnit_det {ι R K : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing K] [Nontrivial K] (f : R →+* K) {A : Matrix ι ι R} (hdet : IsUnit A.det) :
    (A.map f).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (hdet.map _).ne_zero

/-- The image of a matrix of determinant one under a ring homomorphism has determinant one. -/
theorem det_map_eq_one {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (f : R →+* S) {A : Matrix ι ι R} (hdet : A.det = 1) : (A.map f).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_one]

end RingHom

namespace Matrix

/-- If every row of a matrix except row `i` is the corresponding row of the identity, its
determinant is its diagonal entry in row `i`. -/
theorem det_eq_apply_of_forall_ne_row_eq_one {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {H : Matrix n n R} {i : n}
    (h : ∀ k ≠ i, H k = (1 : Matrix n n R) k) : H.det = H i i := by
  have hH : H = (1 : Matrix n n R).updateRow i (H i) := by
    ext k j
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk, h k hk]
  calc H.det = ((1 : Matrix n n R).updateRow i (H i)).det := congrArg det hH
    _ = H i i := det_updateRow_one i (H i)

end Matrix
