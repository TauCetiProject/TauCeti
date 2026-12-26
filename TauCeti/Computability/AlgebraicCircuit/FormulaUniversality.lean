/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import TauCeti.Computability.AlgebraicCircuit.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Valiant's universality theorem for algebraic formulas

An algebraic formula `TauCeti.Formula V R` is a binary tree whose leaves are variables `X v` or
constants `C a` and whose internal nodes are additions and multiplications. Its size
`TauCeti.Formula.size` counts all nodes (leaves included), so a formula with `L` leaves has size
`2 * L - 1` (`TauCeti.Formula.size_add_one_eq_two_mul_leaves`), and every formula is computed by
an arithmetic circuit with `φ.size` gates (`TauCeti.Formula.computes_eval`).

Valiant's universality theorem shows that every polynomial computed by a formula `φ` is the
permanent of a matrix of side at most `φ.size + 1` (over every commutative semiring,
`TauCeti.exists_permanent_eq_eval`), and the determinant of a matrix of side at most `φ.size + 2`
(over every commutative ring, `TauCeti.exists_det_eq_eval`), whose entries are variables and
constants (`TauCeti.IsProjEntry`).

By induction on `φ`, we build a strictly upper-triangular algebraic branching program `(m, u, v, U)`
with `m ≤ φ.size` internal vertices, projection-entry weights, and `s`-to-`t` path sum
`u ⬝ᵥ (∑ k < m, U ^ k) *ᵥ v = φ.eval`: leaves use one middle vertex (`s —w→ 0 —1→ t`), `add` takes
parallel block-diagonal union (`m₁ + m₂`), and `mul` takes series composition through a junction
vertex (`m₁ + 1 + m₂`). Identifying `s` with `t` and putting `1` (resp. `-1`) on the internal
diagonal gives a matrix of side `m + 1` whose permanent is `φ.eval` (by column-`1` expansion) and
whose determinant is `(-1) ^ m * φ.eval` (by block triangular factorization via the Neumann series);
when `m` is odd, bordering with an isolated `-1` diagonal entry flips the sign to side `m + 2`.

## Main declarations

* `TauCeti.Formula`, `TauCeti.Formula.eval`, `TauCeti.Formula.size`, `TauCeti.Formula.leaves`:
  algebraic formulas, their polynomial semantics, node counts, and leaf counts.
* `TauCeti.Formula.computes_eval`: every formula of size `s` is computed by a circuit of size `s`.
* `TauCeti.exists_permanent_eq_eval`: universality of the permanent over any commutative semiring.
* `TauCeti.exists_det_eq_eval`: universality of the determinant over any commutative ring.

## References

* P. Bürgisser, *Completeness classes in algebraic complexity theory*, arXiv:2406.06217v1
  (2024), Prop. 2.23, pp. 10–11.
* A. Shpilka and A. Yehudayoff, *Arithmetic circuits: a survey of recent results and open
  questions*, Found. Trends Theor. Comput. Sci. 5 (2010), Thm. 1.4, p. 5.
-/

public section

noncomputable section

open MvPolynomial
open scoped Matrix

namespace TauCeti

universe u v

/-- Arithmetic formulas: variables and constants at the leaves, sums and products at the
inner nodes. -/
inductive Formula (V : Type u) (R : Type v) : Type (max u v) where
  /-- A variable leaf. -/
  | var : V → Formula V R
  /-- A constant leaf. -/
  | const : R → Formula V R
  /-- The sum of two formulas. -/
  | add : Formula V R → Formula V R → Formula V R
  /-- The product of two formulas. -/
  | mul : Formula V R → Formula V R → Formula V R

namespace Formula

variable {V : Type u} {R : Type v}

/-- The polynomial a formula computes. -/
@[expose]
def eval [CommSemiring R] : Formula V R → MvPolynomial V R
  | var v => X v
  | const a => C a
  | add φ ψ => eval φ + eval ψ
  | mul φ ψ => eval φ * eval ψ

/-- The size of a formula: its number of nodes (leaves included). -/
@[expose]
def size : Formula V R → ℕ
  | var _ => 1
  | const _ => 1
  | add φ ψ => size φ + size ψ + 1
  | mul φ ψ => size φ + size ψ + 1

/-- The number of leaves of a formula. -/
@[expose]
def leaves : Formula V R → ℕ
  | var _ => 1
  | const _ => 1
  | add φ ψ => leaves φ + leaves ψ
  | mul φ ψ => leaves φ + leaves ψ

@[simp] theorem eval_var [CommSemiring R] (v : V) : (var v : Formula V R).eval = X v := rfl
@[simp] theorem eval_const [CommSemiring R] (a : R) : (const a : Formula V R).eval = C a := rfl
@[simp] theorem eval_add [CommSemiring R] (φ ψ : Formula V R) :
    (add φ ψ).eval = φ.eval + ψ.eval := rfl
@[simp] theorem eval_mul [CommSemiring R] (φ ψ : Formula V R) :
    (mul φ ψ).eval = φ.eval * ψ.eval := rfl

@[simp] theorem size_var (v : V) : (var v : Formula V R).size = 1 := rfl
@[simp] theorem size_const (a : R) : (const a : Formula V R).size = 1 := rfl
@[simp] theorem size_add (φ ψ : Formula V R) : (add φ ψ).size = φ.size + ψ.size + 1 := rfl
@[simp] theorem size_mul (φ ψ : Formula V R) : (mul φ ψ).size = φ.size + ψ.size + 1 := rfl

@[simp] theorem leaves_var (v : V) : (var v : Formula V R).leaves = 1 := rfl
@[simp] theorem leaves_const (a : R) : (const a : Formula V R).leaves = 1 := rfl
@[simp] theorem leaves_add (φ ψ : Formula V R) : (add φ ψ).leaves = φ.leaves + ψ.leaves := rfl
@[simp] theorem leaves_mul (φ ψ : Formula V R) : (mul φ ψ).leaves = φ.leaves + ψ.leaves := rfl

/-- Every formula has positive size. -/
theorem size_pos (φ : Formula V R) : 0 < φ.size := by
  cases φ <;> simp

/-- Every formula has at least one leaf. -/
theorem leaves_pos (φ : Formula V R) : 0 < φ.leaves := by
  induction φ with
  | var _ | const _ => simp
  | add _ _ ih₁ _ | mul _ _ ih₁ _ => exact Nat.add_pos_left ih₁ _

/-- A binary formula with `L` leaves has size `2 * L - 1`. -/
theorem size_add_one_eq_two_mul_leaves (φ : Formula V R) : φ.size + 1 = 2 * φ.leaves := by
  induction φ with
  | var _ | const _ => simp
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp only [size, leaves]; omega

/-- A formula of size `s` is computed by an arithmetic circuit with `s` gates. -/
theorem computes_eval [CommSemiring R] (φ : Formula V R) : Computes φ.eval φ.size := by
  induction φ with
  | var v => exact computes_X v
  | const a => exact computes_C a
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂

end Formula

private theorem isProjEntry_zero {V : Type u} {R : Type v} [CommSemiring R] :
    IsProjEntry (0 : MvPolynomial V R) := by
  simpa using isProjEntry_C (V := V) (0 : R)

private theorem isProjEntry_one {V : Type u} {R : Type v} [CommSemiring R] :
    IsProjEntry (1 : MvPolynomial V R) := by
  simpa using isProjEntry_C (V := V) (1 : R)

private theorem isProjEntry_neg_one {V : Type u} {R : Type v} [CommRing R] :
    IsProjEntry (-1 : MvPolynomial V R) := by
  simpa using isProjEntry_C (V := V) (-1 : R)

section PermanentHelpers

variable {S : Type*} [CommSemiring S]

private theorem permanent_updateCol_add {n : Type*} [DecidableEq n] [Fintype n]
    (M : Matrix n n S) (j : n) (u w : n → S) :
    (M.updateCol j (u + w)).permanent =
      (M.updateCol j u).permanent + (M.updateCol j w).permanent := by
  simp only [Matrix.permanent, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Matrix.updateCol_self,
    Pi.add_apply, add_mul]
  congr 1 <;> congr 1 <;> refine Finset.prod_congr rfl fun i hi ↦ ?_ <;>
    simp [Finset.ne_of_mem_erase hi]

private theorem permanent_updateRow_add {n : Type*} [DecidableEq n] [Fintype n]
    (M : Matrix n n S) (i : n) (u w : n → S) :
    (M.updateRow i (u + w)).permanent =
      (M.updateRow i u).permanent + (M.updateRow i w).permanent := by
  rw [← Matrix.permanent_transpose, ← Matrix.updateCol_transpose, permanent_updateCol_add,
    Matrix.updateCol_transpose, Matrix.updateCol_transpose, Matrix.permanent_transpose,
    Matrix.permanent_transpose]

private theorem permanent_succ_column_zero {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) S) :
    B.permanent = ∑ j, B j 0 * (B.submatrix j.succAbove Fin.succ).permanent := by
  calc
    B.permanent = ∑ j, B j 0 *
        (B.submatrix (fun i ↦ Equiv.swap 0 j i.succ) Fin.succ).permanent := by
      simp only [Matrix.permanent, Finset.univ_perm_fin_succ, Finset.sum_map,
        Function.Embedding.coeFn_mk, Fintype.sum_prod_type, Fin.prod_univ_succ,
        Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
        Finset.mul_sum, Matrix.submatrix_apply]
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (B j 0 * ·) ?_
      refine Fin.cases (by simp) (fun i ↦ ?_) j
      simpa only [Matrix.submatrix_submatrix, Function.comp_def, Fin.succAbove_cycleRange,
        id_eq] using Matrix.permanent_permute_cols i.cycleRange
          (B.submatrix i.succ.succAbove Fin.succ)

private theorem permanent_succ_row_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) S) :
    A.permanent = ∑ j, A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose, permanent_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [← Matrix.permanent_transpose]; rfl

private theorem permanent_succ_column {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (k : Fin (n + 1)) :
    A.permanent = ∑ j, A j k * (A.submatrix j.succAbove k.succAbove).permanent := by
  rw [← Matrix.permanent_permute_rows k.cycleRange.symm A, permanent_succ_column_zero]
  simp only [Matrix.submatrix_apply, id_eq, Fin.cycleRange_symm_zero, Matrix.submatrix_submatrix,
    Function.comp_def, Fin.cycleRange_symm_succ]

private theorem permanent_of_isUpperTriangular :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) S}, A.IsUpperTriangular →
      A.permanent = ∏ i, A i i
  | 0, _, _ => by simp [Matrix.permanent_isEmpty]
  | n + 1, A, hA => by
    rw [permanent_succ_column_zero, Fin.sum_univ_succ, Fin.prod_univ_succ]
    have hzero : ∀ i : Fin n, A i.succ 0 = 0 := fun i ↦ hA (Fin.succ_pos i)
    simp only [hzero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
    exact congrArg (A 0 0 * ·) (permanent_of_isUpperTriangular fun i j hij ↦
      hA (Fin.succ_lt_succ_iff.mpr hij))

private theorem permanent_fin_two (A : Matrix (Fin 2) (Fin 2) S) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [permanent_succ_row_zero, Fin.sum_univ_two]
  simp [Matrix.permanent_unique]

end PermanentHelpers

section NeumannSeries

variable {S : Type*} [CommSemiring S]

/-- Finite Neumann series `∑ k < m, U ^ k` of a strictly upper-triangular matrix `U`. -/
private def neumann {m : ℕ} (U : Matrix (Fin m) (Fin m) S) : Matrix (Fin m) (Fin m) S :=
  ∑ k ∈ Finset.range m, U ^ k

private theorem strictlyUpperTriangular_pow_apply_eq_zero {m : ℕ} {U : Matrix (Fin m) (Fin m) S}
    (hU : U.IsStrictlyUpperTriangular) :
    ∀ k (i j : Fin m), j.val < i.val + k → (U ^ k) i j = 0
  | 0, i, j, hij => by
    rw [pow_zero]; exact Matrix.one_apply_ne fun h ↦ by subst h; omega
  | k + 1, i, j, hij => by
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r ≤ i
    · rw [hU hr, zero_mul]
    · have : i.val < r.val := Nat.lt_of_not_ge hr
      rw [strictlyUpperTriangular_pow_apply_eq_zero hU k r j (by omega), mul_zero]

private theorem strictlyUpperTriangular_pow_self {m : ℕ} {U : Matrix (Fin m) (Fin m) S}
    (hU : U.IsStrictlyUpperTriangular) : U ^ m = 0 :=
  Matrix.ext fun i j ↦ strictlyUpperTriangular_pow_apply_eq_zero hU m i j (by omega)

private theorem neumann_eq_one_add_sum_succ {m : ℕ} {U : Matrix (Fin m) (Fin m) S}
    (hU : U.IsStrictlyUpperTriangular) : neumann U = 1 + ∑ k ∈ Finset.range m, U ^ (k + 1) := by
  calc
    neumann U = (∑ k ∈ Finset.range m, U ^ k) + U ^ m := by
      rw [neumann, strictlyUpperTriangular_pow_self hU, add_zero]
    _ = ∑ k ∈ Finset.range (m + 1), U ^ k := (Finset.sum_range_succ _ m).symm
    _ = (∑ k ∈ Finset.range m, U ^ (k + 1)) + U ^ 0 := Finset.sum_range_succ' _ m
    _ = 1 + ∑ k ∈ Finset.range m, U ^ (k + 1) := by rw [pow_zero, add_comm]

private theorem neumann_eq_one_add_mul {m : ℕ} {U : Matrix (Fin m) (Fin m) S}
    (hU : U.IsStrictlyUpperTriangular) : neumann U = 1 + U * neumann U := by
  conv_lhs => rw [neumann_eq_one_add_sum_succ hU]
  rw [neumann, Finset.mul_sum]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ pow_succ' U k)

private theorem neumann_eq_one_add_mul_right {m : ℕ} {U : Matrix (Fin m) (Fin m) S}
    (hU : U.IsStrictlyUpperTriangular) : neumann U = 1 + neumann U * U := by
  conv_lhs => rw [neumann_eq_one_add_sum_succ hU]
  rw [neumann, Finset.sum_mul]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ pow_succ U k)

private theorem neumann_mulVec_eq {m : ℕ} {U : Matrix (Fin m) (Fin m) S}
    (hU : U.IsStrictlyUpperTriangular) (v : Fin m → S) :
    neumann U *ᵥ v = v + U *ᵥ (neumann U *ᵥ v) := by
  conv_lhs => rw [neumann_eq_one_add_mul hU]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

/-- Uniqueness of fixed points of `x ↦ v + U *ᵥ x` when `U` is strictly upper triangular. -/
private theorem eq_neumann_mulVec {m : ℕ} {U : Matrix (Fin m) (Fin m) S}
    (hU : U.IsStrictlyUpperTriangular) {v x : Fin m → S} (hx : x = v + U *ᵥ x) :
    x = neumann U *ᵥ v := by
  have hiter : ∀ r, x = (∑ k ∈ Finset.range r, U ^ k) *ᵥ v + (U ^ r) *ᵥ x := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Matrix.add_mulVec, add_assoc]
      refine ih.trans (congrArg _ ?_)
      conv_lhs => rw [hx]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, pow_succ]
  simpa [neumann, strictlyUpperTriangular_pow_self hU] using hiter m

private theorem dotProduct_neumann_mulVec_succ {m : ℕ} (u v : Fin (m + 1) → S)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) S) (hU : U.IsStrictlyUpperTriangular) :
    u ⬝ᵥ (neumann U *ᵥ v) =
      u 0 * (v 0 + (fun j : Fin m ↦ U 0 j.succ) ⬝ᵥ
          (neumann (U.submatrix Fin.succ Fin.succ) *ᵥ (v ∘ Fin.succ))) +
        (u ∘ Fin.succ) ⬝ᵥ (neumann (U.submatrix Fin.succ Fin.succ) *ᵥ (v ∘ Fin.succ)) := by
  let U' := U.submatrix Fin.succ Fin.succ
  let v' := v ∘ Fin.succ
  let w : Fin m → S := fun j ↦ U 0 j.succ
  have hU' : U'.IsStrictlyUpperTriangular := fun i j hij ↦ hU (Fin.succ_le_succ_iff.mpr hij)
  let x' := neumann U' *ᵥ v'
  let x : Fin (m + 1) → S := Fin.cons (v 0 + w ⬝ᵥ x') x'
  have hx : x = v + U *ᵥ x := by
    funext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [x, w, Fin.cons_zero, Pi.add_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, hU (le_refl 0), zero_mul, zero_add, Fin.cons_succ]
    · have hcol0 : U i'.succ 0 = 0 := hU (Fin.zero_le _)
      have hstep := congrFun (neumann_mulVec_eq hU' v') i'
      change (neumann U' *ᵥ v') i' = v i'.succ + (U *ᵥ x) i'.succ
      rw [hstep, Pi.add_apply]
      congr 1
      simp only [U', x', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fin.sum_univ_succ,
        hcol0, zero_mul, zero_add, x, Fin.cons_succ]
  rw [← eq_neumann_mulVec hU hx, dotProduct, Fin.sum_univ_succ]
  simp [x, x', U', v', w, dotProduct]

end NeumannSeries

section ABPMatrix

/-- The `(m + 1) × (m + 1)` matrix obtained by identifying source `s` and sink `t` as index `0`
and placing diagonal entry `d` on the internal vertices `1, ..., m`. -/
private def abpMatrix {S : Type*} [Zero S] {m : ℕ} (u v : Fin m → S)
    (U : Matrix (Fin m) (Fin m) S) (d : S) : Matrix (Fin (m + 1)) (Fin (m + 1)) S :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 0 u j)
      (fun i' ↦ Fin.cases (v i') (fun j' ↦ if i' = j' then d else U i' j') j) i

private theorem abpMatrix_zero_zero {S : Type*} [Zero S] {m : ℕ} (u v : Fin m → S)
    (U : Matrix (Fin m) (Fin m) S) (d : S) : abpMatrix u v U d 0 0 = 0 := rfl

private theorem abpMatrix_zero_succ {S : Type*} [Zero S] {m : ℕ} (u v : Fin m → S)
    (U : Matrix (Fin m) (Fin m) S) (d : S) (j : Fin m) : abpMatrix u v U d 0 j.succ = u j := rfl

private theorem abpMatrix_succ_zero {S : Type*} [Zero S] {m : ℕ} (u v : Fin m → S)
    (U : Matrix (Fin m) (Fin m) S) (d : S) (i : Fin m) : abpMatrix u v U d i.succ 0 = v i := rfl

private theorem abpMatrix_succ_succ {S : Type*} [Zero S] {m : ℕ} (u v : Fin m → S)
    (U : Matrix (Fin m) (Fin m) S) (d : S) (i j : Fin m) :
    abpMatrix u v U d i.succ j.succ = if i = j then d else U i j := rfl

private theorem abpMatrix_isProjEntry {V : Type u} {R : Type v} [CommSemiring R] {m : ℕ}
    {u v : Fin m → MvPolynomial V R} {U : Matrix (Fin m) (Fin m) (MvPolynomial V R)}
    {d : MvPolynomial V R} (hu : ∀ i, IsProjEntry (u i)) (hv : ∀ i, IsProjEntry (v i))
    (hU : ∀ i j, IsProjEntry (U i j)) (hd : IsProjEntry d) :
    ∀ i j, IsProjEntry (abpMatrix u v U d i j) := by
  intro i j
  refine Fin.cases (Fin.cases isProjEntry_zero hu j) (fun i' ↦ Fin.cases (hv i') (fun j' ↦ ?_) j) i
  simp only [abpMatrix_succ_succ]
  split_ifs
  · exact hd
  · exact hU i' j'

private theorem succAbove_one_zero {m : ℕ} : ((0 : Fin (m + 1)).succ).succAbove 0 = 0 :=
  Fin.succAbove_of_castSucc_lt _ _ (by simp)

private theorem succAbove_one_succ {m : ℕ} (k : Fin m) :
    ((0 : Fin (m + 1)).succ).succAbove k.succ = k.succ.succ := by
  rw [Fin.succ_succAbove_succ, Fin.succAbove_zero]

private theorem abpMatrix_submatrix_rowZero_colOne {S : Type*} [CommSemiring S] {m : ℕ}
    (u v : Fin (m + 1) → S) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) S) :
    (abpMatrix u v U 1).submatrix Fin.succ ((0 : Fin (m + 1)).succ).succAbove =
      (abpMatrix (fun j : Fin m ↦ U 0 j.succ) (v ∘ Fin.succ)
        (U.submatrix Fin.succ Fin.succ) 1).updateRow 0
        (Fin.cons (v 0) fun j : Fin m ↦ U 0 j.succ) := by
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j) (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
  · simp only [Matrix.submatrix_apply, succAbove_one_zero, Matrix.updateRow_self,
      Fin.cons_zero, abpMatrix_succ_zero]
  · simp only [Matrix.submatrix_apply, succAbove_one_succ, Matrix.updateRow_self,
      Fin.cons_succ, abpMatrix_succ_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
  · simp only [Matrix.submatrix_apply, succAbove_one_zero,
      Matrix.updateRow_ne (Fin.succ_ne_zero _), abpMatrix_succ_zero, Function.comp_apply]
  · simp only [Matrix.submatrix_apply, succAbove_one_succ,
      Matrix.updateRow_ne (Fin.succ_ne_zero _), abpMatrix_succ_succ, Fin.succ_inj]

private theorem abpMatrix_submatrix_colOne {S : Type*} [CommSemiring S] {m : ℕ}
    (u v : Fin (m + 1) → S) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) S) :
    (abpMatrix u v U 1).submatrix ((0 : Fin (m + 1)).succ).succAbove
        ((0 : Fin (m + 1)).succ).succAbove =
      abpMatrix (u ∘ Fin.succ) (v ∘ Fin.succ) (U.submatrix Fin.succ Fin.succ) 1 := by
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j) (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
  · simp only [Matrix.submatrix_apply, succAbove_one_zero, abpMatrix_zero_zero]
  · simp only [Matrix.submatrix_apply, succAbove_one_zero, succAbove_one_succ,
      abpMatrix_zero_succ, Function.comp_apply]
  · simp only [Matrix.submatrix_apply, succAbove_one_zero, succAbove_one_succ,
      abpMatrix_succ_zero, Function.comp_apply]
  · simp only [Matrix.submatrix_apply, succAbove_one_succ, abpMatrix_succ_succ, Fin.succ_inj]

private theorem permanent_abpMatrix_update_zero {S : Type*} [CommSemiring S] {m : ℕ}
    (a : S) (w v : Fin m → S) (U : Matrix (Fin m) (Fin m) S)
    (hU : U.IsStrictlyUpperTriangular) :
    ((abpMatrix w v U 1).updateRow 0 (Fin.cons a w)).permanent =
      a + (abpMatrix w v U 1).permanent := by
  let r₀ : Fin (m + 1) → S := Fin.cons a (0 : Fin m → S)
  let r₁ : Fin (m + 1) → S := Fin.cons 0 w
  have hrow : Fin.cons a w = r₀ + r₁ := by
    funext j; refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp [r₀, r₁]
  have hkeep : (abpMatrix w v U 1).updateRow 0 r₁ = abpMatrix w v U 1 := by
    ext i j
    refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j) (fun i' ↦ ?_) i <;>
      simp [r₁, abpMatrix_zero_zero, abpMatrix_zero_succ]
  rw [hrow, permanent_updateRow_add, hkeep]
  congr 1
  rw [permanent_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∀ j : Fin m, ((abpMatrix w v U 1).updateRow 0 r₀) 0 j.succ = 0 := fun j ↦ by
    simp [r₀]
  simp only [hrest, zero_mul, Finset.sum_const_zero, add_zero, Matrix.updateRow_self,
    r₀, Fin.cons_zero, Fin.succAbove_zero]
  have htri : (((abpMatrix w v U 1).updateRow 0 (Fin.cons a 0)).submatrix
      Fin.succ Fin.succ).IsUpperTriangular := by
    intro i j (hij : j < i)
    simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero _),
      abpMatrix_succ_succ, hij.ne', ↓reduceIte]
    exact hU hij.le
  rw [permanent_of_isUpperTriangular htri]
  simp [abpMatrix_succ_succ]

/-- The permanent of `abpMatrix u v U 1` equals the `s`-to-`t` path sum `u ⬝ᵥ (neumann U *ᵥ v)`. -/
private theorem permanent_abpMatrix {S : Type*} [CommSemiring S] :
    ∀ {m : ℕ} (u v : Fin m → S) (U : Matrix (Fin m) (Fin m) S),
      U.IsStrictlyUpperTriangular →
      (abpMatrix u v U 1).permanent = u ⬝ᵥ (neumann U *ᵥ v)
  | 0, u, v, _, _ => by simp [abpMatrix, Matrix.permanent_unique, dotProduct]
  | m + 1, u, v, U, hU => by
    let u' := u ∘ Fin.succ
    let v' := v ∘ Fin.succ
    let w : Fin m → S := fun j ↦ U 0 j.succ
    let U' := U.submatrix Fin.succ Fin.succ
    have hU' : U'.IsStrictlyUpperTriangular := fun i j hij ↦ hU (Fin.succ_le_succ_iff.mpr hij)
    have hcol : ∀ k : Fin m, abpMatrix u v U 1 k.succ.succ (0 : Fin (m + 1)).succ = 0 :=
      fun k ↦ by
        simp only [abpMatrix_succ_succ, Fin.succ_ne_zero, ↓reduceIte]
        exact hU (Fin.zero_le k.succ)
    rw [permanent_succ_column (abpMatrix u v U 1) (0 : Fin (m + 1)).succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [hcol, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero,
      abpMatrix_submatrix_rowZero_colOne, abpMatrix_submatrix_colOne]
    have hM0 : abpMatrix u v U 1 0 (0 : Fin (m + 1)).succ = u 0 := rfl
    have hM1 : abpMatrix u v U 1 (0 : Fin (m + 1)).succ (0 : Fin (m + 1)).succ = 1 := by
      simp only [abpMatrix_succ_succ, ↓reduceIte]
    rw [hM0, hM1, one_mul, permanent_abpMatrix_update_zero (v 0) w v' U' hU',
      permanent_abpMatrix w v' U' hU', permanent_abpMatrix u' v' U' hU',
      dotProduct_neumann_mulVec_succ u v U hU]

private def unitSumFinEquiv (m : ℕ) : Unit ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv x := by cases x <;> simp
  right_inv i := by refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp

private theorem abpMatrix_submatrix_unitSumFinEquiv {S : Type*} [CommRing S] {m : ℕ}
    (u v : Fin m → S) (U : Matrix (Fin m) (Fin m) S) (hU : U.IsStrictlyUpperTriangular) :
    (abpMatrix u v U (-1)).submatrix (unitSumFinEquiv m) (unitSumFinEquiv m) =
      Matrix.fromBlocks 0 (Matrix.of fun (_ : Unit) j ↦ u j)
        (Matrix.of fun i (_ : Unit) ↦ v i) (-1 + U) := by
  ext i j
  cases i with
  | inl _ => cases j <;> simp [unitSumFinEquiv, abpMatrix]
  | inr i' =>
    cases j with
    | inl _ => simp [unitSumFinEquiv, abpMatrix]
    | inr j' =>
      simp only [Matrix.submatrix_apply, unitSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
        abpMatrix, Matrix.of_apply, Fin.cases_succ, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
        Matrix.neg_apply, Matrix.one_apply]
      split_ifs with h
      · subst h; simp [hU (le_refl i')]
      · simp

/-- Over a commutative ring, the determinant of `abpMatrix u v U (-1)` equals
`(-1) ^ m * (u ⬝ᵥ (neumann U *ᵥ v))`. -/
private theorem det_abpMatrix {S : Type*} [CommRing S] {m : ℕ}
    (u v : Fin m → S) (U : Matrix (Fin m) (Fin m) S) (hU : U.IsStrictlyUpperTriangular) :
    (abpMatrix u v U (-1)).det = (-1) ^ m * (u ⬝ᵥ (neumann U *ᵥ v)) := by
  let Rrow : Matrix Unit (Fin m) S := Matrix.of fun _ j ↦ u j
  let Ccol : Matrix (Fin m) Unit S := Matrix.of fun i _ ↦ v i
  let D : Matrix (Fin m) (Fin m) S := -1 + U
  let Mblk : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) S := Matrix.fromBlocks 0 Rrow Ccol D
  let B : Matrix Unit (Fin m) S := Matrix.of fun _ j ↦ (u ᵥ* neumann U) j
  let L : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) S := Matrix.fromBlocks 1 B 0 1
  have hND : neumann U * D = -1 := by
    have h1 := neumann_eq_one_add_mul_right hU
    calc
      neumann U * D = -neumann U + neumann U * U := by rw [mul_add, mul_neg, mul_one]
      _ = -(1 + neumann U * U) + neumann U * U := by rw [← h1]
      _ = -1 := by abel
  have hBD : Rrow + B * D = 0 := by
    ext _ j
    have hmul : (B * D) () j = (u ᵥ* (neumann U * D)) j := by
      simp only [B, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMul, dotProduct, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    simp [Rrow, hmul, hND, Matrix.vecMul_neg, Matrix.vecMul_one]
  have hBC : B * Ccol = Matrix.of fun _ _ ↦ u ⬝ᵥ (neumann U *ᵥ v) := by
    ext _ _; rw [Matrix.mul_apply, Matrix.of_apply]
    exact (Matrix.dotProduct_mulVec u (neumann U) v).symm
  have hdetD : D.det = (-1 : S) ^ m := by
    rw [Matrix.det_of_isUpperTriangular fun i j (hij : j < i) ↦ by
      simp [D, Matrix.one_apply_ne hij.ne', hU hij.le]]
    simp [D, hU (le_refl _)]
  have hdetM : (abpMatrix u v U (-1)).det = Mblk.det := by
    dsimp only [Mblk, Rrow, Ccol, D]
    rw [← abpMatrix_submatrix_unitSumFinEquiv u v U hU, Matrix.det_submatrix_equiv_self]
  calc
    (abpMatrix u v U (-1)).det = L.det * Mblk.det := by simp [L, hdetM]
    _ = (L * Mblk).det := (Matrix.det_mul L Mblk).symm
    _ = (B * Ccol).det * D.det := by
      simp [L, Mblk, Matrix.fromBlocks_multiply, hBD, Matrix.det_fromBlocks_zero₁₂]
    _ = (-1) ^ m * (u ⬝ᵥ (neumann U *ᵥ v)) := by
      rw [hBC, Matrix.det_unique, hdetD, mul_comm]; rfl

/-- Bordering an `n × n` matrix with a single isolated `-1` diagonal entry negates its
determinant. -/
private def negOneBorder {S : Type*} [CommRing S] {n : ℕ} (M : Matrix (Fin n) (Fin n) S) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (-1) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (M i') j) i

private theorem det_negOneBorder {S : Type*} [CommRing S] {n : ℕ} (M : Matrix (Fin n) (Fin n) S) :
    (negOneBorder M).det = -M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∀ j : Fin n, negOneBorder M 0 j.succ = 0 := fun _ ↦ rfl
  have hsub : (negOneBorder M).submatrix Fin.succ Fin.succ = M := Matrix.ext fun _ _ ↦ rfl
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hsub, hrest, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero]
  simp [negOneBorder]

private theorem negOneBorder_isProjEntry {V : Type u} {R : Type v} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (MvPolynomial V R)} (hM : ∀ i j, IsProjEntry (M i j)) :
    ∀ i j, IsProjEntry (negOneBorder M i j) := fun i j ↦
  Fin.cases (Fin.cases isProjEntry_neg_one (fun _ ↦ isProjEntry_zero) j)
    (fun i' ↦ Fin.cases isProjEntry_zero (hM i') j) i

end ABPMatrix

section ABPConstruction

variable {V : Type u} {R : Type v} [CommSemiring R]

/-- A strictly upper-triangular algebraic branching program with `size` internal vertices, all of
whose edge weights are variables or constants. -/
private structure ABP (V : Type u) (R : Type v) [CommSemiring R] where
  size : ℕ
  src : Fin size → MvPolynomial V R
  sink : Fin size → MvPolynomial V R
  edge : Matrix (Fin size) (Fin size) (MvPolynomial V R)
  edge_strictUpper : edge.IsStrictlyUpperTriangular
  src_proj : ∀ i, IsProjEntry (src i)
  sink_proj : ∀ i, IsProjEntry (sink i)
  edge_proj : ∀ i j, IsProjEntry (edge i j)

private def ABP.eval (G : ABP V R) : MvPolynomial V R :=
  G.src ⬝ᵥ (neumann G.edge *ᵥ G.sink)

private def ABP.leaf (w : MvPolynomial V R) (hw : IsProjEntry w) : ABP V R where
  size := 1
  src _ := w
  sink _ := 1
  edge := 0
  edge_strictUpper := Matrix.StrictBlockTriangular.zero
  src_proj _ := hw
  sink_proj _ := isProjEntry_one
  edge_proj _ _ := isProjEntry_zero

private theorem ABP.eval_leaf (w : MvPolynomial V R) (hw : IsProjEntry w) :
    (ABP.leaf w hw).eval = w := by
  rw [ABP.eval, ABP.leaf, neumann, Finset.range_one, Finset.sum_singleton, pow_zero,
    Matrix.one_mulVec]
  simp [dotProduct]

private def parallelEdge {m₁ m₂ : ℕ} (U₁ : Matrix (Fin m₁) (Fin m₁) (MvPolynomial V R))
    (U₂ : Matrix (Fin m₂) (Fin m₂) (MvPolynomial V R)) :
    Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) (MvPolynomial V R) :=
  Matrix.of fun i j ↦
    Fin.addCases (fun i₁ ↦ Fin.addCases (U₁ i₁) (fun _ ↦ 0) j)
      (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (U₂ i₂) j) i

private def ABP.parallel (G₁ G₂ : ABP V R) : ABP V R where
  size := G₁.size + G₂.size
  src := Fin.append G₁.src G₂.src
  sink := Fin.append G₁.sink G₂.sink
  edge := parallelEdge G₁.edge G₂.edge
  edge_strictUpper := by
    intro i j (hij : j ≤ i)
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simpa [parallelEdge] using G₁.edge_strictUpper (by
        simp only [id_eq, Fin.le_def, Fin.val_castAdd] at hij ⊢; omega)
    · simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at hij; omega
    · simp [parallelEdge]
    · simpa [parallelEdge] using G₂.edge_strictUpper (by
        simp only [id_eq, Fin.le_def, Fin.val_natAdd] at hij ⊢; omega)
  src_proj i := Fin.addCases (fun i₁ ↦ by simpa using G₁.src_proj i₁)
    (fun i₂ ↦ by simpa using G₂.src_proj i₂) i
  sink_proj i := Fin.addCases (fun i₁ ↦ by simpa using G₁.sink_proj i₁)
    (fun i₂ ↦ by simpa using G₂.sink_proj i₂) i
  edge_proj i j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [parallelEdge, G₁.edge_proj, G₂.edge_proj, isProjEntry_zero]

private theorem ABP.eval_parallel (G₁ G₂ : ABP V R) :
    (G₁.parallel G₂).eval = G₁.eval + G₂.eval := by
  let x₁ := neumann G₁.edge *ᵥ G₁.sink
  let x₂ := neumann G₂.edge *ᵥ G₂.sink
  let x : Fin (G₁.size + G₂.size) → MvPolynomial V R := Fin.append x₁ x₂
  have hx : x = Fin.append G₁.sink G₂.sink + parallelEdge G₁.edge G₂.edge *ᵥ x := by
    funext i
    induction i using Fin.addCases with
    | left i₁ =>
      have h1 := congrFun (neumann_mulVec_eq G₁.edge_strictUpper G₁.sink) i₁
      simp only [x, Pi.add_apply, Fin.append_left]
      rw [show x₁ i₁ = G₁.sink i₁ + (G₁.edge *ᵥ x₁) i₁ from h1]
      congr 1; simp [parallelEdge, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    | right i₂ =>
      have h2 := congrFun (neumann_mulVec_eq G₂.edge_strictUpper G₂.sink) i₂
      simp only [x, Pi.add_apply, Fin.append_right]
      rw [show x₂ i₂ = G₂.sink i₂ + (G₂.edge *ᵥ x₂) i₂ from h2]
      congr 1; simp [parallelEdge, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  have hU : (parallelEdge G₁.edge G₂.edge).IsStrictlyUpperTriangular :=
    (G₁.parallel G₂).edge_strictUpper
  change Fin.append G₁.src G₂.src ⬝ᵥ
    (neumann (parallelEdge G₁.edge G₂.edge) *ᵥ Fin.append G₁.sink G₂.sink) = G₁.eval + G₂.eval
  rw [← eq_neumann_mulVec hU hx, dotProduct, Fin.sum_univ_add]
  simp [ABP.eval, x, x₁, x₂, dotProduct]

private def seriesEdge {m₁ m₂ : ℕ} (v₁ : Fin m₁ → MvPolynomial V R)
    (U₁ : Matrix (Fin m₁) (Fin m₁) (MvPolynomial V R))
    (u₂ : Fin m₂ → MvPolynomial V R)
    (U₂ : Matrix (Fin m₂) (Fin m₂) (MvPolynomial V R)) :
    Matrix (Fin (m₁ + (m₂ + 1))) (Fin (m₁ + (m₂ + 1))) (MvPolynomial V R) :=
  Matrix.of fun i j ↦
    Fin.addCases
      (fun i₁ ↦ Fin.addCases (U₁ i₁) (Fin.cases (v₁ i₁) (fun _ ↦ 0)) j)
      (Fin.cases
        (Fin.addCases (fun _ ↦ 0) (Fin.cases 0 u₂) j)
        (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (Fin.cases 0 (U₂ i₂)) j))
      i

private theorem seriesEdge_strictUpper (G₁ G₂ : ABP V R) :
    (seriesEdge G₁.sink G₁.edge G₂.src G₂.edge).IsStrictlyUpperTriangular := by
  intro i j (hij : j ≤ i)
  induction i using Fin.addCases with
  | left i₁ =>
    induction j using Fin.addCases with
    | left j₁ =>
      simpa [seriesEdge] using G₁.edge_strictUpper (by
        simp only [id_eq, Fin.le_def, Fin.val_castAdd] at hij ⊢; omega)
    | right _ => simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at hij; omega
  | right i₂ =>
    induction j using Fin.addCases with
    | left _ => induction i₂ using Fin.cases <;> simp [seriesEdge]
    | right j₂ =>
      induction i₂ using Fin.cases with
      | zero =>
        induction j₂ using Fin.cases with
        | zero => simp [seriesEdge]
        | succ _ =>
          simp only [Fin.le_def, Fin.val_natAdd, Fin.val_zero, Fin.val_succ] at hij; omega
      | succ i₂' =>
        induction j₂ using Fin.cases with
        | zero => simp [seriesEdge]
        | succ j₂' =>
          simpa [seriesEdge] using G₂.edge_strictUpper (by
            simp only [id_eq, Fin.le_def, Fin.val_natAdd, Fin.val_succ] at hij ⊢; omega)

private theorem seriesEdge_isProjEntry (G₁ G₂ : ABP V R) :
    ∀ i j, IsProjEntry (seriesEdge G₁.sink G₁.edge G₂.src G₂.edge i j) := by
  intro i j
  induction i using Fin.addCases with
  | left i₁ =>
    induction j using Fin.addCases with
    | left j₁ => simpa [seriesEdge] using G₁.edge_proj i₁ j₁
    | right j₂ =>
      induction j₂ using Fin.cases <;> simp [seriesEdge, G₁.sink_proj, isProjEntry_zero]
  | right i₂ =>
    induction i₂ using Fin.cases with
    | zero =>
      induction j using Fin.addCases with
      | left _ => simp [seriesEdge, isProjEntry_zero]
      | right j₂ =>
        induction j₂ using Fin.cases <;> simp [seriesEdge, G₂.src_proj, isProjEntry_zero]
    | succ i₂' =>
      induction j using Fin.addCases with
      | left _ => simp [seriesEdge, isProjEntry_zero]
      | right j₂ =>
        induction j₂ using Fin.cases <;> simp [seriesEdge, G₂.edge_proj, isProjEntry_zero]

private def ABP.series (G₁ G₂ : ABP V R) : ABP V R where
  size := G₁.size + (G₂.size + 1)
  src := Fin.append G₁.src 0
  sink := Fin.append 0 (Fin.cons 0 G₂.sink)
  edge := seriesEdge G₁.sink G₁.edge G₂.src G₂.edge
  edge_strictUpper := seriesEdge_strictUpper G₁ G₂
  src_proj i := Fin.addCases (fun i₁ ↦ by simpa using G₁.src_proj i₁)
    (fun _ ↦ by simpa using isProjEntry_zero (V := V) (R := R)) i
  sink_proj i := Fin.addCases (fun _ ↦ by simpa using isProjEntry_zero (V := V) (R := R))
    (Fin.cases (by simpa using isProjEntry_zero (V := V) (R := R))
      (fun i₂ ↦ by simpa using G₂.sink_proj i₂)) i
  edge_proj := seriesEdge_isProjEntry G₁ G₂

private theorem ABP.eval_series (G₁ G₂ : ABP V R) :
    (G₁.series G₂).eval = G₁.eval * G₂.eval := by
  let x₁ := neumann G₁.edge *ᵥ G₁.sink
  let x₂ := neumann G₂.edge *ᵥ G₂.sink
  let p₂ := G₂.eval
  let x : Fin (G₁.size + (G₂.size + 1)) → MvPolynomial V R :=
    Fin.append (p₂ • x₁) (Fin.cons p₂ x₂)
  have hx : x = Fin.append 0 (Fin.cons 0 G₂.sink) +
      seriesEdge G₁.sink G₁.edge G₂.src G₂.edge *ᵥ x := by
    funext i
    induction i using Fin.addCases with
    | left i₁ =>
      have h1 := congrFun (neumann_mulVec_eq G₁.edge_strictUpper G₁.sink) i₁
      simp only [x, seriesEdge, Pi.add_apply, Fin.append_left, Pi.zero_apply, zero_add,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_succ,
        Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Fin.cases_zero, Fin.cases_succ,
        Fin.append_right, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero]
      rw [show x₁ i₁ = G₁.sink i₁ + ∑ j, G₁.edge i₁ j * x₁ j from h1, mul_add, add_comm,
        mul_comm p₂ (G₁.sink i₁), Finset.mul_sum]
      exact congrArg (· + G₁.sink i₁ * p₂) (Finset.sum_congr rfl fun j _ ↦ by ring)
    | right i₂ =>
      induction i₂ using Fin.cases with
      | zero =>
        simp [x, seriesEdge, x₂, p₂, ABP.eval, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
          Fin.sum_univ_succ]
      | succ i₂' =>
        have h2 := congrFun (neumann_mulVec_eq G₂.edge_strictUpper G₂.sink) i₂'
        simp only [x, Pi.add_apply, Fin.append_right, Fin.cons_succ]
        rw [show x₂ i₂' = G₂.sink i₂' + (G₂.edge *ᵥ x₂) i₂' from h2]
        congr 1; simp [seriesEdge, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_succ]
  change Fin.append G₁.src 0 ⬝ᵥ
    (neumann (seriesEdge G₁.sink G₁.edge G₂.src G₂.edge) *ᵥ Fin.append 0 (Fin.cons 0 G₂.sink)) =
    G₁.eval * G₂.eval
  rw [← eq_neumann_mulVec (seriesEdge_strictUpper G₁ G₂) hx, dotProduct, Fin.sum_univ_add]
  simp only [x, x₁, p₂, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul, ABP.eval, dotProduct]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private def Formula.toABP : Formula V R → ABP V R
  | .var v => ABP.leaf (X v) (isProjEntry_X v)
  | .const a => ABP.leaf (C a) (isProjEntry_C a)
  | .add φ ψ => φ.toABP.parallel ψ.toABP
  | .mul φ ψ => φ.toABP.series ψ.toABP

private theorem Formula.toABP_eval (φ : Formula V R) : φ.toABP.eval = φ.eval := by
  induction φ with
  | var v => exact ABP.eval_leaf (X v) (isProjEntry_X v)
  | const a => exact ABP.eval_leaf (C a) (isProjEntry_C a)
  | add _ _ ih₁ ih₂ => rw [Formula.toABP, ABP.eval_parallel, ih₁, ih₂, Formula.eval_add]
  | mul _ _ ih₁ ih₂ => rw [Formula.toABP, ABP.eval_series, ih₁, ih₂, Formula.eval_mul]

private theorem Formula.toABP_size_le (φ : Formula V R) : φ.toABP.size ≤ φ.size := by
  induction φ with
  | var _ | const _ => simp [Formula.toABP, ABP.leaf]
  | add _ _ ih₁ ih₂ => simp only [Formula.toABP, ABP.parallel, Formula.size_add]; omega
  | mul _ _ ih₁ ih₂ => simp only [Formula.toABP, ABP.series, Formula.size_mul]; omega

end ABPConstruction

section Universality

variable {V : Type u}

/-- **Valiant's universality theorem (permanent)**: over every commutative semiring, a formula `φ`
computes the permanent of a square matrix of side at most `φ.size + 1` whose entries are variables
and constants. -/
theorem exists_permanent_eq_eval {R : Type v} [CommSemiring R] (φ : Formula V R) :
    ∃ n ≤ φ.size + 1, ∃ M : Matrix (Fin n) (Fin n) (MvPolynomial V R),
      (∀ i j, IsProjEntry (M i j)) ∧ M.permanent = φ.eval := by
  let G := φ.toABP
  refine ⟨G.size + 1, Nat.add_le_add_right φ.toABP_size_le 1,
    abpMatrix G.src G.sink G.edge 1, ?_, ?_⟩
  · exact abpMatrix_isProjEntry G.src_proj G.sink_proj G.edge_proj isProjEntry_one
  · rw [permanent_abpMatrix G.src G.sink G.edge G.edge_strictUpper]
    exact φ.toABP_eval

/-- **Valiant's universality theorem (determinant)**: over every commutative ring, a formula `φ`
computes the determinant of a square matrix of side at most `φ.size + 2` whose entries are
variables and constants. -/
theorem exists_det_eq_eval {R : Type v} [CommRing R] (φ : Formula V R) :
    ∃ n ≤ φ.size + 2, ∃ M : Matrix (Fin n) (Fin n) (MvPolynomial V R),
      (∀ i j, IsProjEntry (M i j)) ∧ M.det = φ.eval := by
  let G := φ.toABP
  have hsize : G.size ≤ φ.size := φ.toABP_size_le
  let M := abpMatrix G.src G.sink G.edge (-1)
  have hMproj : ∀ i j, IsProjEntry (M i j) :=
    abpMatrix_isProjEntry G.src_proj G.sink_proj G.edge_proj isProjEntry_neg_one
  have hMdet : M.det = (-1) ^ G.size * φ.eval := by
    rw [det_abpMatrix G.src G.sink G.edge G.edge_strictUpper]
    exact congrArg ((-1) ^ G.size * ·) φ.toABP_eval
  rcases Nat.even_or_odd G.size with heven | hodd
  · refine ⟨G.size + 1, by omega, M, hMproj, ?_⟩
    rw [hMdet, heven.neg_one_pow, one_mul]
  · refine ⟨G.size + 2, by omega, negOneBorder M, negOneBorder_isProjEntry hMproj, ?_⟩
    rw [det_negOneBorder, hMdet, hodd.neg_one_pow, neg_one_mul, neg_neg]

end Universality

section Checks

/-! ### Concrete checks and sharpness examples -/

/-- `exists_permanent_eq_eval` holds over `ℕ`, a commutative semiring that is not a ring. -/
example :
    ∃ n ≤ (Formula.mul (Formula.var (0 : Fin 2)) (Formula.var 1) : Formula (Fin 2) ℕ).size + 1,
      ∃ M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 2) ℕ),
        (∀ i j, IsProjEntry (M i j)) ∧ M.permanent = X 0 * X 1 :=
  exists_permanent_eq_eval (Formula.mul (Formula.var 0) (Formula.var 1))

/-- Single leaf `w = X 0` (`size = 1`): the permanent matrix `!![0, X 0; 1, 1]` has side
`2 = size + 1`, projection entries, and permanent `X 0`. -/
example :
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) ℤ) := !![0, X 0; 1, 1]
    (∀ i j, IsProjEntry (M i j)) ∧
      M.permanent = (Formula.var (0 : Fin 1) : Formula (Fin 1) ℤ).eval := by
  refine ⟨fun i j ↦ ?_, by simp [permanent_fin_two]⟩
  fin_cases i <;> fin_cases j <;> simp [isProjEntry_X, isProjEntry_zero, isProjEntry_one]

/-- Single leaf `w = X 0` (`size = 1`): `!![0, X 0; 1, -1]` has determinant `-X 0 ≠ X 0` over `ℤ`,
explaining why odd-size determinant bordering reaches side `3 = size + 2`. -/
example :
    (!![0, X 0; 1, -1] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) ℤ)).det ≠
      (Formula.var (0 : Fin 1) : Formula (Fin 1) ℤ).eval := by
  intro h
  have heval := congrArg (MvPolynomial.eval fun _ : Fin 1 ↦ (1 : ℤ)) h
  simp [Matrix.det_fin_two] at heval

/-- Bordering with the isolated `-1` vertex for a single leaf `w = X 0` gives a `3 × 3` matrix of
side `3 = size + 2` with projection entries and determinant `X 0`. -/
example :
    let M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 1) ℤ) :=
      !![-1, 0, 0; 0, 0, X 0; 0, 1, -1]
    (∀ i j, IsProjEntry (M i j)) ∧
      M.det = (Formula.var (0 : Fin 1) : Formula (Fin 1) ℤ).eval := by
  refine ⟨fun i j ↦ ?_, by simp [Matrix.det_fin_three]⟩
  fin_cases i <;> fin_cases j <;>
    simp [isProjEntry_X, isProjEntry_zero, isProjEntry_one, isProjEntry_neg_one]

/-- For `x + y`, the subdivided-leaf parallel construction gives `3 × 3` matrices with projection
entries whose permanent and determinant both equal `x + y`. -/
example :
    let Mperm : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
      !![0, X 0, X 1; 1, 1, 0; 1, 0, 1]
    let Mdet : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) ℤ) :=
      !![0, X 0, X 1; 1, -1, 0; 1, 0, -1]
    (∀ i j, IsProjEntry (Mperm i j)) ∧ Mperm.permanent = X 0 + X 1 ∧
      (∀ i j, IsProjEntry (Mdet i j)) ∧ Mdet.det = X 0 + X 1 := by
  refine ⟨fun i j ↦ ?_, ?_, fun i j ↦ ?_, by simp [Matrix.det_fin_three]⟩
  · fin_cases i <;> fin_cases j <;> simp [isProjEntry_X, isProjEntry_zero, isProjEntry_one]
  · rw [permanent_succ_row_zero, Fin.sum_univ_three]
    simp [permanent_fin_two, Fin.succAbove]
  · fin_cases i <;> fin_cases j <;>
      simp [isProjEntry_X, isProjEntry_zero, isProjEntry_one, isProjEntry_neg_one]

/-- Sharpness of leaf subdivision: over `ℤ`, `X 0 + X 1` is not a projection entry, so no `1 × 1`
matrix of projection entries has permanent equal to `(var 0 + var 1).eval`. -/
example :
    ¬ ∃ M : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℤ),
        (∀ i j, IsProjEntry (M i j)) ∧ M.permanent = X 0 + X 1 := by
  rintro ⟨M, hM, hperm⟩
  rw [Matrix.permanent_unique] at hperm
  rcases isProjEntry_iff.mp (hM 0 0) with ⟨v, hv⟩ | ⟨a, ha⟩
  · fin_cases v
    · have h := congrArg (MvPolynomial.eval ![0, (1 : ℤ)]) (hv.symm.trans hperm); simp at h
    · have h := congrArg (MvPolynomial.eval ![(1 : ℤ), 0]) (hv.symm.trans hperm); simp at h
  · have h0 := congrArg (MvPolynomial.eval ![0, (0 : ℤ)]) (ha.symm.trans hperm)
    have h1 := congrArg (MvPolynomial.eval ![(1 : ℤ), 0]) (ha.symm.trans hperm)
    simp at h0 h1; omega

end Checks

end TauCeti
