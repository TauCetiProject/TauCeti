/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Regular.Defs
public import TauCeti.Algebra.BigOperators.Finset.Pairs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Regular.Pow
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Matrix.Mul

/-!
# Pair minors and principal minors

A `2 × 2` minor of a matrix is the determinant of the submatrix on an ordered pair of rows and an
ordered pair of columns. `Matrix.pairMinor` names it, so that a family of such minors can be
indexed by pairs rather than by `Fin 2`-valued reindexing functions, and
`Matrix.pairMinor_mul` is the Cauchy--Binet expansion of a minor of a product, summing over the
increasing pairs of the middle index type.

The rows and the columns are indexed independently: a `2 × 2` minor makes sense for a rectangular
matrix, and the square case specializes.

The middle index type of Cauchy--Binet is linearly ordered, which is how the unordered pairs it
sums over are named without choosing representatives: each is written as the increasing one. The
sign of a minor depends on the order of its two indices, so some such choice is needed for the
statement to be sign-correct.

A principal minor of a square matrix, indexed by an arbitrary (possibly infinite) type, is the
determinant of its restriction to the rows and columns indexed by a finite set of indices.
`Matrix.principalMinor` names it; it is the building block of the principal-minor series
`det (1 - T A)` in `TauCeti.Analysis.Matrix.CharPowerSeries.Basic`.

## Main definitions

* `Matrix.pairMinor`: the `2 × 2` minor on an ordered row pair and an ordered column pair.
* `Matrix.principalMinor`: the principal minor on a finite set of indices.

## Main results

* `Matrix.pairMinor_eq`: the minor written out as a difference of two products, with
  `Matrix.pairMinor_self_left`, `Matrix.pairMinor_self_right`, `Matrix.pairMinor_swap_left`,
  `Matrix.pairMinor_swap_right` and `Matrix.pairMinor_transpose` for its behaviour under repeated
  indices, transposed pairs, and transposition.
* `Matrix.pairMinor_map`: a ring morphism carries a minor to the minor of the mapped
  matrix.
* `Matrix.pairMinor_mul`: Cauchy--Binet, expanding a minor of a product over the increasing pairs
  of the middle index type, with the sign form `Matrix.pairMinor_mul_nonneg`.
* `Matrix.exists_eq_smul_one_of_pairMinor_eq_mul`: with at least three indices, a matrix whose
  minors are a unit `r` times those of the identity is scalar, by a square root of `r`; over a
  linear order the increasing pairs suffice (`Matrix.exists_eq_smul_one_of_pairMinor_lt_eq_mul`).
* `Matrix.principalMinor_empty`, `Matrix.principalMinor_univ`: the empty principal minor is `1`,
  and the principal minor on all indices is the determinant.
* `Matrix.principalMinor_eq_det_one_add_diagonal_mul_sub_one`: the principal minor of `A` on `s`
  is the determinant `det (1 + P (A - 1))` of the compression of `A` to the coordinates in `s`,
  where `P` is the coordinate projection onto them;
  `Matrix.principalMinor_mul_mul_eq_det_of_mul_eq_one` is the same for `V A U` with `V U = 1`,
  with `U P V` in place of `P`.
* `Matrix.principalMinor_mul_of_apply_eq_zero_right`,
  `Matrix.principalMinor_mul_of_apply_eq_zero_left`: the principal minor on `s` is multiplicative
  when the right factor preserves the coordinates in `s`, or the left factor preserves the
  coordinates outside `s`.
* `Matrix.principalMinor_one`, `Matrix.principalMinor_diagonal`: every principal minor of the
  identity matrix is `1`, and a principal minor of a diagonal matrix is the product of the
  chosen diagonal entries.
* `Matrix.principalMinor_submatrix`: principal minors of a restriction along an embedding of
  index types, in particular their invariance under reindexing.
* `Matrix.det_submatrix_eq_of_range_eq`: the minor along an injective map of index types depends
  only on the range of the map, and is the principal minor on that range.
* `Matrix.det_toSquareBlock_eq_principalMinor`: the determinant of a diagonal block of a matrix is
  a principal minor, and by `Matrix.det_toSquareBlock_eq_det_submatrix` the minor along any
  injective map onto the indices of the block.
* `Matrix.principalMinor_transpose`, `Matrix.principalMinor_map`, `Matrix.principalMinor_smul`,
  `Matrix.principalMinor_mul_column`: principal minors under transposition, ring morphisms,
  scaling, and scaling of each row.
* `Matrix.principalMinor_eq_zero_of_row_eq_zero`: a principal minor through a vanishing row is
  zero.
* `Matrix.principalMinor_eq_of_diagonal_intertwining`: principal minors are unchanged by
  intertwining with a diagonal matrix whose entries are regular, in particular
  (`Matrix.principalMinor_diagonal_mul_mul_diagonal`) by conjugation with a diagonal matrix of
  signs.
* `Matrix.det_submatrix_diagonal`: the minor of a diagonal matrix on an injective choice of the
  same rows and columns is the product of the chosen diagonal entries.
-/

public section

namespace Matrix

universe u

variable {m n : Type*} {R : Type u} [CommRing R]

/-- The `2 × 2` minor of a matrix on the ordered row pair `p` and the ordered column pair `q`. -/
def pairMinor (g : Matrix m n R) (p : m × m) (q : n × n) : R :=
  (g.submatrix ![p.1, p.2] ![q.1, q.2]).det

/-- The `2 × 2` minor written out. -/
theorem pairMinor_eq (g : Matrix m n R) (p : m × m) (q : n × n) :
    pairMinor g p q = g p.1 q.1 * g p.2 q.2 - g p.1 q.2 * g p.2 q.1 := by
  rw [pairMinor, Matrix.det_fin_two]
  simp

/-- A minor with a repeated row index vanishes. -/
@[simp]
theorem pairMinor_self_left (g : Matrix m n R) (a : m) (q : n × n) :
    pairMinor g (a, a) q = 0 := by
  simp only [pairMinor_eq]
  ring

/-- A minor with a repeated column index vanishes. -/
@[simp]
theorem pairMinor_self_right (g : Matrix m n R) (p : m × m) (b : n) :
    pairMinor g p (b, b) = 0 := by
  simp only [pairMinor_eq]
  ring

-- The two swap lemmas are deliberately not `@[simp]`: each rewrites a minor to the negation of the
-- minor on the transposed pair, which matches the same pattern again, so simp would not terminate.
/-- Swapping the two row indices negates the minor. -/
theorem pairMinor_swap_left (g : Matrix m n R) (a b : m) (q : n × n) :
    pairMinor g (b, a) q = -pairMinor g (a, b) q := by
  simp only [pairMinor_eq]
  ring

/-- Swapping the two column indices negates the minor. -/
theorem pairMinor_swap_right (g : Matrix m n R) (p : m × m) (a b : n) :
    pairMinor g p (b, a) = -pairMinor g p (a, b) := by
  simp only [pairMinor_eq]
  ring

/-- A minor of the transpose is the minor of the matrix with the row and column pairs
exchanged. -/
@[simp]
theorem pairMinor_transpose (g : Matrix m n R) (p : m × m) (q : n × n) :
    pairMinor gᵀ q p = pairMinor g p q := by
  simp [pairMinor_eq, Matrix.transpose_apply]
  ring

/-- A ring morphism carries a minor to the minor of the mapped matrix. -/
@[simp]
theorem pairMinor_map {S : Type*} [CommRing S] (f : R →+* S) (g : Matrix m n R)
    (p : m × m) (q : n × n) : pairMinor (g.map f) p q = f (pairMinor g p q) := by
  simp [pairMinor_eq]

/-- **Cauchy--Binet for `2 × 2` minors.** A minor of a product is the sum, over the increasing
pairs of the middle index type, of the products of the corresponding minors of the two factors. -/
theorem pairMinor_mul {l : Type*} [Fintype l] [LinearOrder l] (g : Matrix m l R)
    (h : Matrix l n R) (p : m × m) (q : n × n) :
    pairMinor (g * h) p q =
      ∑ ij ∈ {ij : l × l | ij.1 < ij.2}, pairMinor g p ij * pairMinor h ij q := by
  classical
  have hsum : pairMinor (g * h) p q =
      ∑ ij : l × l, g p.1 ij.1 * g p.2 ij.2 * pairMinor h ij q := by
    simp only [pairMinor_eq, Matrix.mul_apply, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ij _ => by ring
  rw [hsum, TauCeti.sum_univ_prod_eq_sum_lt_add_swap _ fun a => by simp [pairMinor_eq]; ring]
  exact Finset.sum_congr rfl fun ij _ => by simp [pairMinor_eq, Prod.swap]; ring

/-- **Cauchy--Binet, sign form.** Over a partially ordered ring, a `2 × 2` minor of a product is
nonnegative if the minors of the two factors on every increasing pair of the middle index type
are nonnegative. -/
theorem pairMinor_mul_nonneg [PartialOrder R] [IsOrderedRing R] {l : Type*} [Fintype l]
    [LinearOrder l] {g : Matrix m l R} {h : Matrix l n R} {p : m × m} {q : n × n}
    (hg : ∀ i j, i < j → 0 ≤ pairMinor g p (i, j))
    (hh : ∀ i j, i < j → 0 ≤ pairMinor h (i, j) q) : 0 ≤ pairMinor (g * h) p q := by
  rw [pairMinor_mul]
  exact Finset.sum_nonneg fun ij hij =>
    have hij := (Finset.mem_filter.1 hij).2
    mul_nonneg (hg _ _ hij) (hh _ _ hij)

/-- **Cauchy--Binet across a four-element middle index type**, with the six increasing pairs
written out. This is the shape the rank-two symplectic calculation consumes. -/
theorem pairMinor_mul_fin_four (g : Matrix m (Fin 4) R) (h : Matrix (Fin 4) n R)
    (p : m × m) (q : n × n) :
    pairMinor (g * h) p q =
      pairMinor g p (0, 1) * pairMinor h (0, 1) q +
        pairMinor g p (0, 2) * pairMinor h (0, 2) q +
        pairMinor g p (0, 3) * pairMinor h (0, 3) q +
        pairMinor g p (1, 2) * pairMinor h (1, 2) q +
        pairMinor g p (1, 3) * pairMinor h (1, 3) q +
        pairMinor g p (2, 3) * pairMinor h (2, 3) q := by
  rw [pairMinor_mul, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fin.lt_def]
  norm_num
  ring

/-- **A matrix whose `2 × 2` minors are a unit multiple of those of the identity is scalar.** With
at least three indices, if every minor of `A` is `r` times the corresponding minor of the identity
matrix for a unit `r`, then `A = c • 1` for some `c` with `c ^ 2 = r`. -/
theorem exists_eq_smul_one_of_pairMinor_eq_mul [DecidableEq n] (hn : 3 ≤ ENat.card n)
    {A : Matrix n n R} {r : R} (hr : IsUnit r)
    (hA : ∀ p q, pairMinor A p q = r * pairMinor (1 : Matrix n n R) p q) :
    ∃ c : R, c ^ 2 = r ∧ A = c • 1 := by
  -- The minors on the columns `i` and `j`, for a third index `j`, kill the entry `(k, i)`.
  have hoff (k i : n) (hki : k ≠ i) : A k i = 0 := by
    obtain ⟨j, hji, hjk⟩ := ENat.exists_ne_ne_of_three_le hn i k
    have e₁ := hA (k, i) (i, j)
    have e₂ := hA (k, j) (i, j)
    have e₃ := hA (i, j) (i, j)
    simp only [pairMinor_eq, Matrix.one_apply, hki, hji, hji.symm, hjk.symm, ite_true, ite_false]
      at e₁ e₂ e₃
    refine hr.mul_left_eq_zero.mp ?_
    linear_combination A i i * e₂ - A k i * e₃ - A j i * e₁
  -- Hence the product of any two distinct diagonal entries is `r`.
  have hdiag (i j : n) (hij : i ≠ j) : A i i * A j j = r := by
    simpa [pairMinor_eq, hoff i j hij, hoff j i hij.symm, Matrix.one_apply, hij, hij.symm] using
      hA (i, j) (i, j)
  -- A third index then makes all diagonal entries equal.
  obtain ⟨i₀⟩ := (ENat.card_pos_iff_nonempty n).mp (lt_of_lt_of_le (by norm_num) hn)
  set c := A i₀ i₀
  have hsame (i : n) : A i i = c := by
    obtain ⟨j, hji, hji₀⟩ := ENat.exists_ne_ne_of_three_le hn i i₀
    refine hr.mul_left_cancel ?_
    linear_combination c * hdiag i j hji.symm - A i i * hdiag i₀ j hji₀.symm
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨j, hji₀, -⟩ := ENat.exists_ne_ne_of_three_le hn i₀ i₀
    simpa [pow_two, hsame j] using hdiag i₀ j hji₀.symm
  ext k i
  by_cases hki : k = i
  · subst hki
    simp [hsame]
  · simp [hoff k i hki, hki]

/-- **A matrix whose increasing `2 × 2` minors are a unit multiple of those of the identity is
scalar.** Over a linearly ordered index type with at least three elements, it suffices to compare
the minors of `A` and of the identity on increasing pairs of rows and of columns to conclude, as in
`Matrix.exists_eq_smul_one_of_pairMinor_eq_mul`, that `A = c • 1` with `c ^ 2 = r`. -/
theorem exists_eq_smul_one_of_pairMinor_lt_eq_mul [LinearOrder n] (hn : 3 ≤ ENat.card n)
    {A : Matrix n n R} {r : R} (hr : IsUnit r)
    (hA : ∀ p q : n × n, p.1 < p.2 → q.1 < q.2 →
      pairMinor A p q = r * pairMinor (1 : Matrix n n R) p q) :
    ∃ c : R, c ^ 2 = r ∧ A = c • 1 := by
  -- The minors on the other ordered pairs follow by antisymmetry and vanish on repeated indices.
  refine exists_eq_smul_one_of_pairMinor_eq_mul hn hr fun ⟨a, b⟩ ⟨c, d⟩ ↦ ?_
  rcases lt_trichotomy a b with hab | rfl | hab <;>
    rcases lt_trichotomy c d with hcd | rfl | hcd <;>
    try simp only [pairMinor_self_left, pairMinor_self_right, mul_zero]
  · exact hA _ _ hab hcd
  · rw [pairMinor_swap_right _ _ d c, pairMinor_swap_right (1 : Matrix n n R) _ d c,
      hA _ _ hab hcd, mul_neg]
  · rw [pairMinor_swap_left _ b a, pairMinor_swap_left (1 : Matrix n n R) b a, hA _ _ hab hcd,
      mul_neg]
  · rw [pairMinor_swap_left _ b a, pairMinor_swap_left (1 : Matrix n n R) b a,
      pairMinor_swap_right _ _ d c, pairMinor_swap_right (1 : Matrix n n R) _ d c,
      hA _ _ hab hcd, neg_neg, neg_neg]

section Principal

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The principal minor of `A` on a finite set `s` of indices: the determinant of the
restriction of `A` to the rows and columns indexed by `s`. -/
def principalMinor (A : Matrix ι ι R) (s : Finset ι) : R :=
  (A.submatrix (Subtype.val : s → ι) Subtype.val).det

theorem principalMinor_def (A : Matrix ι ι R) (s : Finset ι) :
    A.principalMinor s = (A.submatrix (Subtype.val : s → ι) Subtype.val).det := (rfl)

@[simp]
theorem principalMinor_empty (A : Matrix ι ι R) : A.principalMinor ∅ = 1 := by
  rw [principalMinor_def, det_isEmpty]

/-- A principal minor of the restriction of `A` along an embedding `e` of index types is the
principal minor of `A` on the image of the indices under `e`. In particular, principal minors are
invariant under reindexing the rows and columns by the same equivalence. -/
theorem principalMinor_submatrix (A : Matrix κ κ R) (e : ι ↪ κ) (s : Finset ι) :
    (A.submatrix e e).principalMinor s = A.principalMinor (s.map e) := by
  rw [principalMinor_def, principalMinor_def,
    ← det_submatrix_equiv_self (s.equivMap e) (A.submatrix Subtype.val Subtype.val),
    submatrix_submatrix, submatrix_submatrix]
  rfl

/-- The principal minor of a matrix along an injective map of index types depends only on the
range of the map: it is the principal minor on that range. -/
theorem det_submatrix_eq_of_range_eq [Fintype ι] {f : ι → κ} (hf : f.Injective) {s : Set κ}
    [Fintype s] (hs : Set.range f = s) (M : Matrix κ κ R) :
    (M.submatrix f f).det = (M.submatrix ((↑) : s → κ) (↑)).det := by
  let e : ι ≃ s := (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hs])
  have he : M.submatrix f f = (M.submatrix ((↑) : s → κ) (↑)).submatrix e e := by
    ext i j
    simp [e]
  rw [he, det_submatrix_equiv_self]

/-- The determinant of the diagonal block of `A` where `b` takes the value `x` is the principal
minor of `A` on the indices `i` with `b i = x`. -/
theorem det_toSquareBlock_eq_principalMinor [Fintype ι] {α : Type*} [DecidableEq α]
    (A : Matrix ι ι R) (b : ι → α) (x : α) :
    (A.toSquareBlock b x).det = A.principalMinor {i | b i = x} := by
  rw [principalMinor_def, toSquareBlock_def]
  exact det_submatrix_eq_of_range_eq Subtype.val_injective (by ext; simp) A

/-- The determinant of the diagonal block of `M` where `b` takes the value `x` is the minor of `M`
along any injective map `f` whose range is the set of indices `i` with `b i = x`. -/
theorem det_toSquareBlock_eq_det_submatrix [Fintype ι] [Fintype κ] {α : Type*} [DecidableEq α]
    {f : ι → κ} (hf : f.Injective) (M : Matrix κ κ R) {b : κ → α} {x : α}
    (hb : ∀ i, b i = x ↔ i ∈ Set.range f) :
    (M.toSquareBlock b x).det = (M.submatrix f f).det := by
  rw [toSquareBlock_def]
  convert (det_submatrix_eq_of_range_eq hf (s := {i | b i = x})
    (Set.ext fun i ↦ (hb i).symm) M).symm

/-- Principal minors are unchanged by transposition. -/
@[simp]
theorem principalMinor_transpose (A : Matrix ι ι R) (s : Finset ι) :
    Aᵀ.principalMinor s = A.principalMinor s := by
  rw [principalMinor_def, principalMinor_def, ← transpose_submatrix, det_transpose]

/-- A ring morphism carries a principal minor to the principal minor of the mapped matrix. -/
@[simp]
theorem principalMinor_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix ι ι R)
    (s : Finset ι) : (A.map f).principalMinor s = f (A.principalMinor s) := by
  rw [principalMinor_def, principalMinor_def, RingHom.map_det, RingHom.mapMatrix_apply,
    submatrix_map]

/-- Scaling a matrix by `c` scales its principal minor on `s` by `c ^ #s`. -/
@[simp]
theorem principalMinor_smul (c : R) (A : Matrix ι ι R) (s : Finset ι) :
    (c • A).principalMinor s = c ^ s.card * A.principalMinor s := by
  rw [principalMinor_def, principalMinor_def, ← Fintype.card_coe s, ← det_smul]
  congr 1

/-- Scaling each row `i` of a matrix by `v i` scales its principal minor on `s` by
`∏ i ∈ s, v i`. -/
@[simp]
theorem principalMinor_mul_column (v : ι → R) (A : Matrix ι ι R) (s : Finset ι) :
    (of fun i j ↦ v i * A i j).principalMinor s = (∏ i ∈ s, v i) * A.principalMinor s := by
  rw [principalMinor_def, principalMinor_def, ← Finset.prod_coe_sort s v, ← det_mul_column]
  congr 1

/-- A principal minor vanishes on a set containing an index whose row vanishes on that set. -/
theorem principalMinor_eq_zero_of_row_eq_zero {A : Matrix ι ι R} {s : Finset ι} {i : ι}
    (hi : i ∈ s) (h : ∀ j ∈ s, A i j = 0) : A.principalMinor s = 0 :=
  det_eq_zero_of_row_eq_zero ⟨i, hi⟩ fun j ↦ h j j.property

/-- Diagonal intertwining with regular entries preserves principal minors. The pointwise
relation expresses `A D = D B` without requiring the index type to be finite. The diagonal
entries need not be units, and the coefficient ring may have zero divisors. -/
theorem principalMinor_eq_of_diagonal_intertwining {A B : Matrix ι ι R} {d : ι → R}
    (s : Finset ι) (hd : ∀ i : s, IsRegular (d i))
    (h : ∀ i j : s, A i j * d j = d i * B i j) :
    A.principalMinor s = B.principalMinor s := by
  rw [principalMinor_def, principalMinor_def]
  apply (IsRegular.prod (s := Finset.univ) (f := fun i : s ↦ d i) fun i _ ↦ hd i).left
  dsimp only
  have hmatrix :
      Matrix.of (fun i j : s ↦ d j * A i j) = Matrix.of (fun i j : s ↦ d i * B i j) := by
    ext i j
    exact (mul_comm _ _).trans (h i j)
  rw [← det_mul_row (fun i : s ↦ d i) (A.submatrix Subtype.val Subtype.val),
    ← det_mul_column (fun i : s ↦ d i) (B.submatrix Subtype.val Subtype.val)]
  exact congrArg Matrix.det hmatrix

/-- Conjugation by a diagonal matrix of signs does not change the principal minors. -/
@[simp]
theorem principalMinor_diagonal_mul_mul_diagonal [Fintype ι] (ε : ι → ℤˣ)
    (A : Matrix ι ι R) (s : Finset ι) :
    (diagonal (fun i ↦ (ε i : R)) * A * diagonal (fun i ↦ (ε i : R))).principalMinor s =
      A.principalMinor s := by
  have h_sq (i : ι) : (ε i : R) * ε i = 1 := by
    rw [← Int.cast_mul, Int.isUnit_mul_self (ε i).isUnit, Int.cast_one]
  refine principalMinor_eq_of_diagonal_intertwining (d := fun i ↦ (ε i : R)) s
    (fun i ↦ (IsUnit.of_mul_eq_one _ (h_sq i)).isRegular) fun i j ↦ ?_
  rw [mul_diagonal, diagonal_mul, mul_assoc, h_sq, mul_one]

/-- The minor of a diagonal matrix on the same injective choice `e` of rows and columns is the
product of the chosen diagonal entries. -/
theorem det_submatrix_diagonal [Fintype ι] (d : κ → R) {e : ι → κ}
    (he : Function.Injective e) : ((diagonal d).submatrix e e).det = ∏ i, d (e i) := by
  rw [submatrix_diagonal _ _ he, det_diagonal, Function.comp_def]

/-- A principal minor of a diagonal matrix is the product of the chosen diagonal entries. -/
@[simp]
theorem principalMinor_diagonal (d : ι → R) (s : Finset ι) :
    (diagonal d).principalMinor s = ∏ i ∈ s, d i := by
  rw [principalMinor_def, det_submatrix_diagonal d Subtype.val_injective,
    Finset.prod_coe_sort s d]

/-- Every principal minor of the identity matrix is `1`. -/
@[simp]
theorem principalMinor_one (s : Finset ι) : (1 : Matrix ι ι R).principalMinor s = 1 := by
  rw [← diagonal_one, principalMinor_diagonal, Finset.prod_const_one]

/-- The principal minor on all indices is the determinant. -/
@[simp]
theorem principalMinor_univ [Fintype ι] (A : Matrix ι ι R) :
    A.principalMinor Finset.univ = A.det := by
  rw [principalMinor_def]
  exact det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) A

/-- The principal minor of a block matrix, reindexed along `j : p ⊕ q ≃ κ`, on the image of `p`
is the determinant of the upper left block. -/
theorem principalMinor_reindex_fromBlocks_inl {p q : Type*} [Fintype p] [DecidableEq p]
    (j : p ⊕ q ≃ κ) (A : Matrix p p R) (B : Matrix p q R) (C : Matrix q p R) (D : Matrix q q R) :
    (reindex j j (fromBlocks A B C D)).principalMinor
      (Finset.univ.map (Function.Embedding.inl.trans j.toEmbedding)) = A.det := by
  rw [← principalMinor_submatrix, principalMinor_univ]
  congr 1 with i j
  simp

/-- The principal minor of a block matrix, reindexed along `j : p ⊕ q ≃ κ`, on the image of `q`
is the determinant of the lower right block. -/
theorem principalMinor_reindex_fromBlocks_inr {p q : Type*} [Fintype q] [DecidableEq q]
    (j : p ⊕ q ≃ κ) (A : Matrix p p R) (B : Matrix p q R) (C : Matrix q p R) (D : Matrix q q R) :
    (reindex j j (fromBlocks A B C D)).principalMinor
      (Finset.univ.map (Function.Embedding.inr.trans j.toEmbedding)) = D.det := by
  rw [← principalMinor_submatrix, principalMinor_univ]
  congr 1 with i j
  simp

/-- If the right factor `B` has no entry from a column in `s` to a row outside `s`, the principal
minor of `A * B` on `s` is the product of the principal minors of `A` and `B` on `s`. -/
theorem principalMinor_mul_of_apply_eq_zero_right [Fintype ι] (A B : Matrix ι ι R)
    {s : Finset ι} (h : ∀ i ∉ s, ∀ j ∈ s, B i j = 0) :
    (A * B).principalMinor s = A.principalMinor s * B.principalMinor s := by
  rw [principalMinor_def, principalMinor_def, principalMinor_def,
    submatrix_mul_of_injective_right A B (Subtype.val : s → ι) Subtype.val Subtype.val
      Subtype.val_injective fun i j hij ↦
      ⟨⟨i, by_contra fun hi ↦ hij (h i hi j j.property)⟩, rfl⟩, det_mul]

/-- If the left factor `A` has no entry from a row in `s` to a column outside `s`, the principal
minor of `A * B` on `s` is the product of the principal minors of `A` and `B` on `s`. -/
theorem principalMinor_mul_of_apply_eq_zero_left [Fintype ι] (A B : Matrix ι ι R)
    {s : Finset ι} (h : ∀ i ∈ s, ∀ j ∉ s, A i j = 0) :
    (A * B).principalMinor s = A.principalMinor s * B.principalMinor s := by
  rw [principalMinor_def, principalMinor_def, principalMinor_def,
    submatrix_mul_of_injective A B (Subtype.val : s → ι) Subtype.val Subtype.val
      Subtype.val_injective fun i j hij ↦
      ⟨⟨j, by_contra fun hj ↦ hij (h i i.property j hj)⟩, rfl⟩, det_mul]

/-- The principal minor of `A` on `s` is the determinant `det (1 + P (A - 1))` of the compression of
`A` to the coordinates in `s`, where `P` is the coordinate projection onto them. -/
theorem principalMinor_eq_det_one_add_diagonal_mul_sub_one [Fintype ι] (A : Matrix ι ι R)
    (s : Finset ι) :
    A.principalMinor s = (1 + diagonal (fun i ↦ if i ∈ s then 1 else 0) * (A - 1)).det := by
  -- `P = E Eᵀ` for the inclusion `E` of the coordinates in `s`, and `Eᵀ (A - 1) E = A_s - 1`.
  let E : Matrix ι s R := (1 : Matrix ι ι R).submatrix id Subtype.val
  have hP : diagonal (fun i ↦ if i ∈ s then 1 else 0) = E * Eᵀ := by
    ext i j
    simp only [Matrix.mul_apply, E, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      diagonal_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_coe_sort s (fun x ↦ if j = x then if i = x then (1 : R) else 0 else 0),
      Finset.sum_ite_eq]
    by_cases hij : i = j <;> simp [hij]
  have hE : Eᵀ * (A - 1) * E = A.submatrix Subtype.val Subtype.val - 1 := by
    ext a b
    simp [E, Matrix.mul_apply, Matrix.one_apply]
  rw [hP, Matrix.mul_assoc, det_one_add_mul_comm, hE, add_sub_cancel, principalMinor_def]

/-- Let `V U = 1`, for instance `V = Uᴴ` for a unitary `U`. The principal minor of `V A U` on `s` is
`det (1 + U P V (A - 1))`, where `P` is the coordinate projection onto the coordinates in `s`: the
determinant of the compression of `A` to the range of the idempotent `U P V`. -/
theorem principalMinor_mul_mul_eq_det_of_mul_eq_one [Fintype ι] {U V : Matrix ι ι R}
    (hVU : V * U = 1) (A : Matrix ι ι R) (s : Finset ι) :
    (V * A * U).principalMinor s =
      (1 + U * diagonal (fun i ↦ if i ∈ s then 1 else 0) * V * (A - 1)).det := by
  set P : Matrix ι ι R := diagonal fun i ↦ if i ∈ s then 1 else 0
  have h : P * (V * A * U - 1) = P * V * (A - 1) * U := by
    calc P * (V * A * U - 1) = P * V * A * U - P * (V * U) := by
          simp only [hVU, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      _ = P * V * (A - 1) * U := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc P V U]
  rw [principalMinor_eq_det_one_add_diagonal_mul_sub_one, h, det_one_add_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]

end Principal

end Matrix
