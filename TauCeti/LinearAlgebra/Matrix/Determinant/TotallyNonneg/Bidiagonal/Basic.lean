/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import TauCeti.LinearAlgebra.Matrix.CornerBlockSucc
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Basic
public import TauCeti.LinearAlgebra.Matrix.LDU

import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Products of elementary bidiagonal matrices

The elementary bidiagonal matrices of size `n + 1` are the transvections `1 + t Eᵢ₊₁,ᵢ` (lower) and
`1 + t Eᵢ,ᵢ₊₁` (upper) for `i < n`. This file introduces their products along a list of pairs
`(i, t)` and the word `Matrix.imaxWord n`, of length `n (n + 1) / 2`, along which unit triangular
totally nonnegative matrices factor.

The word of order `n + 1` is the word of order `n`, shifted by one, followed by the indices
`0, …, n` in increasing order. Correspondingly a product along the word of order `n + 1` is a block
matrix `diag(1, P)` times a matrix which acts on columns in a simple way. Statements about products
along `Matrix.imaxWord` are proved by induction with this decomposition.

## Main definitions

* `Matrix.imaxWord n`: the word `[n - 1], [n - 2, n - 1], …, [0, …, n - 1]`.
* `Matrix.lowerBidiagProd w`, `Matrix.upperBidiagProd w`: the products of the lower and of the upper
  elementary bidiagonal matrices for the pairs `(i, t)` of the list `w`.

## Main results

* `Matrix.transpose_lowerBidiagProd`: transposition exchanges lower and upper products and reverses
  the list.
* `Matrix.blockUnitriangular_lowerBidiagProd`, `Matrix.blockUnitriangular_upperBidiagProd`: the
  products are unit triangular. So their diagonal entries are `1`
  (`Matrix.lowerBidiagProd_apply_self`, `Matrix.upperBidiagProd_apply_self`) and they have
  determinant `1` (`Matrix.det_lowerBidiagProd`, `Matrix.det_upperBidiagProd`).
* `Matrix.lowerBidiagProd_eq_one_add_sum`, `Matrix.upperBidiagProd_eq_one_add_sum`: the lower
  product for increasing indices and the upper product for decreasing indices are bidiagonal.
* `Matrix.lowerBidiagProd_mul_reverse_neg`, `Matrix.upperBidiagProd_mul_reverse_neg`: the inverses
  of the products.
* `Matrix.lowerBidiagProd_imaxWord_succ`, `Matrix.upperBidiagProd_imaxWord_succ`: the recursion for
  the products along `Matrix.imaxWord`.
* `Matrix.isTotallyNonneg_lowerBidiagProd`, `Matrix.isTotallyNonneg_upperBidiagProd`: the products
  are totally nonnegative for nonnegative parameters.
* `Matrix.le_lowerBidiagProd_apply`, `Matrix.le_upperBidiagProd_apply`: nonnegative parameters are
  bounded by the entries next to the diagonal.

## References

* S. Fomin and A. Zelevinsky, *Total positivity: tests and parametrizations*, Math. Intelligencer
  **22** (2000), 23–33.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The word of Fomin and Zelevinsky for `(n + 1) × (n + 1)` matrices: the blocks `[n - 1]`,
`[n - 2, n - 1]`, …, `[0, 1, …, n - 1]` in this order. For `n = 3` it is `[2, 1, 2, 0, 1, 2]`. As a
word in the simple transpositions it is a reduced word of the longest permutation. -/
def imaxWord (n : ℕ) : List (Fin n) :=
  (List.range n).reverse.flatMap fun j ↦ (List.finRange n).filter fun i : Fin n ↦ j ≤ (i : ℕ)

/-- The word `Matrix.imaxWord n` is the concatenation of the blocks `[j, …, n - 1]` for decreasing
`j`. -/
theorem imaxWord_def (n : ℕ) : imaxWord n =
    (List.range n).reverse.flatMap fun j ↦ (List.finRange n).filter fun i : Fin n ↦ j ≤ (i : ℕ) :=
  (rfl)

@[simp]
theorem imaxWord_zero : imaxWord 0 = [] := (rfl)

/-- The word of order `n + 1` consists of the word of order `n`, shifted by one, and the block of
all indices in increasing order. -/
theorem imaxWord_succ (n : ℕ) :
    imaxWord (n + 1) = (imaxWord n).map Fin.succ ++ List.finRange (n + 1) := by
  have h (j : ℕ) : (List.finRange (n + 1)).filter (fun i : Fin (n + 1) ↦ j < (i : ℕ)) =
      ((List.finRange n).filter fun i : Fin n ↦ j ≤ (i : ℕ)).map Fin.succ := by
    rw [List.finRange_succ, List.filter_cons_of_neg (by simp), List.filter_map]
    simp [Function.comp_def]
  simp [imaxWord_def, List.range_succ_eq_map, ← List.map_reverse, List.flatMap_map,
    List.map_flatMap, h]

/-- The word `Matrix.imaxWord n` has `n (n + 1) / 2` letters. -/
theorem length_imaxWord (n : ℕ) : (imaxWord n).length = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [imaxWord_succ, Nat.choose_succ_succ' (n + 1) 1]
    simp [ih, add_comm]

/-- The product, in the order of the list, of the lower elementary bidiagonal matrices
`1 + t Eᵢ₊₁,ᵢ` for the pairs `(i, t)` of `w`. -/
def lowerBidiagProd (w : List (Fin n × R)) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (w.map fun p ↦ transvection p.1.succ p.1.castSucc p.2).prod

/-- The product, in the order of the list, of the upper elementary bidiagonal matrices
`1 + t Eᵢ,ᵢ₊₁` for the pairs `(i, t)` of `w`. -/
def upperBidiagProd (w : List (Fin n × R)) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (w.map fun p ↦ transvection p.1.castSucc p.1.succ p.2).prod

/-- The lower bidiagonal product is a product of transvections. -/
theorem lowerBidiagProd_def (w : List (Fin n × R)) :
    lowerBidiagProd w = (w.map fun p ↦ transvection p.1.succ p.1.castSucc p.2).prod :=
  (rfl)

/-- The upper bidiagonal product is a product of transvections. -/
theorem upperBidiagProd_def (w : List (Fin n × R)) :
    upperBidiagProd w = (w.map fun p ↦ transvection p.1.castSucc p.1.succ p.2).prod :=
  (rfl)

@[simp]
theorem lowerBidiagProd_nil : lowerBidiagProd ([] : List (Fin n × R)) = 1 := (rfl)

@[simp]
theorem upperBidiagProd_nil : upperBidiagProd ([] : List (Fin n × R)) = 1 := (rfl)

@[simp]
theorem lowerBidiagProd_cons (p : Fin n × R) (w : List (Fin n × R)) :
    lowerBidiagProd (p :: w) = transvection p.1.succ p.1.castSucc p.2 * lowerBidiagProd w := by
  simp [lowerBidiagProd_def]

@[simp]
theorem upperBidiagProd_cons (p : Fin n × R) (w : List (Fin n × R)) :
    upperBidiagProd (p :: w) = transvection p.1.castSucc p.1.succ p.2 * upperBidiagProd w := by
  simp [upperBidiagProd_def]

@[simp]
theorem lowerBidiagProd_append (w w' : List (Fin n × R)) :
    lowerBidiagProd (w ++ w') = lowerBidiagProd w * lowerBidiagProd w' := by
  simp [lowerBidiagProd_def]

@[simp]
theorem upperBidiagProd_append (w w' : List (Fin n × R)) :
    upperBidiagProd (w ++ w') = upperBidiagProd w * upperBidiagProd w' := by
  simp [upperBidiagProd_def]

/-- Transposition turns lower factors into upper ones and reverses their order. -/
@[simp]
theorem transpose_lowerBidiagProd (w : List (Fin n × R)) :
    (lowerBidiagProd w)ᵀ = upperBidiagProd w.reverse := by
  induction w with
  | nil => simp
  | cons p w ih => simp [transpose_mul, ih]

/-- Transposition turns upper factors into lower ones and reverses their order. -/
@[simp]
theorem transpose_upperBidiagProd (w : List (Fin n × R)) :
    (upperBidiagProd w)ᵀ = lowerBidiagProd w.reverse := by
  rw [← w.reverse_reverse, ← transpose_lowerBidiagProd, transpose_transpose, List.reverse_reverse]

/-- A product of lower elementary bidiagonal matrices is unit lower triangular. -/
theorem blockUnitriangular_lowerBidiagProd (w : List (Fin n × R)) :
    BlockUnitriangular (lowerBidiagProd w) OrderDual.toDual := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [lowerBidiagProd_cons]
    refine BlockUnitriangular.mul (blockUnitriangular_iff.2 ⟨?_, fun i j hij ↦ ?_⟩) ih
    · exact blockTriangular_transvection' (OrderDual.toDual_le_toDual.2 p.1.castSucc_lt_succ.le) p.2
    · obtain rfl := OrderDual.toDual_inj.1 hij
      have h : ¬(p.1.succ = i ∧ p.1.castSucc = i) := by simp [Fin.ext_iff]; omega
      simp [transvection, h]

/-- A product of upper elementary bidiagonal matrices is unit upper triangular. -/
theorem blockUnitriangular_upperBidiagProd (w : List (Fin n × R)) :
    BlockUnitriangular (upperBidiagProd w) id :=
  blockUnitriangular_transpose_iff.1 (by
    rw [transpose_upperBidiagProd]
    exact blockUnitriangular_lowerBidiagProd _)

/-- The diagonal entries of a product of lower elementary bidiagonal matrices are `1`. -/
@[simp]
theorem lowerBidiagProd_apply_self (w : List (Fin n × R)) (i : Fin (n + 1)) :
    lowerBidiagProd w i i = 1 := by
  rw [(blockUnitriangular_lowerBidiagProd w).apply_of_eq rfl, one_apply_eq]

/-- The diagonal entries of a product of upper elementary bidiagonal matrices are `1`. -/
@[simp]
theorem upperBidiagProd_apply_self (w : List (Fin n × R)) (i : Fin (n + 1)) :
    upperBidiagProd w i i = 1 := by
  rw [(blockUnitriangular_upperBidiagProd w).apply_of_eq rfl, one_apply_eq]

/-- A product of lower elementary bidiagonal matrices has determinant `1`. -/
@[simp]
theorem det_lowerBidiagProd (w : List (Fin n × R)) : (lowerBidiagProd w).det = 1 :=
  BlockUnitriangular.det_eq_one (blockUnitriangular_lowerBidiagProd w)

/-- A product of upper elementary bidiagonal matrices has determinant `1`. -/
@[simp]
theorem det_upperBidiagProd (w : List (Fin n × R)) : (upperBidiagProd w).det = 1 :=
  BlockUnitriangular.det_eq_one (blockUnitriangular_upperBidiagProd w)

/-- Shifting all indices by one puts the lower bidiagonal product into the block matrix
`diag(1, ·)`. -/
theorem lowerBidiagProd_map_succ (w : List (Fin n × R)) :
    lowerBidiagProd (w.map (Prod.map Fin.succ id)) = cornerBlockSucc 1 (lowerBidiagProd w) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have h := cornerBlockSucc_mul_cornerBlockSucc 1 1
      (transvection p.1.succ p.1.castSucc p.2) (lowerBidiagProd w)
    simpa [ih] using h

/-- Shifting all indices by one puts the upper bidiagonal product into the block matrix
`diag(1, ·)`. -/
theorem upperBidiagProd_map_succ (w : List (Fin n × R)) :
    upperBidiagProd (w.map (Prod.map Fin.succ id)) = cornerBlockSucc 1 (upperBidiagProd w) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have h := cornerBlockSucc_mul_cornerBlockSucc 1 1
      (transvection p.1.castSucc p.1.succ p.2) (upperBidiagProd w)
    simpa [ih] using h

/-- A product of lower elementary bidiagonal matrices with strictly increasing indices is the sum
of the identity and the subdiagonal entries. -/
theorem lowerBidiagProd_eq_one_add_sum {w : List (Fin n × R)}
    (hw : w.Pairwise fun p q ↦ p.1 < q.1) :
    lowerBidiagProd w = 1 + (w.map fun p ↦ single p.1.succ p.1.castSucc p.2).sum := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have h0 : single p.1.succ p.1.castSucc p.2 *
        (w.map fun p ↦ single p.1.succ p.1.castSucc p.2).sum = 0 := by
      rw [← List.sum_map_mul_left]
      refine List.sum_eq_zero fun M hM ↦ ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hM
      have := List.rel_of_pairwise_cons hw hq
      exact single_mul_single_of_ne _ _ _ _ (by simp [Fin.ext_iff]; omega) _
    rw [lowerBidiagProd_cons, ih (List.pairwise_cons.1 hw).2, transvection, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, h0, List.map_cons, List.sum_cons]
    abel

/-- A product of upper elementary bidiagonal matrices with strictly decreasing indices is the sum
of the identity and the superdiagonal entries. -/
theorem upperBidiagProd_eq_one_add_sum {w : List (Fin n × R)}
    (hw : w.Pairwise fun p q ↦ q.1 < p.1) :
    upperBidiagProd w = 1 + (w.map fun p ↦ single p.1.castSucc p.1.succ p.2).sum := by
  rw [← w.reverse_reverse, ← transpose_lowerBidiagProd,
    lowerBidiagProd_eq_one_add_sum (List.pairwise_reverse.2 hw)]
  simp [transpose_list_sum, Function.comp_def, List.sum_reverse]

/-- The product of the lower elementary bidiagonal matrices for the indices `0, …, n - 1` in
increasing order is the bidiagonal matrix with ones on the diagonal and the parameters below it. -/
theorem lowerBidiagProd_ofFn (t : Fin n → R) :
    lowerBidiagProd (List.ofFn fun i ↦ (i, t i)) = 1 + ∑ i, single i.succ i.castSucc (t i) := by
  rw [lowerBidiagProd_eq_one_add_sum, List.map_ofFn, List.sum_ofFn]
  · simp only [Function.comp_apply]
  · exact List.pairwise_ofFn.2 fun _ _ h ↦ h

/-- The product of the upper elementary bidiagonal matrices for the indices `0, …, n - 1` in
decreasing order is the bidiagonal matrix with ones on the diagonal and the parameters above it. -/
theorem upperBidiagProd_reverse_ofFn (t : Fin n → R) :
    upperBidiagProd (List.ofFn fun i ↦ (i, t i)).reverse =
      1 + ∑ i, single i.castSucc i.succ (t i) := by
  rw [← transpose_lowerBidiagProd, lowerBidiagProd_ofFn]
  simp [transpose_sum]

/-- Multiplication on the right by the product of the lower factors for `0, …, n - 1` adds to column
`j` the multiple `t j` of the original column `j + 1`. -/
theorem mul_lowerBidiagProd_ofFn_apply_castSucc {ι : Type*} (M : Matrix ι (Fin (n + 1)) R)
    (t : Fin n → R) (a : ι) (j : Fin n) :
    (M * lowerBidiagProd (List.ofFn fun i ↦ (i, t i))) a j.castSucc =
      M a j.castSucc + M a j.succ * t j := by
  rw [lowerBidiagProd_ofFn, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_sum,
    Matrix.sum_apply, Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm]) (by simp)]
  simp

/-- Multiplication on the right by lower factors does not change the last column. -/
@[simp]
theorem mul_lowerBidiagProd_apply_last {ι : Type*} (M : Matrix ι (Fin (n + 1)) R)
    (w : List (Fin n × R)) (a : ι) : (M * lowerBidiagProd w) a (Fin.last n) = M a (Fin.last n) := by
  induction w generalizing M with
  | nil => simp
  | cons p w ih =>
    rw [lowerBidiagProd_cons, ← Matrix.mul_assoc, ih,
      mul_transvection_apply_of_ne _ _ _ _ (Fin.castSucc_ne_last _).symm]

/-- The inverse of an upper bidiagonal product is the product of the factors with opposite
parameters in the reverse order. -/
theorem upperBidiagProd_mul_reverse_neg (w : List (Fin n × R)) :
    upperBidiagProd w * upperBidiagProd (w.reverse.map (Prod.map id Neg.neg)) = 1 := by
  have h := TransvectionStruct.prod_mul_reverse_inv_prod
    (w.map fun p ↦ ⟨p.1.castSucc, p.1.succ, p.1.castSucc_lt_succ.ne, p.2⟩)
  simpa [upperBidiagProd_def, ← List.map_reverse, Function.comp_def, TransvectionStruct.inv] using h

/-- The inverse of a lower bidiagonal product is the product of the factors with opposite
parameters in the reverse order. -/
theorem lowerBidiagProd_mul_reverse_neg (w : List (Fin n × R)) :
    lowerBidiagProd w * lowerBidiagProd (w.reverse.map (Prod.map id Neg.neg)) = 1 := by
  have h := TransvectionStruct.prod_mul_reverse_inv_prod
    (w.map fun p ↦ ⟨p.1.succ, p.1.castSucc, p.1.castSucc_lt_succ.ne', p.2⟩)
  simpa [lowerBidiagProd_def, ← List.map_reverse, Function.comp_def, TransvectionStruct.inv] using h

/-- Multiplication on the right by the product of the upper factors for `0, …, n - 1` adds to column
`j + 1` the multiple `u j` of the *new* column `j`. -/
theorem mul_upperBidiagProd_ofFn_apply_succ {ι : Type*} (M : Matrix ι (Fin (n + 1)) R)
    (u : Fin n → R) (a : ι) (j : Fin n) :
    (M * upperBidiagProd (List.ofFn fun i ↦ (i, u i))) a j.succ =
      M a j.succ + u j * (M * upperBidiagProd (List.ofFn fun i ↦ (i, u i))) a j.castSucc := by
  have h1 := upperBidiagProd_mul_reverse_neg (List.ofFn fun i ↦ (i, u i))
  have h2 : upperBidiagProd ((List.ofFn fun i ↦ (i, u i)).reverse.map (Prod.map id Neg.neg)) =
      1 + ∑ i, single i.castSucc i.succ (-u i) := by
    rw [List.map_reverse, List.map_ofFn, ← upperBidiagProd_reverse_ofFn fun i ↦ -u i]
    simp only [Function.comp_def, Prod.map_apply, id_eq]
  rw [h2] at h1
  have h3 : (M * upperBidiagProd (List.ofFn fun i ↦ (i, u i)) *
      (1 + ∑ i : Fin n, single i.castSucc i.succ (-u i))) = M := by
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  replace h3 := congrFun (congrFun h3 a) j.succ
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_sum, Matrix.sum_apply,
    Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm]) (by simp),
    mul_single_apply_same] at h3
  linear_combination h3

/-- Multiplication on the right by upper factors does not change the first column. -/
@[simp]
theorem mul_upperBidiagProd_apply_zero {ι : Type*} (M : Matrix ι (Fin (n + 1)) R)
    (w : List (Fin n × R)) (a : ι) : (M * upperBidiagProd w) a 0 = M a 0 := by
  induction w generalizing M with
  | nil => simp
  | cons p w ih =>
    rw [upperBidiagProd_cons, ← Matrix.mul_assoc, ih,
      mul_transvection_apply_of_ne _ _ _ _ (Fin.succ_ne_zero _).symm]

omit [CommRing R] in
/-- Pairing the word of order `n + 1` with a list of parameters pairs its last block with the last
`n + 1` parameters. -/
private theorem imaxWord_succ_zip_append {l : List R} (hl : l.length = (imaxWord n).length)
    (t : Fin (n + 1) → R) :
    (imaxWord (n + 1)).zip (l ++ List.ofFn t) =
      ((imaxWord n).zip l).map (Prod.map Fin.succ id) ++ List.ofFn fun i ↦ (i, t i) := by
  rw [imaxWord_succ, List.zip_append (by simp [hl]), List.zip_map_left]
  congr 1
  exact List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp [-List.ofFn_succ]

/-- The lower product along the word of order `n + 1` is `diag(1, P)`, for the lower product `P`
along the word of order `n`, times the product for the last block. -/
theorem lowerBidiagProd_imaxWord_succ {l : List R} (hl : l.length = (imaxWord n).length)
    (t : Fin (n + 1) → R) :
    lowerBidiagProd ((imaxWord (n + 1)).zip (l ++ List.ofFn t)) =
      cornerBlockSucc 1 (lowerBidiagProd ((imaxWord n).zip l)) *
        lowerBidiagProd (List.ofFn fun i ↦ (i, t i)) := by
  rw [imaxWord_succ_zip_append hl, lowerBidiagProd_append, lowerBidiagProd_map_succ]

/-- The upper product along the word of order `n + 1` is `diag(1, P)`, for the upper product `P`
along the word of order `n`, times the product for the last block. -/
theorem upperBidiagProd_imaxWord_succ {l : List R} (hl : l.length = (imaxWord n).length)
    (t : Fin (n + 1) → R) :
    upperBidiagProd ((imaxWord (n + 1)).zip (l ++ List.ofFn t)) =
      cornerBlockSucc 1 (upperBidiagProd ((imaxWord n).zip l)) *
        upperBidiagProd (List.ofFn fun i ↦ (i, t i)) := by
  rw [imaxWord_succ_zip_append hl, upperBidiagProd_append, upperBidiagProd_map_succ]

section Nonneg

variable {S : Type*} [CommRing S] [PartialOrder S] [IsOrderedRing S] {w : List (Fin n × S)}

/-- A lower bidiagonal product with nonnegative parameters is totally nonnegative. -/
theorem isTotallyNonneg_lowerBidiagProd (hw : ∀ p ∈ w, 0 ≤ p.2) :
    (lowerBidiagProd w).IsTotallyNonneg := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [lowerBidiagProd_cons]
    exact (isTotallyNonneg_transvection (.inr p.1.castSucc_covBy_succ) (hw p (by simp))).mul
      (ih fun q hq ↦ hw q (by simp [hq]))

/-- An upper bidiagonal product with nonnegative parameters is totally nonnegative. -/
theorem isTotallyNonneg_upperBidiagProd (hw : ∀ p ∈ w, 0 ≤ p.2) :
    (upperBidiagProd w).IsTotallyNonneg := by
  rw [← isTotallyNonneg_transpose_iff, transpose_upperBidiagProd]
  exact isTotallyNonneg_lowerBidiagProd (by simpa using hw)

/-- If all parameters of a lower bidiagonal product are nonnegative, then each parameter with index
`i` is at most the entry `(i + 1, i)` of the product. -/
theorem le_lowerBidiagProd_apply (hw : ∀ p ∈ w, 0 ≤ p.2) {p : Fin n × S} (hp : p ∈ w) :
    p.2 ≤ lowerBidiagProd w p.1.succ p.1.castSucc := by
  induction w with
  | nil => simp at hp
  | cons q w ih =>
    have hw' : ∀ p ∈ w, 0 ≤ p.2 := fun p hp ↦ hw p (by simp [hp])
    have h0 := (isTotallyNonneg_lowerBidiagProd hw').nonneg
    rw [lowerBidiagProd_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [transvection_mul_apply_same, lowerBidiagProd_apply_self, mul_one]
      exact le_add_of_nonneg_left (h0 _ _)
    · refine (ih hw' hp).trans ?_
      by_cases hi : p.1.succ = q.1.succ
      · rw [hi, transvection_mul_apply_same]
        exact le_add_of_nonneg_right (mul_nonneg (hw q (by simp)) (h0 _ _))
      · rw [transvection_mul_apply_of_ne _ _ _ _ hi]

/-- If all parameters of an upper bidiagonal product are nonnegative, then each parameter with index
`i` is at most the entry `(i, i + 1)` of the product. -/
theorem le_upperBidiagProd_apply (hw : ∀ p ∈ w, 0 ≤ p.2) {p : Fin n × S} (hp : p ∈ w) :
    p.2 ≤ upperBidiagProd w p.1.castSucc p.1.succ := by
  rw [← transpose_apply (upperBidiagProd w), transpose_upperBidiagProd]
  exact le_lowerBidiagProd_apply (by simpa using hw) (by simpa using hp)

end Nonneg

/-! ### Examples -/

example : imaxWord 3 = [2, 1, 2, 0, 1, 2] := by decide

/-- A Vandermonde matrix as a product of elementary bidiagonal and diagonal matrices. -/
example : lowerBidiagProd ((imaxWord 2).zip [(1 : ℤ), 1, 1]) * diagonal ![1, 1, 2] *
    upperBidiagProd ((imaxWord 2).zip [2, 1, 1]) = !![1, 1, 1; 1, 2, 4; 1, 3, 9] := by
  decide

end Matrix
