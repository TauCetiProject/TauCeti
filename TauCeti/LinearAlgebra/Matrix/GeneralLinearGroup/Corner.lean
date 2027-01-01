/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing

/-!
# The overlapping corner matrices of `GL (n + 1)`

For a possibly noncommutative ring `A`, an invertible matrix `a` of size `n`, a column `y` and a
row `p` of length `n`, the **corner matrices** of size `n + 1` are

  `L(a, y) = [[a, y], [0, 1]]` and `R(b, p) = [[1, p], [0, b]]`.

The block `a` of `L(a, y)` occupies the first `n` coordinates, with `y` in the last column, while
the block `b` of `R(b, p)` occupies the last `n` coordinates, with `p` in the first row; for
`n ≥ 2` the two corners overlap. They multiply by

  `L(a, y) L(b, z) = L(a b, a z + y)` and `R(a, p) R(b, q) = R(a b, q + p b)`,

and each family is a subgroup of `GL (n + 1) A`: the matrices `L(a, y)` are exactly the
invertible matrices whose last row is the last standard row, and the matrices `R(b, p)` exactly
those whose first column is the first standard column.

These matrices are the building blocks of the standard forms `L(a, y) e_{n,0}(t) R(b, p)` of
Bass, Milnor and Serre, through which a homomorphism on `GL n` satisfying their extension
conditions is extended to `GL (n + 1)`, one size at a time. The lower left entry of a standard
form is the parameter `t` of its elementary factor.

Applying a ring homomorphism `f` entrywise sends `L(a, y)` to `L(f a, f y)` and `R(b, p)` to
`R(f b, f p)`, so `L(a, y)` is congruent to the identity modulo an ideal `I` exactly when `a` is
and `y` has entries in `I` (`TauCeti.unitsMap_mapMatrix_leftCornerGL_eq_one_iff`).

## Main definitions

* `TauCeti.leftCornerGL a y`: the matrix `L(a, y) = [[a, y], [0, 1]]`.
* `TauCeti.rightCornerGL b p`: the matrix `R(b, p) = [[1, p], [0, b]]`.

## Main results

* `TauCeti.leftCornerGL_mul_leftCornerGL`, `TauCeti.rightCornerGL_mul_rightCornerGL`: the product
  formulas, and `TauCeti.leftCornerGL_inv`, `TauCeti.rightCornerGL_inv`: the inverse formulas.
* `TauCeti.leftCornerGL_inj`, `TauCeti.rightCornerGL_inj`: the blocks are determined by the
  matrix.
* `TauCeti.range_uncurry_leftCornerGL`, `TauCeti.range_uncurry_rightCornerGL`: the corner matrices
  are the invertible matrices fixing the last standard row, respectively the first standard
  column, and `TauCeti.mem_range_uncurry_leftCornerGL_iff`: the first statement, by entries.
* `TauCeti.inv_mul_mem_range_uncurry_rightCornerGL_iff`: `M⁻¹ g` is a right corner matrix exactly
  when `M` and `g` have the same first column.
* `TauCeti.coe_leftCornerGL_fin_three`, `TauCeti.coe_rightCornerGL_fin_three`: the corner matrices
  of size three, by their entries.
* `TauCeti.leftCornerGL_zero`: `L(a, 0)` is the stabilization `a ⊕ 1`, and
  `TauCeti.rightCornerGL_zero`: `R(b, 0)` is the extension `1 ⊕ b`.
* `TauCeti.transvectionUnit_succ_eq_rightCornerGL`,
  `TauCeti.transvectionUnit_castSucc_last_eq_leftCornerGL`,
  `TauCeti.transvectionUnit_zero_succ_eq_rightCornerGL`: an elementary matrix whose two indices
  avoid `0` is `R(e, 0)` for an elementary matrix `e` of size `n`, one of the last column is
  `L(1, y)`, and one of the first row is `R(1, p)`.
* `TauCeti.transvectionWeylElement_succ_eq_rightCornerGL`: the same for the signed Weyl word
  exchanging two indices other than `0`.
* `TauCeti.leftCornerGL_mem_elementarySubgroup`, `TauCeti.rightCornerGL_mem_elementarySubgroup`:
  corner matrices with an elementary block are elementary.
* `TauCeti.leftCornerGL_diagGL`, `TauCeti.rightCornerGL_diagGL`: corner matrices with a
  diagonal block are diagonal, and `TauCeti.leftCornerGL_diagGL_mulSingle`,
  `TauCeti.rightCornerGL_diagGL_mulSingle`: the case of a single diagonal entry other than `1`.
* `TauCeti.transvectionUnit_mem_of_forall_leftCornerGL`: for `n ≥ 2`, a subgroup stable under
  conjugation by elementary matrices contains all elementary matrices with parameter `t` as soon as
  it contains the corner matrices `L(e_{i,j}(t), 0)`.
* `TauCeti.leftCornerGL_one_mem`, `TauCeti.rightCornerGL_one_mem`: a subgroup that contains the
  elementary matrices of the last column, respectively the first row, contains the unipotent corner
  matrices `L(1, y)`, respectively `R(1, p)`.
* `TauCeti.leftCornerGL_map`, `TauCeti.rightCornerGL_map`,
  `TauCeti.generalLinearGroupMap_leftCornerGL`,
  `TauCeti.generalLinearGroupMap_rightCornerGL`: compatibility with ring homomorphisms, and
  `TauCeti.unitsMap_mapMatrix_leftCornerGL_eq_one_iff`,
  `TauCeti.unitsMap_mapMatrix_rightCornerGL_eq_one_iff`,
  `TauCeti.unitsMap_mapMatrix_leftCornerGL_mul_transvectionUnit_eq_one_iff`: the congruence
  conditions, and `TauCeti.leftCornerGL_mem_ker_map_quotientMk_iff`,
  `TauCeti.rightCornerGL_mem_ker_map_quotientMk_iff`,
  `TauCeti.leftCornerGL_mul_transvectionUnit_mem_ker_map_quotientMk_iff`: the same conditions
  modulo an ideal, and `TauCeti.exists_eq_mul_rightCornerGL_of_apply_zero_eq`: two matrices
  congruent to the identity with the same first column differ by such a right corner matrix.
* `Ideal.map_eq_one_of_coe_eq_leftCornerGL_one`, `Ideal.map_eq_one_of_coe_eq_rightCornerGL_one`: a
  homomorphism that kills the elementary matrices at level `I` kills the corner matrices `L(1, y)`
  and `R(1, p)` at level `I`.
* `TauCeti.det_leftCornerGL`, `TauCeti.det_rightCornerGL`: over a commutative ring the
  determinant of a corner matrix is that of its block.
* `TauCeti.coe_leftCornerGL_mul_transvectionUnit_mul_rightCornerGL_last_zero`: the lower left
  entry of `L(a, y) e_{n,0}(t) R(b, p)` is `t`, and
  `TauCeti.coe_leftCornerGL_mul_transvectionUnit_castSucc_zero`: the other entries of the first
  column of `L(a, y) e_{n,0}(t)`.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §8, Lemma 8.9.
-/

public section

open Matrix

namespace TauCeti

variable {A : Type*} [Ring A] {n : ℕ}

/-- `Fin (n + 1) ≃ Fin n ⊕ Unit`, sending the last index to the `Unit` summand. -/
private abbrev lastSplit (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit :=
  finSuccEquivLast.trans (Equiv.optionEquivSumPUnit (Fin n))

/-- `Fin (n + 1) ≃ Fin n ⊕ Unit`, sending the first index to the `Unit` summand. -/
private abbrev firstSplit (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit :=
  (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit (Fin n))

/-! ## The left corner matrices `L(a, y)` -/

/-- The **left corner matrix** `L(a, y) = [[a, y], [0, 1]]` of size `n + 1`: the invertible
matrix `a` occupies the first `n` rows and columns, the column `y` the first `n` entries of the
last column, and the last row is the last standard row. -/
def leftCornerGL (a : GL (Fin n) A) (y : Fin n → A) : GL (Fin (n + 1)) A :=
  (lastSplit n).symm.reindexGL A (upperBlockGL (replicateCol Unit y) * fromBlocksGL (a, 1))

/-- The matrix underlying `L(a, y)`, as the block matrix `[[a, y], [0, 1]]` along the splitting
of the last index. -/
private theorem coe_leftCornerGL (a : GL (Fin n) A) (y : Fin n → A) :
    (leftCornerGL a y : Matrix (Fin (n + 1)) (Fin (n + 1)) A) =
      (fromBlocks (a : Matrix (Fin n) (Fin n) A) (replicateCol Unit y) 0 1).submatrix
        (lastSplit n) (lastSplit n) := by
  rw [leftCornerGL, Equiv.coe_reindexGL, Units.val_mul, coe_upperBlockGL, coe_fromBlocksGL,
    fromBlocks_multiply]
  simp

/-- The upper left `n × n` block of `L(a, y)` is `a`. -/
@[simp]
theorem coe_leftCornerGL_castSucc_castSucc (a : GL (Fin n) A) (y : Fin n → A) (i j : Fin n) :
    (leftCornerGL a y : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i.castSucc j.castSucc =
      (a : Matrix (Fin n) (Fin n) A) i j := by
  simp [coe_leftCornerGL]

/-- The last column of `L(a, y)` starts with `y`. -/
@[simp]
theorem coe_leftCornerGL_castSucc_last (a : GL (Fin n) A) (y : Fin n → A) (i : Fin n) :
    (leftCornerGL a y : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i.castSucc (Fin.last n) = y i := by
  simp [coe_leftCornerGL]

/-- The last row of `L(a, y)` vanishes off the diagonal. -/
@[simp]
theorem coe_leftCornerGL_last_castSucc (a : GL (Fin n) A) (y : Fin n → A) (j : Fin n) :
    (leftCornerGL a y : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) j.castSucc = 0 := by
  simp [coe_leftCornerGL]

/-- The last diagonal entry of `L(a, y)` is `1`. -/
@[simp]
theorem coe_leftCornerGL_last_last (a : GL (Fin n) A) (y : Fin n → A) :
    (leftCornerGL a y : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) (Fin.last n) = 1 := by
  simp [coe_leftCornerGL]

/-- The left corner matrix `L(a, y)` of size three, by its entries. -/
theorem coe_leftCornerGL_fin_three (a : GL (Fin 2) A) (y : Fin 2 → A) :
    (leftCornerGL a y : Matrix (Fin 3) (Fin 3) A) =
      !![a 0 0, a 0 1, y 0; a 1 0, a 1 1, y 1; 0, 0, 1] := by
  ext i j
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => rw [coe_leftCornerGL_last_last]; simp
    | cast j => rw [coe_leftCornerGL_last_castSucc]; fin_cases j <;> simp
  | cast i => induction j using Fin.lastCases with
    | last => rw [coe_leftCornerGL_castSucc_last]; fin_cases i <;> simp
    | cast j => rw [coe_leftCornerGL_castSucc_castSucc]; fin_cases i <;> fin_cases j <;> simp

/-- The identity is the left corner matrix `L(1, 0)`. -/
@[simp]
theorem leftCornerGL_one_zero : leftCornerGL (1 : GL (Fin n) A) 0 = 1 := by
  simp [leftCornerGL, Prod.mk_one_one]

/-- **Product of left corner matrices:** `L(a, y) L(b, z) = L(a b, a z + y)`. -/
@[simp]
theorem leftCornerGL_mul_leftCornerGL (a b : GL (Fin n) A) (y z : Fin n → A) :
    leftCornerGL a y * leftCornerGL b z =
      leftCornerGL (a * b) ((a : Matrix (Fin n) (Fin n) A) *ᵥ z + y) := by
  rw [leftCornerGL, leftCornerGL, leftCornerGL, ← map_mul]
  congr 1
  ext : 1
  simp [fromBlocks_multiply, replicateCol_mulVec, replicateCol_add, add_comm]

/-- **Inverse of a left corner matrix:** `L(a, y)⁻¹ = L(a⁻¹, -a⁻¹ y)`. -/
@[simp]
theorem leftCornerGL_inv (a : GL (Fin n) A) (y : Fin n → A) :
    (leftCornerGL a y)⁻¹ =
      leftCornerGL a⁻¹ (-((↑a⁻¹ : Matrix (Fin n) (Fin n) A) *ᵥ y)) := by
  refine inv_eq_of_mul_eq_one_right ?_
  simp [mulVec_neg, mulVec_mulVec]

/-- The blocks of a left corner matrix are determined by the matrix. -/
@[simp]
theorem leftCornerGL_inj {a b : GL (Fin n) A} {y z : Fin n → A} :
    leftCornerGL a y = leftCornerGL b z ↔ a = b ∧ y = z := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hab, hyz⟩ ↦ hab ▸ hyz ▸ rfl⟩
  · ext i j
    simpa using congr(($h : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i.castSucc j.castSucc)
  · ext i
    simpa using congr(($h : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i.castSucc (Fin.last n))

/-- The left corner matrix `L(a, 0)` is the stabilization `a ⊕ 1`. -/
theorem leftCornerGL_zero (a : GL (Fin n) A) :
    leftCornerGL a 0 = stabilizeGL A (Nat.le_succ n) a := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [coe_stabilizeGL_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_last] <;> omega

/-- A left corner matrix with an elementary block is elementary. -/
theorem leftCornerGL_mem_elementarySubgroup {a : GL (Fin n) A}
    (ha : a ∈ elementarySubgroup (Fin n) A) (y : Fin n → A) :
    leftCornerGL a y ∈ elementarySubgroup (Fin (n + 1)) A := by
  rw [leftCornerGL, Equiv.reindexGL_mem_elementarySubgroup_iff]
  exact mul_mem (upperBlockGL_mem_elementarySubgroup _)
    (map_elementarySubgroup_le_elementarySubgroup ⟨a, ha, rfl⟩)

/-- The left corner matrices are exactly the invertible matrices whose last row is the last
standard row. -/
theorem range_uncurry_leftCornerGL :
    Set.range (Function.uncurry (leftCornerGL : GL (Fin n) A → (Fin n → A) → _)) =
      columnRowFixingSubgroup A ∅ ({Fin.last n} : Set (Fin (n + 1))) := by
  ext g
  rw [SetLike.mem_coe, mem_columnRowFixingSubgroup_iff]
  simp only [Set.mem_range, Prod.exists, Function.uncurry_apply_pair, Set.mem_empty_iff_false,
    false_imp_iff, implies_true, Set.mem_singleton_iff, forall_eq, true_and]
  constructor
  · rintro ⟨a, y, rfl⟩ j
    induction j using Fin.lastCases <;> simp [(Fin.castSucc_ne_last _).symm]
  · intro hg
    set g' := (lastSplit n).reindexGL A g
    have hg' : (g' : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) A).toBlocks₂₁ = 0 ∧
        (g' : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) A).toBlocks₂₂ = 1 := by
      constructor <;> ext i j <;>
        simp [g', toBlocks₂₁, toBlocks₂₂, hg, (Fin.castSucc_ne_last _).symm]
    refine ⟨g'.toBlocks₁₁GL hg'.1 hg'.2, fun i ↦
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i.castSucc (Fin.last n), ?_⟩
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [g', toBlocks₁₁, hg, (Fin.castSucc_ne_last _).symm]

/-- A matrix is a left corner matrix exactly when its last row is the last standard row. -/
theorem mem_range_uncurry_leftCornerGL_iff {g : GL (Fin (n + 1)) A} :
    g ∈ Set.range (Function.uncurry (leftCornerGL : GL (Fin n) A → (Fin n → A) → _)) ↔
      ∀ j, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) j =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) j := by
  simp [range_uncurry_leftCornerGL, mem_columnRowFixingSubgroup_iff]

/-! ## The right corner matrices `R(b, p)` -/

/-- The **right corner matrix** `R(b, p) = [[1, p], [0, b]]` of size `n + 1`: the invertible
matrix `b` occupies the last `n` rows and columns, the row `p` the last `n` entries of the first
row, and the first column is the first standard column. -/
def rightCornerGL (b : GL (Fin n) A) (p : Fin n → A) : GL (Fin (n + 1)) A :=
  (firstSplit n).symm.reindexGL A (fromBlocksGL (b, 1) * lowerBlockGL (replicateRow Unit p))

/-- The matrix underlying `R(b, p)`, as a block matrix along the splitting of the first index. -/
private theorem coe_rightCornerGL (b : GL (Fin n) A) (p : Fin n → A) :
    (rightCornerGL b p : Matrix (Fin (n + 1)) (Fin (n + 1)) A) =
      (fromBlocks (b : Matrix (Fin n) (Fin n) A) 0 (replicateRow Unit p) 1).submatrix
        (firstSplit n) (firstSplit n) := by
  rw [rightCornerGL, Equiv.coe_reindexGL, Units.val_mul, coe_lowerBlockGL, coe_fromBlocksGL,
    fromBlocks_multiply]
  simp

/-- The first diagonal entry of `R(b, p)` is `1`. -/
@[simp]
theorem coe_rightCornerGL_zero_zero (b : GL (Fin n) A) (p : Fin n → A) :
    (rightCornerGL b p : Matrix (Fin (n + 1)) (Fin (n + 1)) A) 0 0 = 1 := by
  simp [coe_rightCornerGL]

/-- The first row of `R(b, p)` ends with `p`. -/
@[simp]
theorem coe_rightCornerGL_zero_succ (b : GL (Fin n) A) (p : Fin n → A) (j : Fin n) :
    (rightCornerGL b p : Matrix (Fin (n + 1)) (Fin (n + 1)) A) 0 j.succ = p j := by
  simp [coe_rightCornerGL]

/-- The first column of `R(b, p)` vanishes off the diagonal. -/
@[simp]
theorem coe_rightCornerGL_succ_zero (b : GL (Fin n) A) (p : Fin n → A) (i : Fin n) :
    (rightCornerGL b p : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i.succ 0 = 0 := by
  simp [coe_rightCornerGL]

/-- The lower right `n × n` block of `R(b, p)` is `b`. -/
@[simp]
theorem coe_rightCornerGL_succ_succ (b : GL (Fin n) A) (p : Fin n → A) (i j : Fin n) :
    (rightCornerGL b p : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i.succ j.succ =
      (b : Matrix (Fin n) (Fin n) A) i j := by
  simp [coe_rightCornerGL]

/-- The right corner matrix `R(b, p)` of size three, by its entries. -/
theorem coe_rightCornerGL_fin_three (b : GL (Fin 2) A) (p : Fin 2 → A) :
    (rightCornerGL b p : Matrix (Fin 3) (Fin 3) A) =
      !![1, p 0, p 1; 0, b 0 0, b 0 1; 0, b 1 0, b 1 1] := by
  ext i j
  induction i using Fin.cases with
  | zero => induction j using Fin.cases with
    | zero => simp
    | succ j => rw [coe_rightCornerGL_zero_succ]; fin_cases j <;> simp
  | succ i => induction j using Fin.cases with
    | zero => rw [coe_rightCornerGL_succ_zero]; fin_cases i <;> simp
    | succ j => rw [coe_rightCornerGL_succ_succ]; fin_cases i <;> fin_cases j <;> simp

/-- The identity is the right corner matrix `R(1, 0)`. -/
@[simp]
theorem rightCornerGL_one_zero : rightCornerGL (1 : GL (Fin n) A) 0 = 1 := by
  simp [rightCornerGL, Prod.mk_one_one]

/-- **Product of right corner matrices:** `R(a, p) R(b, q) = R(a b, q + p b)`. -/
@[simp]
theorem rightCornerGL_mul_rightCornerGL (a b : GL (Fin n) A) (p q : Fin n → A) :
    rightCornerGL a p * rightCornerGL b q =
      rightCornerGL (a * b) (q + p ᵥ* (b : Matrix (Fin n) (Fin n) A)) := by
  rw [rightCornerGL, rightCornerGL, rightCornerGL, ← map_mul]
  congr 1
  ext : 1
  simp [fromBlocks_multiply, replicateRow_vecMul, replicateRow_add, add_comm]

/-- **Inverse of a right corner matrix:** `R(b, p)⁻¹ = R(b⁻¹, -p b⁻¹)`. -/
@[simp]
theorem rightCornerGL_inv (b : GL (Fin n) A) (p : Fin n → A) :
    (rightCornerGL b p)⁻¹ =
      rightCornerGL b⁻¹ (-(p ᵥ* (↑b⁻¹ : Matrix (Fin n) (Fin n) A))) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [rightCornerGL_mul_rightCornerGL, neg_add_cancel, mul_inv_cancel, rightCornerGL_one_zero]

/-- The blocks of a right corner matrix are determined by the matrix. -/
@[simp]
theorem rightCornerGL_inj {a b : GL (Fin n) A} {p q : Fin n → A} :
    rightCornerGL a p = rightCornerGL b q ↔ a = b ∧ p = q := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hab, hpq⟩ ↦ hab ▸ hpq ▸ rfl⟩
  · ext i j
    simpa using congr(($h : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i.succ j.succ)
  · ext j
    simpa using congr(($h : Matrix (Fin (n + 1)) (Fin (n + 1)) A) 0 j.succ)

/-- The right corner matrix `R(b, 0)` is the extension `1 ⊕ b` of `b` by the identity. -/
theorem rightCornerGL_zero (b : GL (Fin n) A) :
    rightCornerGL b 0 = (Fin.succEmb n).extendGL A b := by
  refine (Function.Embedding.extendGL_apply_eq_iff.mpr ⟨fun i j ↦ by simp, fun i j h ↦ ?_⟩).symm
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp_all [(Fin.succ_ne_zero _).symm]

/-- A right corner matrix with an elementary block is elementary. -/
theorem rightCornerGL_mem_elementarySubgroup {b : GL (Fin n) A}
    (hb : b ∈ elementarySubgroup (Fin n) A) (p : Fin n → A) :
    rightCornerGL b p ∈ elementarySubgroup (Fin (n + 1)) A := by
  rw [rightCornerGL, Equiv.reindexGL_mem_elementarySubgroup_iff]
  exact mul_mem (map_elementarySubgroup_le_elementarySubgroup ⟨b, hb, rfl⟩)
    (lowerBlockGL_mem_elementarySubgroup _)

/-- The right corner matrices are exactly the invertible matrices whose first column is the first
standard column. -/
theorem range_uncurry_rightCornerGL :
    Set.range (Function.uncurry (rightCornerGL : GL (Fin n) A → (Fin n → A) → _)) =
      columnRowFixingSubgroup A ({0} : Set (Fin (n + 1))) ∅ := by
  ext g
  rw [SetLike.mem_coe, mem_columnRowFixingSubgroup_iff]
  simp only [Set.mem_range, Prod.exists, Function.uncurry_apply_pair, Set.mem_empty_iff_false,
    false_imp_iff, implies_true, Set.mem_singleton_iff, forall_eq, and_true]
  constructor
  · rintro ⟨b, p, rfl⟩ i
    induction i using Fin.cases <;> simp [Fin.succ_ne_zero]
  · intro hg
    set g' := (firstSplit n).reindexGL A g
    have hg' : (g' : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) A).toBlocks₁₂ = 0 ∧
        (g' : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) A).toBlocks₂₂ = 1 := by
      constructor <;> ext i j <;> simp [g', toBlocks₁₂, toBlocks₂₂, hg, Fin.succ_ne_zero]
    refine ⟨affineProjection A (Fin n) Unit ⟨g', mem_affineGroup_iff.2 hg'⟩, fun j ↦
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) 0 j.succ, ?_⟩
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [g', toBlocks₁₁, hg, Fin.succ_ne_zero]

/-- `M⁻¹ g` is a right corner matrix exactly when `M` and `g` have the same first column. -/
theorem inv_mul_mem_range_uncurry_rightCornerGL_iff {M g : GL (Fin (n + 1)) A} :
    M⁻¹ * g ∈ Set.range (Function.uncurry (rightCornerGL : GL (Fin n) A → (Fin n → A) → _)) ↔
      ∀ i, (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i 0 =
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i 0 := by
  rw [range_uncurry_rightCornerGL, SetLike.mem_coe, mem_columnRowFixingSubgroup_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨fun j hj i ↦ ?_, fun i hi ↦ (Set.notMem_empty i hi).elim⟩⟩
  · have hg : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) =
        M * ((M⁻¹ * g : GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A) := by
      rw [← Units.val_mul, mul_inv_cancel_left]
    rw [hg, Matrix.mul_apply]
    simp_rw [h.1 0 (Set.mem_singleton 0)]
    rw [← Matrix.mul_apply, Matrix.mul_one]
  · rw [Set.mem_singleton_iff.1 hj, Units.val_mul, Matrix.mul_apply]
    simp_rw [← h]
    rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-! ## Elementary matrices as corner matrices -/

/-- An elementary matrix at two of the last `n` indices is the right corner matrix of the
elementary matrix of size `n` at those indices. -/
theorem transvectionUnit_succ_eq_rightCornerGL {i j : Fin n} (hij : i ≠ j) (t : A) :
    transvectionUnit (Fin.succ_injective n |>.ne hij) t =
      rightCornerGL (transvectionUnit hij t) 0 := by
  ext k l
  induction k using Fin.cases <;> induction l using Fin.cases <;>
    simp [coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply,
      Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- The signed Weyl word at two of the last `n` indices is the right corner matrix of the signed
Weyl word of size `n` at those indices. -/
theorem transvectionWeylElement_succ_eq_rightCornerGL {i j : Fin n} (hij : i ≠ j) :
    transvectionWeylElement (A := A) (Fin.succ_injective n |>.ne hij) =
      rightCornerGL (transvectionWeylElement hij) 0 := by
  rw [transvectionWeylElement_def, transvectionWeylElement_def,
    transvectionUnit_succ_eq_rightCornerGL hij, transvectionUnit_succ_eq_rightCornerGL hij.symm,
    rightCornerGL_mul_rightCornerGL, rightCornerGL_mul_rightCornerGL]
  simp

/-- An elementary matrix in the last column is a left corner matrix with identity block. -/
theorem transvectionUnit_castSucc_last_eq_leftCornerGL (i : Fin n) (t : A) :
    transvectionUnit (Fin.castSucc_ne_last i) t = leftCornerGL 1 (Pi.single i t) := by
  ext k l
  induction k using Fin.lastCases <;> induction l using Fin.lastCases <;>
    simp [coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply,
      Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, Pi.single_apply, eq_comm]

/-- An elementary matrix in the first row is a right corner matrix with identity block. -/
theorem transvectionUnit_zero_succ_eq_rightCornerGL (j : Fin n) (t : A) :
    transvectionUnit (Fin.succ_ne_zero j).symm t = rightCornerGL 1 (Pi.single j t) := by
  ext k l
  induction k using Fin.cases <;> induction l using Fin.cases <;>
    simp [coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply,
      Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Pi.single_apply, eq_comm]

/-! ## Products with corner matrices and standard forms -/

/-- Multiplying on the left by a left corner matrix does not change the last row. -/
@[simp]
theorem coe_leftCornerGL_mul_apply_last (a : GL (Fin n) A) (y : Fin n → A)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (j : Fin (n + 1)) :
    ((leftCornerGL a y : Matrix (Fin (n + 1)) (Fin (n + 1)) A) * M) (Fin.last n) j =
      M (Fin.last n) j := by
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

/-- Multiplying on the right by a right corner matrix does not change the first column. -/
@[simp]
theorem coe_mul_rightCornerGL_apply_zero (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (b : GL (Fin n) A) (p : Fin n → A) (i : Fin (n + 1)) :
    (M * (rightCornerGL b p : Matrix (Fin (n + 1)) (Fin (n + 1)) A)) i 0 = M i 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- Above its last entry, the first column of `L(a, y) e_{n,0}(t)` is `a e₀ + y t`. -/
theorem coe_leftCornerGL_mul_transvectionUnit_castSucc_zero [NeZero n] (a : GL (Fin n) A)
    (y : Fin n → A) (t : A) (k : Fin n) :
    ((leftCornerGL a y * transvectionUnit Fin.last_pos'.ne' t : GL (Fin (n + 1)) A) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) A) k.castSucc 0 =
        (a : Matrix (Fin n) (Fin n) A) k 0 + y k * t := by
  simp only [coe_mul_transvectionUnit_apply, ↓reduceIte, coe_leftCornerGL_castSucc_last]
  simpa only [Fin.castSucc_zero] using
    congrArg (· + y k * t) (coe_leftCornerGL_castSucc_castSucc a y k 0)

/-- The lower left entry of the standard form `L(a, y) e_{n,0}(t) R(b, p)` is `t`. -/
theorem coe_leftCornerGL_mul_transvectionUnit_mul_rightCornerGL_last_zero (a : GL (Fin n) A)
    (y : Fin n → A) (hn : Fin.last n ≠ 0) (t : A) (b : GL (Fin n) A) (p : Fin n → A) :
    ((leftCornerGL a y * transvectionUnit hn t * rightCornerGL b p : GL (Fin (n + 1)) A) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) 0 = t := by
  rw [Units.val_mul, Units.val_mul, coe_mul_rightCornerGL_apply_zero,
    coe_leftCornerGL_mul_apply_last]
  simp

/-! ## Diagonal matrices as corner matrices -/

/-- The left corner matrix `L(d, 0)` of a diagonal matrix `d` is diagonal, with last entry `1`. -/
theorem leftCornerGL_diagGL (u : Fin n → Aˣ) :
    leftCornerGL (GeneralLinearGroup.diagonal u) 0 =
      GeneralLinearGroup.diagonal (Fin.snoc u 1 : Fin (n + 1) → Aˣ) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [(Fin.castSucc_ne_last _).symm]

/-- The left corner matrix `L(d, 0)` of `d = diag(1, …, a, …, 1)` is the diagonal matrix with the
same entry `a` in the same position. -/
theorem leftCornerGL_diagGL_mulSingle (i : Fin n) (a : Aˣ) :
    leftCornerGL (GeneralLinearGroup.diagonal (Pi.mulSingle i a)) 0 =
      GeneralLinearGroup.diagonal (Pi.mulSingle i.castSucc a) := by
  rw [leftCornerGL_diagGL]
  congr 1
  ext j
  induction j using Fin.lastCases <;>
    simp [Pi.mulSingle_apply, Fin.castSucc_inj, (Fin.castSucc_ne_last _).symm]

/-- The right corner matrix `R(d, 0)` of a diagonal matrix `d` is diagonal, with first entry
`1`. -/
theorem rightCornerGL_diagGL (u : Fin n → Aˣ) :
    rightCornerGL (GeneralLinearGroup.diagonal u) 0 =
      GeneralLinearGroup.diagonal (Fin.cons 1 u : Fin (n + 1) → Aˣ) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [(Fin.succ_ne_zero _).symm]

/-- The right corner matrix `R(d, 0)` of `d = diag(1, …, a, …, 1)` is the diagonal matrix with the
same entry `a` in the position after. -/
theorem rightCornerGL_diagGL_mulSingle (i : Fin n) (a : Aˣ) :
    rightCornerGL (GeneralLinearGroup.diagonal (Pi.mulSingle i a)) 0 =
      GeneralLinearGroup.diagonal (Pi.mulSingle i.succ a) := by
  rw [rightCornerGL_diagGL]
  congr 1
  ext j
  induction j using Fin.cases <;>
    simp [Pi.mulSingle_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]

/-! ## Subgroups containing corner matrices -/

open scoped commutatorElement in
/-- A subgroup of `GL_{n+1}(A)`, `n ≥ 2`, that is stable under conjugation by elementary matrices
and contains the corner matrices `L(e_{i,j}(t), 0)` of the elementary matrices of size `n` with
parameter `t` contains all elementary matrices with parameter `t`, by the relation
`⁅e_{i,j}(a), e_{j,l}(b)⁆ = e_{i,l}(a b)` with an auxiliary index `j` among the first `n`. -/
theorem transvectionUnit_mem_of_forall_leftCornerGL (hn : 2 ≤ n) {H : Subgroup (GL (Fin (n + 1)) A)}
    (hE : ∀ e ∈ elementarySubgroup (Fin (n + 1)) A, ∀ h ∈ H, e * h * e⁻¹ ∈ H) {t : A}
    (hH : ∀ {i j : Fin n} (hij : i ≠ j), leftCornerGL (transvectionUnit hij t) 0 ∈ H)
    {i j : Fin (n + 1)} (hij : i ≠ j) : transvectionUnit hij t ∈ H := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hcomm {e h : GL (Fin (n + 1)) A} (he : e ∈ elementarySubgroup (Fin (n + 1)) A)
      (hh : h ∈ H) : ⁅e, h⁆ ∈ H := mul_mem (hE e he h hh) (inv_mem hh)
  -- `L(e_{i,j}(t), 0)` is the elementary matrix at the same two indices among the first `n`
  have hcast {i j : Fin n} (hij : i.castSucc ≠ j.castSucc) : transvectionUnit hij t ∈ H := by
    have hij' : i ≠ j := fun h ↦ hij (congrArg _ h)
    simpa [leftCornerGL_zero, stabilizeGL_transvectionUnit] using hH hij'
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hij.symm
    obtain ⟨l, hl⟩ := exists_ne j
    have hlj := (Fin.castSucc_injective n).ne hl
    rw [← one_mul t, ← commutatorElement_transvectionUnit (Fin.castSucc_ne_last l).symm hlj hij 1 t]
    exact hcomm (transvectionUnit_mem_elementarySubgroup _ _) (hcast hlj)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨l, hl⟩ := exists_ne i
      have hil := (Fin.castSucc_injective n).ne hl.symm
      rw [← mul_one t, ← commutatorElement_transvectionUnit hil (Fin.castSucc_ne_last l) hij t 1,
        ← commutatorElement_inv]
      exact inv_mem (hcomm (transvectionUnit_mem_elementarySubgroup _ _) (hcast hil))
    | cast j => exact hcast hij

/-- A subgroup that contains the elementary matrices `e_{i,n}(yᵢ)` of the last column contains
their product `L(1, y)`. -/
theorem leftCornerGL_one_mem {H : Subgroup (GL (Fin (n + 1)) A)} {y : Fin n → A}
    (h : ∀ i, transvectionUnit (Fin.castSucc_ne_last i) (y i) ∈ H) : leftCornerGL 1 y ∈ H := by
  rw [← Finset.univ_sum_single y]
  refine Finset.sum_induction _ (fun z ↦ leftCornerGL 1 z ∈ H) (fun z z' hz hz' ↦ ?_)
    (by simp) fun i _ ↦ by rw [← transvectionUnit_castSucc_last_eq_leftCornerGL]; exact h i
  simpa [add_comm] using mul_mem hz hz'

/-- A subgroup that contains the elementary matrices `e_{0,j+1}(pⱼ)` of the first row contains
their product `R(1, p)`. -/
theorem rightCornerGL_one_mem {H : Subgroup (GL (Fin (n + 1)) A)} {p : Fin n → A}
    (h : ∀ j, transvectionUnit (Fin.succ_ne_zero j).symm (p j) ∈ H) : rightCornerGL 1 p ∈ H := by
  rw [← Finset.univ_sum_single p]
  refine Finset.sum_induction _ (fun q ↦ rightCornerGL 1 q ∈ H) (fun q q' hq hq' ↦ ?_)
    (by simp) fun j _ ↦ by rw [← transvectionUnit_zero_succ_eq_rightCornerGL]; exact h j
  simpa [add_comm] using mul_mem hq hq'

/-! ## Change of rings -/

section Map

variable {B : Type*} [Ring B]

/-- Applying a ring homomorphism to the entries of `L(a, y)` gives `L(f a, f y)`. -/
theorem leftCornerGL_map (f : A →+* B) (a : GL (Fin n) A) (y : Fin n → A) :
    leftCornerGL (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom a) (f ∘ y) =
      Units.map (f.mapMatrix (m := Fin (n + 1))).toMonoidHom (leftCornerGL a y) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

/-- Over commutative rings, `L(f a, f y)` is the image of `L(a, y)` under
`Matrix.GeneralLinearGroup.map f`: this is `leftCornerGL_map`, stated with
`Matrix.GeneralLinearGroup.map`. -/
@[simp]
theorem generalLinearGroupMap_leftCornerGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : GL (Fin n) R) (y : Fin n → R) :
    GeneralLinearGroup.map f (leftCornerGL a y) =
      leftCornerGL (GeneralLinearGroup.map f a) (f ∘ y) :=
  (leftCornerGL_map f a y).symm

/-- Applying a ring homomorphism to the entries of `R(b, p)` gives `R(f b, f p)`. -/
theorem rightCornerGL_map (f : A →+* B) (b : GL (Fin n) A) (p : Fin n → A) :
    rightCornerGL (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom b) (f ∘ p) =
      Units.map (f.mapMatrix (m := Fin (n + 1))).toMonoidHom (rightCornerGL b p) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp

/-- Over commutative rings, `R(f b, f p)` is the image of `R(b, p)` under
`Matrix.GeneralLinearGroup.map f`: this is `rightCornerGL_map`, stated with
`Matrix.GeneralLinearGroup.map`. -/
@[simp]
theorem generalLinearGroupMap_rightCornerGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (b : GL (Fin n) R) (p : Fin n → R) :
    GeneralLinearGroup.map f (rightCornerGL b p) =
      rightCornerGL (GeneralLinearGroup.map f b) (f ∘ p) :=
  (rightCornerGL_map f b p).symm

/-- `L(a, y)` is sent to the identity by a ring homomorphism `f` exactly when `a` is and `f`
kills the entries of `y`. For the quotient map by an ideal `I`, this says that `L(a, y)` is
congruent to the identity modulo `I` exactly when `a` is and `y` has entries in `I`. -/
theorem unitsMap_mapMatrix_leftCornerGL_eq_one_iff (f : A →+* B) (a : GL (Fin n) A)
    (y : Fin n → A) :
    Units.map (f.mapMatrix (m := Fin (n + 1))).toMonoidHom (leftCornerGL a y) = 1 ↔
      Units.map (f.mapMatrix (m := Fin n)).toMonoidHom a = 1 ∧ ∀ i, f (y i) = 0 := by
  rw [← leftCornerGL_map, ← leftCornerGL_one_zero, leftCornerGL_inj, funext_iff]
  simp only [Function.comp_apply, Pi.zero_apply]

/-- `L(a, y) e_{n,0}(t)` is sent to the identity by a ring homomorphism `f` exactly when `a` is
and `f` kills `t` and the entries of `y`. For the quotient map by an ideal `I`, this says that
`L(a, y) e_{n,0}(t)` is congruent to the identity modulo `I` exactly when `a` is and `y` and `t`
have entries in `I`. -/
theorem unitsMap_mapMatrix_leftCornerGL_mul_transvectionUnit_eq_one_iff (f : A →+* B)
    (a : GL (Fin n) A) (y : Fin n → A) (hn : Fin.last n ≠ 0) (t : A) :
    Units.map (f.mapMatrix (m := Fin (n + 1))).toMonoidHom
        (leftCornerGL a y * transvectionUnit hn t) = 1 ↔
      Units.map (f.mapMatrix (m := Fin n)).toMonoidHom a = 1 ∧ (∀ i, f (y i) = 0) ∧ f t = 0 := by
  rw [map_mul, RingHom.toMonoidHom_eq_coe, RingHom.unitsMap_mapMatrix_transvectionUnit,
    ← RingHom.toMonoidHom_eq_coe]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hy, ht⟩ ↦ ?_⟩
  · have ht : f t = 0 := by
      have e := congr(($h : Matrix (Fin (n + 1)) (Fin (n + 1)) B) (Fin.last n) 0)
      rwa [Units.val_mul, ← leftCornerGL_map, coe_leftCornerGL_mul_apply_last,
        coe_transvectionUnit_apply_same, Units.val_one, Matrix.one_apply_ne hn] at e
    rw [ht, transvectionUnit_zero, mul_one, unitsMap_mapMatrix_leftCornerGL_eq_one_iff] at h
    exact ⟨h.1, h.2, ht⟩
  · rw [(unitsMap_mapMatrix_leftCornerGL_eq_one_iff f a y).2 ⟨ha, hy⟩, ht, transvectionUnit_zero,
      one_mul]

/-- `R(b, p)` is sent to the identity by a ring homomorphism `f` exactly when `b` is and `f`
kills the entries of `p`. For the quotient map by an ideal `I`, this says that `R(b, p)` is
congruent to the identity modulo `I` exactly when `b` is and `p` has entries in `I`. -/
theorem unitsMap_mapMatrix_rightCornerGL_eq_one_iff (f : A →+* B) (b : GL (Fin n) A)
    (p : Fin n → A) :
    Units.map (f.mapMatrix (m := Fin (n + 1))).toMonoidHom (rightCornerGL b p) = 1 ↔
      Units.map (f.mapMatrix (m := Fin n)).toMonoidHom b = 1 ∧ ∀ j, f (p j) = 0 := by
  rw [← rightCornerGL_map, ← rightCornerGL_one_zero, rightCornerGL_inj, funext_iff]
  simp only [Function.comp_apply, Pi.zero_apply]

end Map

/-! ## Determinants -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The determinant of `L(a, y)` is the determinant of `a`. -/
@[simp]
theorem det_leftCornerGL (a : GL (Fin n) R) (y : Fin n → R) :
    GeneralLinearGroup.det (leftCornerGL a y) = GeneralLinearGroup.det a := by
  ext
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, coe_leftCornerGL,
    det_submatrix_equiv_self, det_fromBlocks_zero₂₁]
  simp

/-- The determinant of `R(b, p)` is the determinant of `b`. -/
@[simp]
theorem det_rightCornerGL (b : GL (Fin n) R) (p : Fin n → R) :
    GeneralLinearGroup.det (rightCornerGL b p) = GeneralLinearGroup.det b := by
  ext
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, coe_rightCornerGL,
    det_submatrix_equiv_self, det_fromBlocks_zero₁₂]
  simp

end CommRing

/-! ## Congruence modulo an ideal -/

section Congruence

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- `L(a, y)` is congruent to the identity modulo `I` exactly when `a` is and `y` has entries in
`I`. -/
theorem leftCornerGL_mem_ker_map_quotientMk_iff (a : GL (Fin n) R) (y : Fin n → R) :
    leftCornerGL a y ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker ↔
      a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ∧ ∀ i, y i ∈ I := by
  simp only [MonoidHom.mem_ker, GeneralLinearGroup.map, unitsMap_mapMatrix_leftCornerGL_eq_one_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- `L(a, y) e_{n,0}(t)` is congruent to the identity modulo `I` exactly when `a` is and `y` and
`t` have entries in `I`. -/
theorem leftCornerGL_mul_transvectionUnit_mem_ker_map_quotientMk_iff (a : GL (Fin n) R)
    (y : Fin n → R) (hn : Fin.last n ≠ 0) (t : R) :
    leftCornerGL a y * transvectionUnit hn t ∈
        (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker ↔
      a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ∧ (∀ i, y i ∈ I) ∧
        t ∈ I := by
  simp only [MonoidHom.mem_ker, GeneralLinearGroup.map,
    unitsMap_mapMatrix_leftCornerGL_mul_transvectionUnit_eq_one_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- `R(b, p)` is congruent to the identity modulo `I` exactly when `b` is and `p` has entries in
`I`. -/
theorem rightCornerGL_mem_ker_map_quotientMk_iff (b : GL (Fin n) R) (p : Fin n → R) :
    rightCornerGL b p ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker ↔
      b ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ∧ ∀ j, p j ∈ I := by
  simp only [MonoidHom.mem_ker, GeneralLinearGroup.map,
    unitsMap_mapMatrix_rightCornerGL_eq_one_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- If `M` and `g` are congruent to the identity modulo `I` and have the same first column, then
`g = M R(b, p)` for a right corner matrix `R(b, p)` congruent to the identity modulo `I`. -/
theorem exists_eq_mul_rightCornerGL_of_apply_zero_eq {M g : GL (Fin (n + 1)) R}
    (hM : M ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (h : ∀ i, (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i 0 =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i 0) :
    ∃ b ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      ∃ p : Fin n → R, (∀ j, p j ∈ I) ∧ g = M * rightCornerGL b p := by
  obtain ⟨⟨b, p⟩, hbp⟩ := inv_mul_mem_range_uncurry_rightCornerGL_iff.2 h
  rw [Function.uncurry_apply_pair] at hbp
  obtain ⟨hb, hp⟩ := (rightCornerGL_mem_ker_map_quotientMk_iff I b p).1
    (hbp ▸ mul_mem (inv_mem hM) hg)
  exact ⟨b, hb, p, hp, by rw [hbp, mul_inv_cancel_left]⟩

end Congruence

end TauCeti

/-! ## Killing the corner matrices `L(1, y)` and `R(1, p)` -/

namespace Ideal

open TauCeti

variable {A : Type*} [CommRing A] {C : Type*} [MulOneClass C] {n : ℕ} {I : Ideal A}
  {κ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C}
  (hkill : ∀ {i j : Fin (n + 1)} (hij : i ≠ j) {c : A}
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker),
      (x : GL (Fin (n + 1)) A) = transvectionUnit hij c → κ x = 1)

include hkill in
/-- If `κ` kills the elementary matrices at level `I`, their image in `GL_{n+1}(A)` lies in the
image of the kernel of `κ`. -/
private theorem transvectionUnit_mem_map_ker {i j : Fin (n + 1)} (hij : i ≠ j) {c : A}
    (hc : c ∈ I) : transvectionUnit hij c ∈ κ.ker.map (Subgroup.subtype _) :=
  ⟨⟨_, transvectionUnit_mem_ker_map_quotientMk hij hc⟩, hkill hij _ rfl, rfl⟩

include hkill in
/-- If `κ` kills the elementary matrices at level `I`, it kills the left corner matrices
`L(1, y) = [[1, y], [0, 1]]` at level `I`: such a matrix is the product of the last-column
elementary matrices `e_{i,n}(yᵢ)`. -/
theorem map_eq_one_of_coe_eq_leftCornerGL_one {y : Fin n → A}
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin (n + 1)) A) = leftCornerGL 1 y) : κ x = 1 := by
  have hy := ((leftCornerGL_mem_ker_map_quotientMk_iff I 1 y).1 (hx ▸ x.property)).2
  obtain ⟨x', hx', h⟩ := leftCornerGL_one_mem fun i ↦
    transvectionUnit_mem_map_ker hkill (Fin.castSucc_ne_last i) (hy i)
  rwa [Subtype.ext (hx.trans h.symm)]

include hkill in
/-- If `κ` kills the elementary matrices at level `I`, it kills the right corner matrices
`R(1, p) = [[1, p], [0, 1]]` at level `I`: such a matrix is the product of the first-row elementary
matrices `e_{0,j+1}(pⱼ)`. -/
theorem map_eq_one_of_coe_eq_rightCornerGL_one {p : Fin n → A}
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin (n + 1)) A) = rightCornerGL 1 p) : κ x = 1 := by
  have hp := ((rightCornerGL_mem_ker_map_quotientMk_iff I 1 p).1 (hx ▸ x.property)).2
  obtain ⟨x', hx', h⟩ := rightCornerGL_one_mem fun j ↦
    transvectionUnit_mem_map_ker hkill (Fin.succ_ne_zero j).symm (hp j)
  rwa [Subtype.ext (hx.trans h.symm)]

end Ideal
