/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.Algebra.Algebra.IsUnit

/-!
# Block unipotent matrices

The block unipotent matrix `fromBlocks 1 X 0 1` (`Matrix.upperBlockGL`) acts on row vectors by
`(u, v) ↦ (u, u X + v)`, has determinant one, and its inverse transpose is the lower block unipotent
matrix of `-Xᵀ`. Forming it commutes with change of rings. The rest of this file is about these
matrices in the original coordinates.

A predicate `p` on a finite index type `n` splits the coordinates into those with `p i` and those
with `¬ p i`. For a matrix `X` with rows in the first and columns in the second set, the block
unipotent matrix `fromBlocks 1 X 0 1`, relabelled along
`{i // p i} ⊕ {i // ¬ p i} ≃ n`, is an element of `GL n R`. For `n = Fin m` and an initial segment
`p` these are the elements of the unipotent radical of a standard maximal parabolic subgroup. They
are described here without reference to the blocks.

## Main results

* `Matrix.sumElim_vecMul_upperBlockGL`, `Matrix.sumElim_vecMul_lowerBlockGL`: the action of block
  unipotent matrices on row vectors.
* `Matrix.GeneralLinearGroup.det_upperBlockGL`, `Matrix.GeneralLinearGroup.det_lowerBlockGL`: the
  determinant is one.
* `Matrix.GeneralLinearGroup.inverseTranspose_upperBlockGL`,
  `Matrix.GeneralLinearGroup.inverseTranspose_lowerBlockGL`: the inverse transpose.
* `Matrix.coe_reindexGL_sumCompl_upperBlockGL_apply`: the entries.
* `Matrix.reindexGL_sumCompl_upperBlockGL_mulVec`: the action on column vectors, and
  `Matrix.reindexGL_sumCompl_upperBlockGL_mulVec_extend`: the vectors supported on the first block
  are fixed.
* `Matrix.reindexGL_sumCompl_upperBlockGL_mem_upperUnitriangularGroup`: if the first block is an
  initial segment, the matrix is upper unitriangular.
* `TauCeti.mem_unitriangularSubgroup_iff_exists_reindexGL_upperBlockGL`: these matrices form the
  block upper unitriangular subgroup for the two blocks.
* `Matrix.reindexGL_sumCompl_upperBlockGL_eq_leftCornerGL`: if the last coordinate lies in the
  second block, the matrix is a left corner matrix.
* `Matrix.GeneralLinearGroup.map_upperBlockGL`: ring homomorphisms commute with forming block
  unipotent matrices.
* `Matrix.reindexGL_sumCompl_upperBlockGL_add_map`: translating the block by the image of a matrix
  over another ring is a left multiplication.
* `Matrix.diagonal_mul_map_reindexGL_sumCompl_upperBlockGL`: moving a diagonal matrix of powers of
  `ξ` past a block unipotent matrix multiplies the entries of the block by powers of `ξ`.
-/

public section

namespace Matrix

section RowVectors

variable {R m k : Type*} [Ring R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- Right multiplication of row vectors by `fromBlocks 1 X 0 1` maps `(u, v)` to `(u, u X + v)`. -/
theorem sumElim_vecMul_upperBlockGL (u : m → R) (v : k → R) (X : Matrix m k R) :
    Sum.elim u v ᵥ* (upperBlockGL X : Matrix (m ⊕ k) (m ⊕ k) R) = Sum.elim u (u ᵥ* X + v) := by
  rw [coe_upperBlockGL, vecMul_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [vecMul_one, vecMul_zero, add_zero]

/-- Right multiplication of row vectors by `fromBlocks 1 0 Y 1` maps `(u, v)` to `(u + v Y, v)`. -/
theorem sumElim_vecMul_lowerBlockGL (u : m → R) (v : k → R) (Y : Matrix k m R) :
    Sum.elim u v ᵥ* (lowerBlockGL Y : Matrix (m ⊕ k) (m ⊕ k) R) = Sum.elim (u + v ᵥ* Y) v := by
  rw [coe_lowerBlockGL, vecMul_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [vecMul_one, vecMul_zero, zero_add]

end RowVectors

section CommRing

variable {R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- A block unipotent matrix `fromBlocks 1 X 0 1` has determinant one. -/
@[simp]
theorem GeneralLinearGroup.det_upperBlockGL (X : Matrix m k R) : det (upperBlockGL X) = 1 :=
  Units.ext (by simp)

/-- A block unipotent matrix `fromBlocks 1 0 Y 1` has determinant one. -/
@[simp]
theorem GeneralLinearGroup.det_lowerBlockGL (Y : Matrix k m R) : det (lowerBlockGL Y) = 1 :=
  Units.ext (by simp)

/-- The inverse transpose of `fromBlocks 1 X 0 1` is `fromBlocks 1 0 (-Xᵀ) 1`. -/
theorem GeneralLinearGroup.inverseTranspose_upperBlockGL (X : Matrix m k R) :
    inverseTranspose (upperBlockGL X) = lowerBlockGL (-Xᵀ) :=
  Units.ext (by simp [fromBlocks_transpose])

/-- The inverse transpose of `fromBlocks 1 0 Y 1` is `fromBlocks 1 (-Yᵀ) 0 1`. -/
theorem GeneralLinearGroup.inverseTranspose_lowerBlockGL (Y : Matrix k m R) :
    inverseTranspose (lowerBlockGL Y) = upperBlockGL (-Yᵀ) :=
  Units.ext (by simp [fromBlocks_transpose])

end CommRing

section Ring

variable {R n : Type*} [Ring R] [Fintype n] [DecidableEq n] (p : n → Prop) [DecidablePred p]
  (X : Matrix {i // p i} {i // ¬ p i} R)

/-- The entries of the block unipotent matrix `fromBlocks 1 X 0 1`, relabelled along
`{i // p i} ⊕ {i // ¬ p i} ≃ n`: those of `X` in the rows with `p i` and the columns with `¬ p j`,
and those of the identity matrix elsewhere. -/
theorem coe_reindexGL_sumCompl_upperBlockGL_apply (i j : n) :
    ((Equiv.sumCompl p).reindexGL R (upperBlockGL X) : Matrix n n R) i j =
      if h : p i ∧ ¬ p j then X ⟨i, h.1⟩ ⟨j, h.2⟩ else (1 : Matrix n n R) i j := by
  rw [Equiv.coe_reindexGL, coe_upperBlockGL]
  by_cases hi : p i <;> by_cases hj : p j
  · simp [hi, hj, Matrix.one_apply]
  · simp [hi, hj]
  · have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [hi, hj, hij]
  · simp [hi, hj, Matrix.one_apply]

/-- The block unipotent matrix `fromBlocks 1 X 0 1`, relabelled along
`{i // p i} ⊕ {i // ¬ p i} ≃ n`, adds `X v₂` to the coordinates with `p i` of a vector `v`, where
`v₂` consists of the coordinates of `v` with `¬ p i`. -/
theorem reindexGL_sumCompl_upperBlockGL_mulVec (v : n → R) :
    ((Equiv.sumCompl p).reindexGL R (upperBlockGL X) : Matrix n n R) *ᵥ v =
      v + Function.extend Subtype.val (X *ᵥ fun j ↦ v j) 0 := by
  rw [Equiv.coe_reindexGL, coe_upperBlockGL, submatrix_mulVec_equiv]
  ext i
  by_cases h : p i <;>
    simp [h, Function.extend_val_apply, fromBlocks_mulVec, Function.comp_def]

/-- The block unipotent matrix `fromBlocks 1 X 0 1`, relabelled along
`{i // p i} ⊕ {i // ¬ p i} ≃ n`, fixes the vectors supported on the coordinates with `p i`. -/
theorem reindexGL_sumCompl_upperBlockGL_mulVec_extend (z : {i // p i} → R) :
    ((Equiv.sumCompl p).reindexGL R (upperBlockGL X) : Matrix n n R) *ᵥ
      Function.extend Subtype.val z 0 = Function.extend Subtype.val z 0 := by
  have h : (fun j : {i // ¬ p i} ↦ Function.extend Subtype.val z 0 j.val) = 0 :=
    funext fun j ↦ Function.extend_val_apply' j.property
  rw [reindexGL_sumCompl_upperBlockGL_mulVec, h, mulVec_zero, Function.extend_zero, add_zero]

/-- If the coordinates with `p i` form an initial segment of a linear order, the block unipotent
matrix `fromBlocks 1 X 0 1`, relabelled along `{i // p i} ⊕ {i // ¬ p i} ≃ n`, is upper
unitriangular. -/
theorem reindexGL_sumCompl_upperBlockGL_mem_upperUnitriangularGroup {n : Type*} [Fintype n]
    [LinearOrder n] {p : n → Prop} [DecidablePred p] (hp : ∀ i j, i ≤ j → p j → p i)
    (X : Matrix {i // p i} {i // ¬ p i} R) :
    (Equiv.sumCompl p).reindexGL R (upperBlockGL X) ∈ TauCeti.upperUnitriangularGroup n R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_def]
  refine ⟨fun i j (hji : j < i) ↦ ?_, fun i ↦ ?_⟩ <;> rw [coe_reindexGL_sumCompl_upperBlockGL_apply]
  · rw [dite_eq_right fun h ↦ h.2 (hp j i hji.le h.1), one_apply_ne hji.ne']
  · rw [dite_eq_right fun h ↦ h.2 h.1, one_apply_eq]

/-- If the last coordinate lies in the second block, the block unipotent matrix
`fromBlocks 1 X 0 1`, relabelled along `{i // p i} ⊕ {i // ¬ p i} ≃ Fin (m + 1)`, is the left corner
matrix `L(a, y)`, where `a` and `y` have the entries of its first `m` rows. -/
theorem reindexGL_sumCompl_upperBlockGL_eq_leftCornerGL {m : ℕ} {p : Fin (m + 1) → Prop}
    [DecidablePred p] (hp : ¬ p (Fin.last m)) (X : Matrix {i // p i} {i // ¬ p i} R)
    {a : GL (Fin m) R} {y : Fin m → R}
    (ha : ∀ i j, a i j = if h : p i.castSucc ∧ ¬ p j.castSucc then X ⟨_, h.1⟩ ⟨_, h.2⟩ else
      (1 : Matrix (Fin m) (Fin m) R) i j)
    (hy : ∀ i, y i = if h : p i.castSucc then X ⟨_, h⟩ ⟨_, hp⟩ else 0) :
    (Equiv.sumCompl p).reindexGL R (upperBlockGL X) = TauCeti.leftCornerGL a y := by
  ext i j
  rw [coe_reindexGL_sumCompl_upperBlockGL_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [hp, ha, hy, Matrix.one_apply, (Fin.castSucc_ne_last _).symm]

end Ring

section Map

variable {R S m k : Type*} [CommRing R] [CommRing S] [Fintype m] [DecidableEq m] [Fintype k]
  [DecidableEq k]

/-- Applying a ring homomorphism `f` to the entries of the block unipotent matrix
`fromBlocks 1 X 0 1` gives the block unipotent matrix of `f X`. -/
@[simp]
theorem GeneralLinearGroup.map_upperBlockGL (f : R →+* S) (X : Matrix m k R) :
    map f (upperBlockGL X) = upperBlockGL (X.map f) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply, apply_ite f]

/-- For a ring homomorphism `f : R →+* S`, translating the block `X` over `S` of a block unipotent
matrix by the image of a block `T` over `R` is left multiplication by the image of the block
unipotent matrix of `T`. -/
theorem reindexGL_sumCompl_upperBlockGL_add_map (f : R →+* S) (p : m → Prop) [DecidablePred p]
    (X : Matrix {i // p i} {i // ¬ p i} S) (T : Matrix {i // p i} {i // ¬ p i} R) :
    (Equiv.sumCompl p).reindexGL S (upperBlockGL (X + T.map f)) =
      GeneralLinearGroup.map f ((Equiv.sumCompl p).reindexGL R (upperBlockGL T)) *
        (Equiv.sumCompl p).reindexGL S (upperBlockGL X) := by
  simp [add_comm X]

/-- Let `ξ : R` be invertible in the `R`-algebra `S`. Moving the matrix `diag(ξ ^ l)` over `S` past
the image of a block unipotent matrix over `R` multiplies the entry `X i j` of the block by
`ξ ^ (l i - l j)`. If `l j ≤ l i` for all nonzero entries, then the new block is again over `R`. -/
theorem diagonal_mul_map_reindexGL_sumCompl_upperBlockGL [Algebra R S] {ξ : R}
    (hξ : IsUnit (algebraMap R S ξ)) {l : m → ℤ} {p : m → Prop} [DecidablePred p]
    {X : Matrix {i // p i} {i // ¬ p i} R} (hX : ∀ i j, X i j ≠ 0 → l j ≤ l i) :
    GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ l i) *
        GeneralLinearGroup.map (algebraMap R S)
          ((Equiv.sumCompl p).reindexGL R (upperBlockGL X)) =
      GeneralLinearGroup.map (algebraMap R S) ((Equiv.sumCompl p).reindexGL R
        (upperBlockGL (of fun i j ↦ ξ ^ (l i - l j).toNat * X i j))) *
          GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ l i) := by
  ext i j
  simp only [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_diagonal_apply, diagonal_mul,
    mul_diagonal, GeneralLinearGroup.map_apply, coe_reindexGL_sumCompl_upperBlockGL_apply]
  split_ifs with h
  · by_cases h₀ : X ⟨i, h.1⟩ ⟨j, h.2⟩ = 0
    · simp [h₀]
    · rw [IsUnit.val_unit_zpow_eq_mul_algebraMap_pow_of_le hξ (hX _ _ h₀), of_apply, map_mul]
      ring
  · by_cases hij : i = j
    · simp [hij, mul_comm]
    · simp [Matrix.one_apply_ne hij]

end Map

end Matrix

namespace TauCeti

open Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The matrices `fromBlocks 1 X 0 1`, relabelled along `{i // p i} ⊕ {i // ¬ p i} ≃ n`, are the
block upper unitriangular matrices for the two blocks, the one with `p i` first. -/
theorem mem_unitriangularSubgroup_iff_exists_reindexGL_upperBlockGL (p : n → Prop) [DecidablePred p]
    {g : GL n R} : g ∈ unitriangularSubgroup (fun i ↦ decide (¬ p i)) R ↔
      ∃ X : Matrix {i // p i} {i // ¬ p i} R,
        (Equiv.sumCompl p).reindexGL R (upperBlockGL X) = g := by
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le]
  refine ⟨fun h ↦ ⟨.of fun i j ↦ g i j, ?_⟩, ?_⟩
  · ext i j
    rw [coe_reindexGL_sumCompl_upperBlockGL_apply]
    split_ifs with hij
    · rfl
    · exact (h i j (by by_cases hi : p i <;> by_cases hj : p j <;> simp_all)).symm
  · rintro ⟨X, rfl⟩ i j hij
    rw [coe_reindexGL_sumCompl_upperBlockGL_apply, dite_eq_right fun h ↦ absurd hij ?_]
    rw [decide_eq_false (not_not.2 h.1), decide_eq_true h.2]
    decide

end TauCeti
