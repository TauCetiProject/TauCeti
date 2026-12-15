/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Degree components of rectangular matrices

For coordinate modules graded by integers, the component of a matrix of degree `d` is the
matrix obtained by keeping just the entries that shift degree by `d`. If two submodules
are stable under projection onto the individual grades, each degree component of a matrix
carrying one to the other also carries one to the other. The submodules can be over a smaller
coefficient ring than the matrix entries, as in applications to integral lattices.

`ofGradeBlocks` assembles a matrix from blocks at a fixed grade gap. The file also gives
formulas for a block of a product with a block triangular matrix when the other factor
vanishes below a grade gap. In these formulas the triangular factor contributes only a
diagonal block.

The degree-component preservation argument follows `New.Grading.mulVec_mem_of_homogeneous`
in `New/UpperBound/Seesaw/Frequency.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Frequency.lean
-/

public section

namespace Matrix

open Set

variable {ι κ A : Type*}

/-- Keep the entries of `M` taking source degree `p` to target degree `p + d`. -/
def degreeComponent [Zero A] (M : Matrix κ ι A) (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) :
    Matrix κ ι A :=
  of fun i j ↦ if dst i = src j + d then M i j else 0

/-- Entry formula for the degree component. -/
@[simp] theorem degreeComponent_apply [Zero A] (M : Matrix κ ι A) (src : ι → ℤ)
    (dst : κ → ℤ) (d : ℤ) (i : κ) (j : ι) :
    M.degreeComponent src dst d i j = if dst i = src j + d then M i j else 0 := (rfl)

/-- Every degree component of the zero matrix is zero. -/
@[simp] theorem degreeComponent_zero [Zero A] (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) :
    (0 : Matrix κ ι A).degreeComponent src dst d = 0 := by
  ext i j
  simp

/-- Taking a degree component commutes with matrix addition. -/
@[simp] theorem degreeComponent_add [AddZeroClass A] (M N : Matrix κ ι A) (src : ι → ℤ)
    (dst : κ → ℤ) (d : ℤ) :
    (M + N).degreeComponent src dst d = M.degreeComponent src dst d +
      N.degreeComponent src dst d := by
  ext i j
  by_cases h : dst i = src j + d <;> simp [h]

/-- Taking a degree component commutes with scalar multiplication. -/
@[simp] theorem degreeComponent_smul {R : Type*} [Zero A] [SMulZeroClass R A] (r : R)
    (M : Matrix κ ι A) (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) :
    (r • M).degreeComponent src dst d = r • M.degreeComponent src dst d := by
  ext i j
  by_cases h : dst i = src j + d <;> simp [h]

/-- Taking the same degree component twice leaves it unchanged. -/
@[simp] theorem degreeComponent_degreeComponent [Zero A] (M : Matrix κ ι A) (src : ι → ℤ)
    (dst : κ → ℤ) (d : ℤ) :
    (M.degreeComponent src dst d).degreeComponent src dst d = M.degreeComponent src dst d := by
  ext i j
  by_cases h : dst i = src j + d <;> simp [h]

/-- The degree component is determined by the entries in that degree and is zero elsewhere. -/
theorem degreeComponent_eq_iff [Zero A] {M B : Matrix κ ι A} {src : ι → ℤ} {dst : κ → ℤ}
    {d : ℤ} : M.degreeComponent src dst d = B ↔
    (∀ i j, dst i = src j + d → M i j = B i j) ∧
      (∀ i j, dst i ≠ src j + d → B i j = 0) := by
  constructor
  · intro h
    exact ⟨fun i j hij ↦ by simpa [hij] using congrArg (fun C : Matrix κ ι A ↦ C i j) h,
      fun i j hij ↦ by simpa [hij] using (congrArg (fun C : Matrix κ ι A ↦ C i j) h).symm⟩
  · rintro ⟨heq, hzero⟩
    ext i j
    by_cases hij : dst i = src j + d
    · simpa [hij] using heq i j hij
    · simpa [hij] using (hzero i j hij).symm

/-- Assemble the blocks whose column grade exceeds their row grade by `d`, with zeros
at all other entries. -/
def ofGradeBlocks [Zero A] (row : κ → ℤ) (col : ι → ℤ) (d : ℤ)
    (X : (a : ℤ) → Matrix {i // row i = a} {j // col j = a + d} A) : Matrix κ ι A :=
  Matrix.of fun i j ↦
    if h : col j - row i = d then X (row i) ⟨i, rfl⟩ ⟨j, by omega⟩ else 0

/-- On the prescribed grade, the assembly recovers the corresponding block entry. -/
@[simp]
theorem ofGradeBlocks_apply_of_eq [Zero A] (row : κ → ℤ) (col : ι → ℤ) (d : ℤ)
    (X : (a : ℤ) → Matrix {i // row i = a} {j // col j = a + d} A) {i : κ} {j : ι}
    (h : col j - row i = d) :
    ofGradeBlocks row col d X i j = X (row i) ⟨i, rfl⟩ ⟨j, by omega⟩ := by
  simp only [ofGradeBlocks, Matrix.of_apply, dite_eq_left h]

/-- Outside the prescribed grade, the assembled matrix vanishes. -/
@[simp]
theorem ofGradeBlocks_apply_of_ne [Zero A] (row : κ → ℤ) (col : ι → ℤ) (d : ℤ)
    (X : (a : ℤ) → Matrix {i // row i = a} {j // col j = a + d} A) {i : κ} {j : ι}
    (h : col j - row i ≠ d) : ofGradeBlocks row col d X i j = 0 := by
  simp only [ofGradeBlocks, Matrix.of_apply, dite_eq_right h]

/-- Restricting the assembled matrix to the prescribed pair of grades recovers that block. -/
@[simp]
theorem ofGradeBlocks_toBlock [Zero A] (row : κ → ℤ) (col : ι → ℤ) (d : ℤ)
    (X : (a : ℤ) → Matrix {i // row i = a} {j // col j = a + d} A) (a : ℤ) :
    (ofGradeBlocks row col d X).toBlock (fun i ↦ row i = a) (fun j ↦ col j = a + d) = X a := by
  ext i j
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have h : col j - row i = d := by omega
  rw [Matrix.toBlock_apply, ofGradeBlocks_apply_of_eq row col d X h]
  subst a
  rfl

section Mul

variable {ν : Type*} [Fintype ν] [NonUnitalNonAssocSemiring A]

/-- On the block at grade gap `n - m`, right multiplication of a matrix vanishing below
that gap by a block triangular matrix uses only the latter's diagonal block at `n`. -/
theorem BlockTriangular.toBlock_mul_of_left_support {row : κ → ℤ} {col : ν → ℤ}
    {D : Matrix κ ν A} {B : Matrix ν ν A} (hB : B.BlockTriangular col) (m n : ℤ)
    (hD : ∀ i j, col j - row i < n - m → D i j = 0) :
    (D * B).toBlock (fun i ↦ row i = m) (fun j ↦ col j = n) =
      D.toBlock (fun i ↦ row i = m) (fun j ↦ col j = n) * B.toSquareBlock col n := by
  refine toBlock_mul_of_mul_eq_zero D B _ (fun j ↦ col j = n) _ fun i k j hi hk hj ↦ ?_
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [hD i k (by omega), zero_mul]
  · rw [hB (by omega : col j < col k), mul_zero]

/-- On the block at grade gap `n - m`, left multiplication of a matrix vanishing below
that gap by a block triangular matrix uses only the latter's diagonal block at `m`. -/
theorem BlockTriangular.toBlock_mul_of_right_support {row : ν → ℤ} {col : ι → ℤ}
    {B : Matrix ν ν A} {D : Matrix ν ι A} (hB : B.BlockTriangular row) (m n : ℤ)
    (hD : ∀ i j, col j - row i < n - m → D i j = 0) :
    (B * D).toBlock (fun i ↦ row i = m) (fun j ↦ col j = n) =
      B.toSquareBlock row m * D.toBlock (fun i ↦ row i = m) (fun j ↦ col j = n) := by
  refine toBlock_mul_of_mul_eq_zero B D _ (fun j ↦ row j = m) _ fun i k j hi hk hj ↦ ?_
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [hB (by omega : row k < row i), zero_mul]
  · rw [hD k j (by omega), mul_zero]

end Mul

/-- Applying the degree component is the sum of the maps from a source grade `p` to the
corresponding target grade `p + d`. Only the grades present in the source are needed. -/
theorem degreeComponent_mulVec [NonUnitalNonAssocSemiring A] [Fintype ι]
    (M : Matrix κ ι A) (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) (v : ι → A) :
    M.degreeComponent src dst d *ᵥ v = ∑ p ∈ Finset.univ.image src,
      (dst ⁻¹' {p + d}).indicator (M *ᵥ (src ⁻¹' {p}).indicator v) := by
  classical
  ext i
  simp only [mulVec_apply_eq_sum, degreeComponent_apply, Finset.sum_apply, indicator_apply,
    mem_preimage, mem_singleton_iff]
  have hsum : (∑ p ∈ Finset.univ.image src,
      if dst i = p + d then ∑ j, M i j * (if src j = p then v j else 0) else 0) =
      ∑ p ∈ Finset.univ.image src, ∑ j,
        if dst i = p + d then M i j * (if src j = p then v j else 0) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : dst i = p + d <;> simp only [h, ite_true, ite_false, Finset.sum_const_zero]
  rw [hsum, Finset.sum_comm (s := Finset.univ.image src)]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (if dst i = src j + d then M i j else 0) * v j =
        if dst i = src j + d then M i j * v j else 0 := by split <;> simp_all
    _ = ∑ p ∈ Finset.univ.image src,
        if dst i = p + d then M i j * (if src j = p then v j else 0) else 0 := by
      symm
      rw [Finset.sum_eq_single (src j)]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · exact fun hp ↦ (hp (Finset.mem_image_of_mem src (Finset.mem_univ j))).elim

/-- If a matrix carries `L` into `L'` and both are closed under projection onto each grade, then
so does each degree component of the matrix. -/
theorem mapsTo_degreeComponent_mulVec {R : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [Fintype ι] (M : Matrix κ ι A) {src : ι → ℤ} {dst : κ → ℤ}
    {L : Submodule R (ι → A)} {L' : Submodule R (κ → A)}
    (hM : MapsTo (M *ᵥ ·) L L')
    (hL : ∀ p : ℤ, MapsTo (fun v : ι → A ↦ (src ⁻¹' {p}).indicator v) L L)
    (hL' : ∀ p : ℤ, MapsTo (fun v : κ → A ↦ (dst ⁻¹' {p}).indicator v) L' L') (d : ℤ) :
    MapsTo (M.degreeComponent src dst d *ᵥ ·) L L' := by
  intro v hv
  simpa only [SetLike.mem_coe, degreeComponent_mulVec] using
    L'.sum_mem (t := Finset.univ.image src) (fun p _ ↦ hL' (p + d) (hM (hL p hv)))

end Matrix
