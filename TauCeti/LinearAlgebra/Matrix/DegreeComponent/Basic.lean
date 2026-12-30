/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
diagonal block. In `B * M * C` with block triangular `B` and `C`, each entry depends on `M` only
through rows with larger or equal block labels and columns with smaller or equal block labels
(`Matrix.BlockTriangular.mul_mul_apply_congr`).

Taking degree components is multiplicative on matrices whose entries vanish below the degrees
taken (`Matrix.degreeComponent_mul`). It commutes with the conjugate transpose, which negates
and exchanges the source and target degree functions and keeps the component degree `d`
(`Matrix.degreeComponent_conjTranspose`). In particular, when an invertible
`G` and its inverse vanish on the entries of positive, respectively negative, total weight, the
part of `G⁻¹` between opposite weights inverts that of `G`
(`Matrix.degreeComponent_nonsing_inv_mul_degreeComponent`).

A degree component commutes with the grade projections, carrying the part of a vector in source
grade `p` to the part of its image in target grade `p + d`
(`Matrix.degreeComponent_mulVec_indicator`), and with zero-preserving maps applied to the entries
(`Matrix.degreeComponent_map`).

## Attribution

The degree-component preservation argument follows `New.Grading.mulVec_mem_of_homogeneous`
in `New/UpperBound/Seesaw/Frequency.lean` of [lsernau/grh-lean][short-proof].

`Matrix.degreeComponent_one`, `Matrix.degreeComponent_mul` and
`Matrix.degreeComponent_conjTranspose` are adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `grh/src/Lib/Weil/Periods/GradedLattice.lean`,
declarations `New.degreeZeroPart_one`, `New.degreeZeroPart_mul`,
`New.degreeZeroPart_conjTranspose`.

`Matrix.degreeComponent_mulVec_indicator` is adapted from leanprover-community/riemann-hypothesis
(at commit bc0e48a9c6, Apache 2.0, descending from grh-lean), file
`src/Lib/Weil/Periods/GradedLattice.lean`, declaration
`New.Grading.degreeZeroPart_mulVec_gradeProj`.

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

/-- Taking a degree component commutes with applying a zero-preserving map to the entries. -/
@[simp] theorem degreeComponent_map [Zero A] {B F : Type*} [Zero B] [FunLike F A B]
    [ZeroHomClass F A B] (f : F) (M : Matrix κ ι A) (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) :
    (M.map f).degreeComponent src dst d = (M.degreeComponent src dst d).map f := by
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

/-- If `B` and `C` are block triangular, the entry `(i, j)` of `B * M * C` depends only on `M`
in rows whose block labels are at least that of `i` and columns whose block labels are at most
that of `j`. If `M` and `N` agree on these entries, the product entries agree. -/
theorem BlockTriangular.mul_mul_apply_congr {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Fintype κ] [Fintype ι] [NonUnitalNonAssocSemiring A] {row : κ → α} {col : ι → β}
    {B : Matrix κ κ A} {C : Matrix ι ι A} (hB : B.BlockTriangular row)
    (hC : C.BlockTriangular col) {M N : Matrix κ ι A} {i : κ} {j : ι}
    (hMN : ∀ k l, row i ≤ row k → col l ≤ col j → M k l = N k l) :
    (B * M * C) i j = (B * N * C) i j := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases le_or_gt (col l) (col j) with hl | hl
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases le_or_gt (row i) (row k) with hk | hk
    · rw [hMN k l hk hl]
    · rw [hB hk, zero_mul, zero_mul]
  · rw [hC hl, mul_zero, mul_zero]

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

/-- If `D i j = 0` wherever `col j - row i < n - m`, then the `(m, n)` block of
`D.map f * B` is the mapped `(m, n)` block of `D` times `B.toSquareBlock col n`. -/
theorem BlockTriangular.toBlock_map_mul_of_left_support {S : Type*} [Zero S]
    {row : κ → ℤ} {col : ν → ℤ} {D : Matrix κ ν S} {B : Matrix ν ν A}
    (hB : B.BlockTriangular col) (f : S → A) (hf : f 0 = 0) (m n : ℤ)
    (hD : ∀ i j, col j - row i < n - m → D i j = 0) :
    (D.map f * B).toBlock (fun i ↦ row i = m) (fun j ↦ col j = n) =
      (D.toBlock (fun i ↦ row i = m) (fun j ↦ col j = n)).map f * B.toSquareBlock col n := by
  have hmap (i j) (h : col j - row i < n - m) : D.map f i j = 0 := by
    rw [Matrix.map_apply, hD i j h, hf]
  rw [hB.toBlock_mul_of_left_support m n hmap]
  exact congrArg (· * _) (Matrix.submatrix_map _ _ _ _)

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

/-- If `D` vanishes where `μ j - ν i < n - m`, then the `(m, n)` block of
`D.map ρ * A - B * D` uses only the corresponding block of `D` and the diagonal blocks
of `A` at `n` and `B` at `m`. -/
theorem toBlock_map_mul_sub_mul {ι κ L : Type*} [NonUnitalNonAssocSemiring L] [Sub L]
    [Fintype ι] [Fintype κ] (ρ : L → L) (hρ : ρ 0 = 0) {μ : ι → ℤ} {ν : κ → ℤ}
    (m n : ℤ) {A : Matrix ι ι L} {B : Matrix κ κ L} {D : Matrix κ ι L}
    (hA : A.BlockTriangular μ) (hB : B.BlockTriangular ν)
    (hD : ∀ i j, μ j - ν i < n - m → D i j = 0) :
    (D.map ρ * A - B * D).toBlock (fun i ↦ ν i = m) (fun j ↦ μ j = n) =
      (D.toBlock (fun i ↦ ν i = m) (fun j ↦ μ j = n)).map ρ * A.toSquareBlock μ n -
        B.toSquareBlock ν m * D.toBlock (fun i ↦ ν i = m) (fun j ↦ μ j = n) := by
  simpa only [Matrix.toBlock_def, Matrix.submatrix_sub, Pi.sub_apply] using
    congrArg₂ (· - ·) (hA.toBlock_map_mul_of_left_support ρ hρ m n hD)
      (hB.toBlock_mul_of_right_support m n hD)

end Mul

/-- The degree `0` component of the identity matrix, for equal source and target degrees, is the
identity matrix. -/
@[simp] theorem degreeComponent_one [DecidableEq ι] [Zero A] [One A] (deg : ι → ℤ) :
    (1 : Matrix ι ι A).degreeComponent deg deg 0 = 1 := by
  ext i j
  obtain rfl | h := eq_or_ne i j <;> simp [one_apply_ne, *]

/-- **Degree components are multiplicative** on matrices vanishing below the degrees taken: if
`M` has no entries of degree below `d` and `N` none below `d'`, the component of `M * N` of degree
`d + d'` is the product of the components of degrees `d` and `d'`. -/
theorem degreeComponent_mul {μ : Type*} [Fintype μ] [NonUnitalNonAssocSemiring A]
    {src : ι → ℤ} {mid : μ → ℤ} {dst : κ → ℤ} {d d' : ℤ} {M : Matrix κ μ A}
    {N : Matrix μ ι A} (hM : ∀ i l, dst i < mid l + d → M i l = 0)
    (hN : ∀ l j, mid l < src j + d' → N l j = 0) :
    (M * N).degreeComponent src dst (d + d') =
      M.degreeComponent mid dst d * N.degreeComponent src mid d' := by
  ext i j
  -- a nonzero term has `src j + d' ≤ mid l ≤ dst i - d`, forced to be equalities
  have h_term (l : μ) : (if dst i = src j + (d + d') then M i l * N l j else 0) =
      M.degreeComponent mid dst d i l * N.degreeComponent src mid d' l j := by
    grind [degreeComponent_apply, zero_mul, mul_zero]
  rw [degreeComponent_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_congr rfl
    fun l _ ↦ h_term l, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- Taking a degree component commutes with the conjugate transpose, the source and target
degrees being negated and exchanged. -/
theorem degreeComponent_conjTranspose [AddMonoid A] [StarAddMonoid A] (M : Matrix κ ι A)
    (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) :
    Mᴴ.degreeComponent (-dst) (-src) d = (M.degreeComponent src dst d)ᴴ := by
  ext j i
  by_cases h : dst i = src j + d
  · simp [h]
  · have h' : ¬-src j = -dst i + d := by omega
    simp [h, h']

/-- Let `G` be invertible, give the indices weights `w`, and let the entries of `G` vanish where
`w i + w j > 0` and those of `G⁻¹` where `w i + w j < 0`. Then the part of `G⁻¹` between opposite
weights inverts the part of `G` between opposite weights. -/
theorem degreeComponent_nonsing_inv_mul_degreeComponent [Fintype ι] [DecidableEq ι] [CommRing A]
    {G : Matrix ι ι A} (hdet : IsUnit G.det) {w : ι → ℤ}
    (hG_zero : ∀ i j, 0 < w i + w j → G i j = 0)
    (hG_inv_zero : ∀ i j, w i + w j < 0 → G⁻¹ i j = 0) :
    G⁻¹.degreeComponent (-w) w 0 * G.degreeComponent w (-w) 0 = 1 := by
  have := degreeComponent_mul (d := 0) (d' := 0) (src := w) (mid := -w) (dst := w)
    (fun i l h ↦ hG_inv_zero i l (by simp only [Pi.neg_apply] at h; omega))
    (fun l j h ↦ hG_zero l j (by simp only [Pi.neg_apply] at h; omega))
  rwa [add_zero, nonsing_inv_mul G hdet, degreeComponent_one, eq_comm] at this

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

/-- A degree component carries the part of `v` in source grade `p` to the part in target grade
`p + d` of its image of `v`. -/
theorem degreeComponent_mulVec_indicator [NonUnitalNonAssocSemiring A] [Fintype ι]
    (M : Matrix κ ι A) (src : ι → ℤ) (dst : κ → ℤ) (d p : ℤ) (v : ι → A) :
    M.degreeComponent src dst d *ᵥ (src ⁻¹' {p}).indicator v =
      (dst ⁻¹' {p + d}).indicator (M.degreeComponent src dst d *ᵥ v) := by
  ext i
  by_cases hi : dst i = p + d
  · rw [indicator_of_mem (by simpa using hi)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : src j = p
    · rw [indicator_of_mem (by simpa using hj)]
    · simp [indicator_of_notMem (by simpa using hj : j ∉ src ⁻¹' {p}),
        show dst i ≠ src j + d by omega]
  · rw [indicator_of_notMem (by simpa using hi), mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : src j = p
    · simp [show dst i ≠ src j + d by omega]
    · rw [indicator_of_notMem (by simpa using hj), mul_zero]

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
