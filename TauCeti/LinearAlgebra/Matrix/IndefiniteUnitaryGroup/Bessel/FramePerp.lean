/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Matrix.Determinant.FrameGram

/-!
# The orthogonal complement of two Bessel frames

A frame and its translate impose simultaneous orthogonality conditions on the ambient space.
A nonzero discriminant of the frame products forces the two frames to span a nondegenerate
direct sum. The common orthogonal complement then projects isometrically onto a codimension-one
subspace of the positive middle block.

The frame comparison is from `New/Spanning/Unfolding/TermStructure.lean`
(`New.Filling.disjoint_colSpan_frameImage`, `New.Filling.finrank_linkedX₀_add_one`) in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open Matrix Module

namespace TauCeti

variable {κ : Type*} [DecidableEq κ] {ϱ : ℕ}

section FrameMatrix

variable {K : Type*} [Zero K] [One K]

/-- The matrix whose columns are the standard Bessel frame vectors `e₀, …, e_{ϱ-1}, z`. -/
def besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K :=
  (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix (Equiv.refl _) besselFrame

/-- Each column of the frame matrix is the coordinate vector at its frame index. -/
@[simp] theorem besselFrameMatrix_apply (i : BesselIndex ϱ κ) (j : Fin (ϱ + 1)) :
    besselFrameMatrix (K := K) i j = if i = besselFrame j then 1 else 0 := by
  simp [besselFrameMatrix, Matrix.one_apply]

end FrameMatrix

/-- Multiplying by the standard frame places the coefficients in the `e` and `z` coordinates
and fills the remaining coordinates with zeros. -/
@[simp] theorem besselFrameMatrix_mulVec {K : Type*} [NonAssocSemiring K] (a : Fin (ϱ + 1) → K) :
    (besselFrameMatrix (κ := κ)) *ᵥ a =
      Sum.elim (a ∘ Fin.castSucc) (Sum.elim (Sum.elim 0 (fun _ ↦ a (Fin.last ϱ))) 0) := by
  ext (i | (i | ⟨⟩) | i) <;>
    simp [mulVec, dotProduct, Fin.sum_univ_castSucc, BesselIndex.z, eq_comm]

/-- The joint matrix with the standard Bessel frame followed by its image under `γ`. -/
def besselFramePairMatrix {K : Type*} [NonAssocSemiring K] [Fintype κ]
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1) ⊕ Fin (ϱ + 1)) K :=
  fromCols besselFrameMatrix (γ * besselFrameMatrix)

/-- The joint frame matrix, expressed as a column concatenation. -/
theorem besselFramePairMatrix_def {K : Type*} [NonAssocSemiring K] [Fintype κ]
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselFramePairMatrix γ = fromCols besselFrameMatrix (γ * besselFrameMatrix) := (rfl)

/-- The Gram matrix of the joint Bessel frame for the split form with middle block
`diag(1, …, 1, -N)`. -/
def besselFramePairGram {K : Type*} [NonAssocSemiring K] [Neg K] [Star K] [Fintype κ]
    (N : K) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Matrix (Fin (ϱ + 1) ⊕ Fin (ϱ + 1)) (Fin (ϱ + 1) ⊕ Fin (ϱ + 1)) K :=
  (besselFramePairMatrix γ)ᴴ * splitGram ϱ (middleGram N) * besselFramePairMatrix γ

/-- Express the joint Gram matrix using the joint frame matrix and the split form. -/
theorem besselFramePairGram_def {K : Type*} [NonAssocSemiring K] [Neg K] [Star K] [Fintype κ]
    (N : K) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselFramePairGram N γ =
      (besselFramePairMatrix γ)ᴴ * splitGram ϱ (middleGram N) * besselFramePairMatrix γ := (rfl)

private theorem splitGram_middleGram_mulVec_apply_middle {K : Type*}
    [NonAssocSemiring K] [Neg K] [Fintype κ] (N : K) (y : BesselIndex ϱ κ → K) (j : κ ⊕ Unit) :
    (splitGram ϱ (middleGram N) *ᵥ y) (.inr (.inl j)) =
      Sum.elim (fun i ↦ y (.inr (.inl (.inl i)))) (fun _ ↦ -N * y (BesselIndex.z ϱ κ)) j := by
  rcases j with i | ⟨⟩ <;>
    simp [mulVec, dotProduct, Fintype.sum_sum_type, BesselIndex.z, Matrix.one_apply]

section CommRing

variable {K : Type*} [CommRing K] [StarRing K] [Fintype κ]

/-- The vectors orthogonal to the Bessel frame and its image under `γ`, for the split form
with middle block `diag(1, …, 1, -N)`. -/
def besselFramePerp (N : K) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Submodule K (BesselIndex ϱ κ → K) :=
  LinearMap.ker (((besselFramePairMatrix γ)ᴴ * splitGram ϱ (middleGram N)).mulVecLin)

/-- The common orthogonal complement is the kernel of the joint orthogonality equations. -/
theorem besselFramePerp_eq_ker (N : K) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselFramePerp N γ =
      LinearMap.ker (((besselFramePairMatrix γ)ᴴ * splitGram ϱ (middleGram N)).mulVecLin) := (rfl)

/-- The two row blocks of the orthogonality equations, one for each frame. -/
@[simp] theorem mem_besselFramePerp_iff {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {y : BesselIndex ϱ κ → K} :
    y ∈ besselFramePerp N γ ↔
      ((besselFrameMatrix (ϱ := ϱ))ᴴ * splitGram ϱ (middleGram (κ := κ) N)) *ᵥ y = 0 ∧
      ((γ * besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *
        splitGram ϱ (middleGram (κ := κ) N)) *ᵥ y = 0 := by
  simp only [besselFramePerp_eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    besselFramePairMatrix_def, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congr_fun h (.inl i), funext fun i ↦ congr_fun h (.inr i)⟩
  · rintro ⟨h, h'⟩
    funext i
    cases i with
    | inl i => exact congr_fun h i
    | inr i => exact congr_fun h' i

/-- The discriminant of the pair of Bessel frames, given by the full frame-product determinant
and its leading minor. The scalar `N` is the negative of the norm of the last frame vector. -/
def besselFrameDiscriminant (N : K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) : K :=
  let Z := frameGram (middleGram N) γ
  let d := (Z.submatrix Fin.castSucc Fin.castSucc).det
  Z.det * star Z.det - N ^ 2 * (d * star d)

/-- Express the discriminant in terms of the two relevant minors of the frame products. -/
theorem besselFrameDiscriminant_def (N : K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    let Z := frameGram (middleGram N) γ
    let d := (Z.submatrix Fin.castSucc Fin.castSucc).det
    besselFrameDiscriminant N γ = Z.det * star Z.det - N ^ 2 * (d * star d) := (rfl)

/-- For a translate preserving the split form, the joint Gram determinant is the frame
discriminant times `(-1) ^ (ϱ + 1)`. -/
theorem det_besselFramePairGram {N : K} (hN : star N = N)
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) :
    (besselFramePairGram N γ).det = (-1) ^ (ϱ + 1) * besselFrameDiscriminant N γ := by
  let F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K := besselFrameMatrix
  have hZ (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
      Fᴴ * splitGram ϱ (middleGram N) * (g * F) = frameGram (middleGram N) g := by
    dsimp only [F]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc besselFrameMatrixᴴ, besselFrameMatrix,
      conjTranspose_submatrix, conjTranspose_one, one_submatrix_mul, mul_submatrix_one]
    simp only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp]
    ext a b
    simp only [submatrix_apply, id_eq, frameGram_apply]
  have hF : Fᴴ * splitGram ϱ (middleGram N) * F = single (Fin.last ϱ) (Fin.last ϱ) (-N) := by
    simpa only [Matrix.one_mul, frameGram_one, middleGram_inr_inr] using hZ 1
  rw [besselFramePairGram_def, besselFramePairMatrix_def,
    det_conjTranspose_fromCols_mul_mul_fromCols_mul_of_frame
    (isHermitian_splitGram (isHermitian_middleGram hN)) hγ hF hF, hZ,
    besselFrameDiscriminant, sq]

/-- The projection of the common orthogonal complement onto the positive middle coordinates. -/
def besselFramePerpToMiddle (N : K) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselFramePerp N γ →ₗ[K] (κ → K) :=
  (LinearMap.funLeft K K fun i : κ ↦ Sum.inr (Sum.inl (Sum.inl i))).comp
    (besselFramePerp N γ).subtype

@[simp] theorem besselFramePerpToMiddle_apply (N : K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (y : besselFramePerp N γ) (i : κ) :
    besselFramePerpToMiddle N γ y i = y.val (.inr (.inl (.inl i))) := (rfl)

/-- For a translate preserving the split form, the joint Gram determinant is nonzero if and
only if the frame discriminant is nonzero. -/
theorem besselFramePairGram_det_ne_zero_iff {N : K} (hN : star N = N)
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) :
    (besselFramePairGram N γ).det ≠ 0 ↔ besselFrameDiscriminant N γ ≠ 0 := by
  simp only [det_besselFramePairGram hN hγ, ne_eq, neg_one_pow_mul_eq_zero_iff]

/-- Orthogonality to the first frame means the split-form image vanishes on the frame indices. -/
private theorem splitGram_mulVec_apply_besselFrame_eq_zero {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {y : BesselIndex ϱ κ → K}
    (hy : y ∈ besselFramePerp N γ) (j : Fin (ϱ + 1)) :
    (splitGram ϱ (middleGram N) *ᵥ y) (besselFrame j) = 0 := by
  have h := (mem_besselFramePerp_iff.mp hy).1
  rw [← mulVec_mulVec, besselFrameMatrix, conjTranspose_submatrix, conjTranspose_one,
    submatrix_mulVec_equiv] at h
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, one_mulVec, Function.comp_apply,
    Pi.zero_apply] using congr_fun h j

/-- Vectors orthogonal to both frames have zero coordinates along `e*`. -/
theorem besselFramePerp_apply_eStar_eq_zero {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {y : BesselIndex ϱ κ → K}
    (hy : y ∈ besselFramePerp N γ) (i : Fin ϱ) : y (.inr (.inr i)) = 0 := by
  simpa only [besselFrame_castSucc, splitGram_mulVec_apply_inl] using
    splitGram_mulVec_apply_besselFrame_eq_zero hy i.castSucc

/-- Vectors orthogonal to both frames pair to zero with the frame vector `z`. -/
theorem besselFramePerp_mul_apply_z_eq_zero {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {y : BesselIndex ϱ κ → K}
    (hy : y ∈ besselFramePerp N γ) : (-N) * y (BesselIndex.z ϱ κ) = 0 := by
  simpa only [besselFrame_last, BesselIndex.z, splitGram_middleGram_mulVec_apply_middle,
    Sum.elim_inr] using splitGram_mulVec_apply_besselFrame_eq_zero hy (Fin.last ϱ)

/-- On the common orthogonal complement, the split form is the standard dot product of the
positive middle coordinates, with conjugation in the first variable. -/
theorem star_dotProduct_splitGram_mulVec_of_besselFramePerp {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (x y : besselFramePerp N γ) :
    star x.val ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ y.val =
      star (besselFramePerpToMiddle N γ x) ⬝ᵥ besselFramePerpToMiddle N γ y := by
  have hx (i : Fin ϱ) := besselFramePerp_apply_eStar_eq_zero x.property i
  have hy (i : Fin ϱ) := besselFramePerp_apply_eStar_eq_zero y.property i
  have hz := besselFramePerp_mul_apply_z_eq_zero y.property
  -- The two outer pairings vanish by `hx` and `hy`; in the middle block `hz` kills the `z` term.
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply,
    splitGram_mulVec_apply_inl, splitGram_mulVec_apply_eStar,
    splitGram_middleGram_mulVec_apply_middle, Sum.elim_inl, Sum.elim_inr, hx, hy, hz,
    star_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    besselFramePerpToMiddle_apply]

end CommRing

section NoZeroDivisors

variable {K : Type*} [CommRing K] [NoZeroDivisors K] [StarRing K] [Fintype κ]

/-- The two frame column spans are disjoint when the joint Gram matrix is nonsingular. -/
theorem disjoint_range_besselFrameMatrix {N : K}
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
    (hdet : (besselFramePairGram N γ).det ≠ 0) :
    Disjoint (besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K)).mulVecLin.range
      (γ * besselFrameMatrix).mulVecLin.range := by
  have hcomp : Function.Injective
      (((besselFramePairMatrix γ)ᴴ * splitGram ϱ (middleGram N)).mulVec ∘
        (besselFramePairMatrix γ).mulVec) := by
    simpa only [Function.comp_def, mulVec_mulVec, besselFramePairGram_def] using
      mulVec_injective_of_det_ne_zero hdet
  have hcols := mulVec_injective_iff.mp hcomp.of_comp
  rw [besselFramePairMatrix_def] at hcols
  have hcols' : LinearIndependent K
      (Sum.elim (besselFrameMatrix (κ := κ)).col (γ * besselFrameMatrix).col) := by
    convert hcols using 1
    ext (j | j) i <;>
      simp only [Sum.elim_inl, Sum.elim_inr, col_apply, fromCols_apply_inl, fromCols_apply_inr]
  simpa only [range_mulVecLin, Sum.elim_comp_inl, Sum.elim_comp_inr] using
    (linearIndependent_sum.mp hcols').2.2

/-- If the joint Gram matrix is nonsingular, the middle coordinates determine a vector
orthogonal to both frames. -/
theorem besselFramePerpToMiddle_injective {N : K}
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
    (hdet : (besselFramePairGram N γ).det ≠ 0) :
    Function.Injective (besselFramePerpToMiddle N γ) := by
  let C := besselFramePairMatrix γ
  let A := Cᴴ * splitGram ϱ (middleGram N)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  let a : Fin (ϱ + 1) → K := y.val ∘ besselFrame
  -- With the middle coordinates zero, only indices of the first frame can contribute.
  have hFa : besselFrameMatrix *ᵥ a = y.val := by
    ext (i | (i | ⟨⟩) | i)
    · simp [a]
    · simpa only [besselFrameMatrix_mulVec, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply,
        besselFramePerpToMiddle_apply] using (congr_fun hy i).symm
    · simp [a, BesselIndex.z]
    · simp [besselFramePerp_apply_eStar_eq_zero y.property i]
  have hC : C *ᵥ Sum.elim a 0 = y.val := by
    dsimp only [C]
    rw [besselFramePairMatrix_def, fromCols_mulVec_sumElim, mulVec_zero, add_zero, hFa]
  have hzero : (A * C) *ᵥ Sum.elim a 0 = (A * C) *ᵥ 0 := by
    rw [← mulVec_mulVec, hC, mulVec_zero]
    simpa only [A, C, besselFramePerp_eq_ker, LinearMap.mem_ker, mulVecLin_apply] using y.property
  apply Subtype.ext
  rw [← hC, mulVec_injective_of_det_ne_zero hdet hzero, mulVec_zero, Submodule.coe_zero]

end NoZeroDivisors

variable {K : Type*} [Field K] [StarRing K] [Fintype κ]

/-- When the joint Gram matrix is nonsingular, the common orthogonal complement has
codimension `2 * (ϱ + 1)`, the total number of frame columns. -/
theorem finrank_besselFramePerp_add_one {N : K}
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
    (hdet : (besselFramePairGram N γ).det ≠ 0) :
    finrank K (besselFramePerp N γ) + 1 = Fintype.card κ := by
  let C := besselFramePairMatrix γ
  let A := Cᴴ * splitGram ϱ (middleGram N)
  have hsurj : Function.Surjective A.mulVec := by
    intro y
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)) y
    exact ⟨C *ᵥ x, by simpa only [besselFramePairGram_def, mulVec_mulVec] using hx⟩
  have hrank := A.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
  dsimp only [A, C] at hrank
  rw [← besselFramePerp_eq_ker] at hrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit] at hrank
  change (ϱ + 1 + (ϱ + 1)) + finrank K (besselFramePerp N γ) =
    ϱ + (Fintype.card κ + 1 + ϱ) at hrank
  omega

/-- The middle-coordinate image of the common orthogonal complement has codimension one
when the joint Gram matrix is nonsingular. -/
theorem finrank_range_besselFramePerpToMiddle_add_one {N : K}
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
    (hdet : (besselFramePairGram N γ).det ≠ 0) :
    finrank K (besselFramePerpToMiddle N γ).range + 1 = Fintype.card κ := by
  rw [LinearMap.finrank_range_of_inj (besselFramePerpToMiddle_injective γ hdet)]
  exact finrank_besselFramePerp_add_one γ hdet

end TauCeti
