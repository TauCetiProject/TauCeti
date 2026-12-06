/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel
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
open scoped MatrixGroups

namespace TauCeti

variable {κ : Type*} [DecidableEq κ] {ϱ : ℕ}

section FrameMatrix

variable {K : Type*} [Semiring K]

/-- The matrix whose columns are the standard Bessel frame vectors `e₀, …, e_{ϱ-1}, z`. -/
def besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K :=
  (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame

@[simp] theorem besselFrameMatrix_apply (i : BesselIndex ϱ κ) (j : Fin (ϱ + 1)) :
    besselFrameMatrix (K := K) i j = if i = besselFrame j then 1 else 0 := by
  simp [besselFrameMatrix, Matrix.one_apply]

variable [Fintype κ]

/-- Multiplication by the frame matrix picks out the frame columns. -/
@[simp] theorem _root_.Matrix.mul_besselFrameMatrix {m : Type*} (A : Matrix m (BesselIndex ϱ κ) K) :
    A * besselFrameMatrix = A.submatrix id besselFrame := by
  ext i j
  simp only [Matrix.mul_apply, besselFrameMatrix_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, submatrix_apply, id_eq]

/-- Multiplication by the adjoint of the frame matrix picks out the frame rows. -/
@[simp] theorem _root_.Matrix.besselFrameMatrix_conjTranspose_mul [StarRing K] {n : Type*}
    (A : Matrix (BesselIndex ϱ κ) n K) : besselFrameMatrixᴴ * A = A.submatrix besselFrame id := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, besselFrameMatrix_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, submatrix_apply, id_eq]

end FrameMatrix

section CommRing

variable {K : Type*} [CommRing K] [StarRing K] [Fintype κ]

/-- The vectors orthogonal to the Bessel frame and its image under `γ`, for the split form
with middle block `diag(1, …, 1, -N)`. -/
def besselFramePerp (N : K) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Submodule K (BesselIndex ϱ κ → K) :=
  LinearMap.ker (((fromCols (besselFrameMatrix (ϱ := ϱ))
    (γ * besselFrameMatrix))ᴴ * splitGram ϱ (middleGram N)).mulVecLin)

/-- The two row blocks of the orthogonality equations, one for each frame. -/
@[simp] theorem mem_besselFramePerp_iff {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {y : BesselIndex ϱ κ → K} :
    y ∈ besselFramePerp N γ ↔
      ((besselFrameMatrix (ϱ := ϱ))ᴴ * splitGram ϱ (middleGram (κ := κ) N)) *ᵥ y = 0 ∧
      ((γ * besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *
        splitGram ϱ (middleGram (κ := κ) N)) *ᵥ y = 0 := by
  simp only [besselFramePerp, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mulVec]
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

/-- The Gram determinant of the concatenated Bessel frames is their discriminant times
`(-1) ^ (ϱ + 1)`. -/
theorem det_besselFramePairGram {N : K} (hN : star N = N)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    let F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K := besselFrameMatrix
    let C := fromCols F ((γ : GL (BesselIndex ϱ κ) K).val * F)
    (Cᴴ * splitGram ϱ (middleGram N) * C).det = (-1) ^ (ϱ + 1) *
      besselFrameDiscriminant N (γ : GL (BesselIndex ϱ κ) K).val := by
  dsimp only
  have hF : besselFrameMatrixᴴ * splitGram ϱ (middleGram (κ := κ) N) * besselFrameMatrix =
      single (Fin.last ϱ) (Fin.last ϱ) (-N) := by
    rw [besselFrameMatrix_conjTranspose_mul, mul_besselFrameMatrix]
    ext a b
    simpa only [frameGram_apply, Matrix.mul_one, submatrix_apply, id_eq, middleGram_inr_inr]
      using congr_fun (congr_fun (frameGram_one (ϱ := ϱ) (middleGram (κ := κ) N)) a) b
  have hγ := mem_unitaryGroupOf_iff.mp γ.property
  have hZ : (besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ *
      splitGram ϱ (middleGram (κ := κ) N) *
      ((γ : GL (BesselIndex ϱ κ) K).val * besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K)) =
      frameGram (middleGram N) (γ : GL (BesselIndex ϱ κ) K).val := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc besselFrameMatrixᴴ,
      besselFrameMatrix_conjTranspose_mul, mul_besselFrameMatrix]
    ext a b
    simp only [submatrix_apply, id_eq, frameGram_apply]
  rw [det_conjTranspose_fromCols_mul_mul_fromCols_mul_of_frame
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

end CommRing

variable {K : Type*} [Field K] [StarRing K] [Fintype κ]

private theorem besselFramePairGram_det_ne_zero {N : K} (hN : star N = N)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    (hγ : besselFrameDiscriminant N (γ : GL (BesselIndex ϱ κ) K).val ≠ 0) :
    let F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K := besselFrameMatrix
    let C := fromCols F ((γ : GL (BesselIndex ϱ κ) K).val * F)
    (Cᴴ * splitGram ϱ (middleGram N) * C).det ≠ 0 := by
  dsimp only
  rw [det_besselFramePairGram hN γ]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hγ

/-- If the Bessel frame discriminant is nonzero, the common orthogonal complement has
codimension `2 * (ϱ + 1)`, the total number of frame columns. -/
theorem finrank_besselFramePerp {N : K} (hN : star N = N)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    (hγ : besselFrameDiscriminant N (γ : GL (BesselIndex ϱ κ) K).val ≠ 0) :
    finrank K (besselFramePerp N (γ : GL (BesselIndex ϱ κ) K).val) + 1 = Fintype.card κ := by
  let F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K := besselFrameMatrix
  let C := fromCols F ((γ : GL (BesselIndex ϱ κ) K).val * F)
  let A := Cᴴ * splitGram ϱ (middleGram (κ := κ) N)
  have hdet : (A * C).det ≠ 0 := besselFramePairGram_det_ne_zero hN γ hγ
  have hsurj : Function.Surjective A.mulVec := by
    intro y
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)) y
    exact ⟨C *ᵥ x, by simpa only [mulVec_mulVec] using hx⟩
  have hrank := A.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit] at hrank
  have hk : finrank K A.mulVecLin.ker =
      finrank K (besselFramePerp N (γ : GL (BesselIndex ϱ κ) K).val) := rfl
  omega

/-- The two column spans are disjoint whenever the Bessel frame discriminant is nonzero. -/
theorem disjoint_range_besselFrameMatrix {N : K} (hN : star N = N)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    (hγ : besselFrameDiscriminant N (γ : GL (BesselIndex ϱ κ) K).val ≠ 0) :
    Disjoint (besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K)).mulVecLin.range
      (((γ : GL (BesselIndex ϱ κ) K).val *
        besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K)).mulVecLin.range) := by
  let F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K := besselFrameMatrix
  let C := fromCols F ((γ : GL (BesselIndex ϱ κ) K).val * F)
  have hdet : (Cᴴ * splitGram ϱ (middleGram (κ := κ) N) * C).det ≠ 0 :=
    besselFramePairGram_det_ne_zero hN γ hγ
  rw [Submodule.disjoint_def]
  rintro v ⟨a, ha⟩ ⟨b, hb⟩
  rw [mulVecLin_apply] at ha hb
  have hab : C *ᵥ Sum.elim a (-b) = 0 := by
    rw [fromCols_mulVec_sumElim, mulVec_neg, ha, hb, add_neg_cancel]
  have hzero := mulVec_injective_of_det_ne_zero hdet
    (by rw [← mulVec_mulVec, hab, mulVec_zero, mulVec_zero] :
      (Cᴴ * splitGram ϱ (middleGram (κ := κ) N) * C) *ᵥ Sum.elim a (-b) =
        (Cᴴ * splitGram ϱ (middleGram (κ := κ) N) * C) *ᵥ 0)
  have ha₀ : a = 0 := funext fun i ↦ congr_fun hzero (.inl i)
  simpa [ha₀] using ha.symm

private theorem besselFramePerp_apply_eStar_eq_zero {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (y : besselFramePerp N γ) (i : Fin ϱ) :
    y.val (.inr (.inr i)) = 0 := by
  have h := congr_fun (mem_besselFramePerp_iff.mp y.property).1 i.castSucc
  simpa [besselFrameMatrix_conjTranspose_mul, mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply] using h

private theorem besselFramePerp_mul_apply_z_eq_zero {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (y : besselFramePerp N γ) :
    (-N) * y.val (BesselIndex.z ϱ κ) = 0 := by
  simpa [besselFrameMatrix_conjTranspose_mul, mulVec, dotProduct, Fintype.sum_sum_type]
    using congr_fun (mem_besselFramePerp_iff.mp y.property).1 (Fin.last ϱ)

/-- On the common orthogonal complement, the split form is the standard dot product of the
positive middle coordinates, with conjugation in the first variable. -/
theorem star_dotProduct_splitGram_mulVec_of_besselFramePerp {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (x y : besselFramePerp N γ) :
    star x.val ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ y.val =
      star (besselFramePerpToMiddle N γ x) ⬝ᵥ besselFramePerpToMiddle N γ y := by
  have hz := besselFramePerp_mul_apply_z_eq_zero y
  simp only [BesselIndex.z, mul_eq_zero, neg_eq_zero] at hz
  simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
    besselFramePerp_apply_eStar_eq_zero] using
    (Or.inr hz : x.val (BesselIndex.z ϱ κ) = 0 ∨ N = 0 ∨ y.val (BesselIndex.z ϱ κ) = 0)

/-- If the joint Gram matrix is nonsingular, the middle coordinates determine a vector
orthogonal to both frames. -/
theorem injective_besselFramePerpToMiddle {N : K}
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
    (hdet : let F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K := besselFrameMatrix
      let C := fromCols F (γ * F)
      (Cᴴ * splitGram ϱ (middleGram N) * C).det ≠ 0) :
    Function.Injective (besselFramePerpToMiddle N γ) := by
  let F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K := besselFrameMatrix
  let C := fromCols F (γ * F)
  let A := Cᴴ * splitGram ϱ (middleGram (κ := κ) N)
  have hdet : (A * C).det ≠ 0 := hdet
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  let a : Fin (ϱ + 1) → K := y.val ∘ besselFrame
  -- With the middle coordinates zero, only indices of the first frame can contribute.
  have hFa : F *ᵥ a = y.val := by
    funext j
    cases j with
    | inl i =>
      simp [F, a, mulVec, dotProduct, Fin.sum_univ_castSucc,
        eq_comm (a := (Sum.inl i : BesselIndex ϱ κ))]
    | inr j =>
      rcases j with (i | ⟨⟩) | i
      · have hi : y.val (.inr (.inl (.inl i))) = 0 := congr_fun hy i
        simp [F, mulVec, dotProduct, Fin.sum_univ_castSucc, hi]
      · simp [F, a, mulVec, dotProduct, Fin.sum_univ_castSucc]
      · simp [F, mulVec, dotProduct, Fin.sum_univ_castSucc,
          besselFramePerp_apply_eStar_eq_zero y i]
  have hC : C *ᵥ Sum.elim a 0 = y.val := by
    rw [fromCols_mulVec_sumElim, mulVec_zero, add_zero, hFa]
  have hzero : (A * C) *ᵥ Sum.elim a 0 = (A * C) *ᵥ 0 := by
    rw [← mulVec_mulVec, hC, mulVec_zero]
    exact y.property
  apply Subtype.ext
  rw [← hC, mulVec_injective_of_det_ne_zero hdet hzero, mulVec_zero]
  rfl

/-- The linked subspace of the positive middle block has codimension one when the frame
discriminant is nonzero. Here it is realized directly as the middle-coordinate image of the
common orthogonal complement. -/
theorem finrank_range_besselFramePerpToMiddle {N : K} (hN : star N = N)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    (hγ : besselFrameDiscriminant N (γ : GL (BesselIndex ϱ κ) K).val ≠ 0) :
    finrank K (besselFramePerpToMiddle N (γ : GL (BesselIndex ϱ κ) K).val).range + 1 =
      Fintype.card κ := by
  rw [LinearMap.finrank_range_of_inj
    (injective_besselFramePerpToMiddle _ (besselFramePairGram_det_ne_zero hN γ hγ))]
  exact finrank_besselFramePerp hN γ hγ

end TauCeti
