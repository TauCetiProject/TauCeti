/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Matrix.Determinant.FrameGram
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The orthogonal complement of two Bessel frames

A frame and its translate impose simultaneous orthogonality conditions on the ambient space.
A nonzero discriminant of the frame products forces the two frames to span a nondegenerate
direct sum. The common orthogonal complement then projects isometrically onto a codimension-one
subspace of the positive middle block.

The frame is also given as the matrix `TauCeti.besselFrameMatrix`, whose columns are orthonormal
(`TauCeti.besselFrameMatrix_conjTranspose_mul_self`). Multiplying by it on the right selects the
frame columns (`TauCeti.mul_besselFrameMatrix`), and multiplying by its conjugate transpose on the
left selects the frame rows (`TauCeti.besselFrameMatrix_conjTranspose_mul`).

The frame comparison is from `New/Spanning/Unfolding/TermStructure.lean`
(`New.Filling.disjoint_colSpan_frameImage`, `New.Filling.finrank_linkedX₀_add_one`) in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).

The coordinates of the combinations of the frame and of its image, read through the frame Gram
matrix (`TauCeti.besselFrameMatrix_mulVec_apply_besselFrame`,
`TauCeti.besselFrameMatrix_mulVec_comp_besselFrame`, `TauCeti.frameGram_mulVec_apply`,
`TauCeti.star_dotProduct_splitGram_middleGram_mulVec_of_apply_eStar_eq_zero`), are adapted from
`New.frameImage_one_mulVec`, `New.Filling.frameImage_one_conjTranspose_mulVec_ratGram`,
`New.Filling.form_frameImage_one` and `New.Filling.frameProducts_mulVec`
(`src/New/Spanning/Unfolding/BesselLevelStructure.lean`, `src/New/Spanning/Unfolding/Terms.lean`)
in https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from lsernau/grh-lean.

For an isometry `k` of the split form `J` of a hermitian `T`, the Gram matrix of the frame pair
`(f, k f)` has the frame Gram matrix `Z` of `k` and `Zᴴ` off the diagonal
(`TauCeti.conjTranspose_besselFramePairMatrix_mul_splitGram_mul`). For an isometry of the split
form of any `T`, the products of the frame pair with its isotropic part `(e, k e)` are columns
and rows of `Z` (`TauCeti.conjTranspose_besselFramePairMatrix_mul_splitGram_mul_submatrix`).
These are adapted from `New.Filling.toRows₂_gram_framePair_isotropicFramePair` and
`New.Filling.toRows₁_gram_framePair_isotropicFramePair`
(`src/New/Spanning/RemainingTerms/OrthogonalLifts.lean`) in the same repository and commit.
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

/-- The frame matrix is the identity matrix restricted to the frame columns, the form in which
`TauCeti.besselFrame_selfGram` is stated. -/
theorem besselFrameMatrix_eq_submatrix : besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K) =
    (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix (Equiv.refl _) besselFrame := by
  rw [besselFrameMatrix]

end FrameMatrix

/-- `besselFrame_selfGram` for the frame matrix: its Gram matrix has the single entry `-N`. -/
theorem besselFrameMatrix_selfGram {R : Type*} [Ring R] [StarRing R] [Fintype κ] {N : R} :
    (besselFrameMatrix (ϱ := ϱ) (κ := κ))ᴴ * splitGram ϱ (middleGram N) * besselFrameMatrix =
      single (Fin.last ϱ) (Fin.last ϱ) (-N) := by
  rw [besselFrameMatrix_eq_submatrix, besselFrame_selfGram]

/-- `Matrix.conjTranspose_submatrix_one_besselFrame_mul` for the frame matrix: multiplying by its
conjugate transpose selects the rows at the frame vectors `e₀, …, e_{ϱ-1}, z`. -/
theorem besselFrameMatrix_conjTranspose_mul {R : Type*} [Semiring R] [StarRing R]
    [Fintype κ] {p : Type*} (M : Matrix (BesselIndex ϱ κ) p R) :
    (besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := R))ᴴ * M = M.submatrix besselFrame id := by
  rw [besselFrameMatrix_eq_submatrix, conjTranspose_submatrix_one_besselFrame_mul]

/-- The columns of the frame matrix are orthonormal. -/
@[simp] theorem besselFrameMatrix_conjTranspose_mul_self {R : Type*} [Semiring R] [StarRing R]
    [Fintype κ] :
    (besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := R))ᴴ *
      besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := R) = 1 := by
  rw [besselFrameMatrix_conjTranspose_mul]
  ext i j
  simp [Matrix.one_apply, besselFrame_injective.eq_iff]

/-- Multiplying by the frame matrix on the right selects the columns at the frame vectors
`e₀, …, e_{ϱ-1}, z`. -/
theorem mul_besselFrameMatrix {R : Type*} [NonAssocSemiring R] [Fintype κ] {p : Type*}
    (M : Matrix p (BesselIndex ϱ κ) R) :
    M * besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := R) = M.submatrix id besselFrame := by
  rw [besselFrameMatrix_eq_submatrix, Matrix.mul_submatrix_one, Equiv.refl_symm, Equiv.coe_refl,
    Function.id_comp]

/-- Multiplying by the standard frame places the coefficients in the `e` and `z` coordinates
and fills the remaining coordinates with zeros. -/
@[simp] theorem besselFrameMatrix_mulVec {K : Type*} [NonAssocSemiring K] (a : Fin (ϱ + 1) → K) :
    (besselFrameMatrix (κ := κ)) *ᵥ a =
      Sum.elim (a ∘ Fin.castSucc) (Sum.elim (Sum.elim 0 (fun _ ↦ a (Fin.last ϱ))) 0) := by
  ext (i | (i | ⟨⟩) | i) <;>
    simp [mulVec, dotProduct, Fin.sum_univ_castSucc, BesselIndex.z, eq_comm]

/-- The combination of the frame with coefficients `c` has coordinate `c b` at `f_b`. -/
theorem besselFrameMatrix_mulVec_apply_besselFrame {K : Type*} [NonAssocSemiring K]
    (c : Fin (ϱ + 1) → K) (b : Fin (ϱ + 1)) :
    (besselFrameMatrix (κ := κ) *ᵥ c) (besselFrame b) = c b := by
  induction b using Fin.lastCases <;> simp [BesselIndex.z]

/-- A vector without `e*`-coordinates and without coordinates in `X₀` is a combination of the
frame `f = (e₀, …, e_{ϱ-1}, z)`, with its own frame coordinates as coefficients. -/
theorem besselFrameMatrix_mulVec_comp_besselFrame {K : Type*} [NonAssocSemiring K]
    {y : BesselIndex ϱ κ → K} (hy : ∀ a : Fin ϱ, y (.inr (.inr a)) = 0)
    (hy₀ : ∀ i : κ, y (.inr (.inl (.inl i))) = 0) :
    besselFrameMatrix *ᵥ (y ∘ besselFrame) = y := by
  ext (a | (i | ⟨⟩) | a) <;> simp [hy, hy₀, BesselIndex.z]

/-- The entry `a` of `Z c`, for the frame Gram matrix `Z` of `γ`, is the entry at the frame index
`f_a` of `J (γ f c)`: the product of `f_a` with the combination of `γ f` with coefficients `c`. -/
theorem frameGram_mulVec_apply {K : Type*} [Semiring K] [Fintype κ]
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
    (c : Fin (ϱ + 1) → K) (a : Fin (ϱ + 1)) :
    (frameGram T γ *ᵥ c) a =
      (splitGram ϱ T *ᵥ (γ *ᵥ (besselFrameMatrix *ᵥ c))) (besselFrame a) := by
  rw [mulVec_mulVec, mulVec_mulVec, mul_besselFrameMatrix]
  simp [mulVec, dotProduct]

/-- If `Z c = (0, …, 0, c')` for the frame Gram matrix `Z` of `γ`, the vector `γ f c` has no
`e*`-coordinates: its products with the `e_a` are the first `ϱ` entries of `Z c`. -/
theorem apply_eStar_eq_zero_of_frameGram_mulVec_eq_single {K : Type*} [Semiring K] [Fintype κ]
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    {c : Fin (ϱ + 1) → K} {c' : K} (hc : frameGram T γ *ᵥ c = Pi.single (Fin.last ϱ) c')
    (a : Fin ϱ) : (γ *ᵥ (besselFrameMatrix *ᵥ c)) (.inr (.inr a)) = 0 := by
  have h := frameGram_mulVec_apply T γ c a.castSucc
  rw [hc, Pi.single_eq_of_ne (Fin.castSucc_ne_last a), besselFrame_castSucc,
    splitGram_mulVec_apply_inl] at h
  exact h.symm

/-- The norm of a vector without `e*`-coordinates, for the split form of `diag(1_κ, -N)`, is
the norm of its part in `X₀` minus `N` times the norm of its `z`-coordinate. -/
theorem star_dotProduct_splitGram_middleGram_mulVec_of_apply_eStar_eq_zero {K : Type*}
    [CommRing K] [StarRing K] [Fintype κ] {N : K} {y : BesselIndex ϱ κ → K}
    (hy : ∀ a : Fin ϱ, y (.inr (.inr a)) = 0) :
    star y ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ y =
      star (fun i : κ ↦ y (.inr (.inl (.inl i)))) ⬝ᵥ (fun i : κ ↦ y (.inr (.inl (.inl i)))) -
        N * (star (y (BesselIndex.z ϱ κ)) * y (BesselIndex.z ϱ κ)) := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, hy, Matrix.one_apply, BesselIndex.z]
  ring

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
    fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]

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
    rw [besselFrameMatrix_eq_submatrix]
    exact frameColumns_gram (middleGram N) g
  have hF : Fᴴ * splitGram ϱ (middleGram N) * F = single (Fin.last ϱ) (Fin.last ϱ) (-N) := by
    simpa only [Matrix.one_mul, frameGram_one, middleGram_inr_inr] using hZ 1
  rw [besselFramePairGram_def, besselFramePairMatrix_def,
    det_conjTranspose_fromCols_mul_mul_fromCols_mul_of_frame
    (isHermitian_hyperbolicGram (isHermitian_middleGram hN)) hγ hF hF, hZ,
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
theorem det_besselFramePairGram_ne_zero_iff {N : K} (hN : star N = N)
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) :
    (besselFramePairGram N γ).det ≠ 0 ↔ besselFrameDiscriminant N γ ≠ 0 := by
  simp only [det_besselFramePairGram hN hγ, ne_eq, neg_one_pow_mul_eq_zero_iff]

/-- The split-form image of a vector in the common orthogonal complement vanishes on every
standard frame index, including `z`. -/
theorem splitGram_mulVec_apply_besselFrame_eq_zero {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {y : BesselIndex ϱ κ → K}
    (hy : y ∈ besselFramePerp N γ) (j : Fin (ϱ + 1)) :
    (splitGram ϱ (middleGram N) *ᵥ y) (besselFrame j) = 0 := by
  have h := (mem_besselFramePerp_iff.mp hy).1
  rw [besselFrameMatrix_conjTranspose_mul] at h
  simpa only [mulVec, dotProduct, submatrix_apply, id_eq, Pi.zero_apply] using congr_fun h j

/-- Vectors orthogonal to both frames have zero coordinates along `e*`. -/
theorem apply_eStar_eq_zero_of_mem_besselFramePerp {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {y : BesselIndex ϱ κ → K}
    (hy : y ∈ besselFramePerp N γ) (i : Fin ϱ) : y (.inr (.inr i)) = 0 := by
  simpa only [besselFrame_castSucc, splitGram_mulVec_apply_inl] using
    splitGram_mulVec_apply_besselFrame_eq_zero hy i.castSucc

/-- On the common orthogonal complement, the split form is the standard dot product of the
positive middle coordinates, with conjugation in the first variable. -/
theorem star_dotProduct_splitGram_mulVec_of_besselFramePerp {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (x y : besselFramePerp N γ) :
    star x.val ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ y.val =
      star (besselFramePerpToMiddle N γ x) ⬝ᵥ besselFramePerpToMiddle N γ y := by
  let J := splitGram ϱ (middleGram (κ := κ) N)
  let D : Matrix (BesselIndex ϱ κ) Bool K := of fun i b ↦ Bool.rec (x.val i) (y.val i) b
  have hD : (J * D).submatrix besselFrame id = 0 := by
    ext j b
    simp only [submatrix_apply, id_eq, ← col_apply (J * D), col_mul_eq_mulVec_col]
    cases b
    · simpa only [J, D, col_apply', of_apply, Matrix.zero_apply] using
        splitGram_mulVec_apply_besselFrame_eq_zero x.property j
    · simpa only [J, D, col_apply', of_apply, Matrix.zero_apply] using
        splitGram_mulVec_apply_besselFrame_eq_zero y.property j
  -- The off-diagonal entry pairs the first column with the second.
  have h := congr_fun₂ (conjTranspose_mul_splitGram_mul_of_besselFrame_orthogonal D hD) false true
  rw [conjTranspose_mul_mul_apply, Matrix.mul_apply] at h
  simpa only [D, col_apply', of_apply, submatrix_apply, id_eq, conjTranspose_apply,
    dotProduct, Pi.star_apply, besselFramePerpToMiddle_apply] using h

/-! ### Products of the frame pair with its isotropic part -/

variable {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K}

/-- The Gram matrix of the frame pair `(f, k f)` for the split form `J` of a hermitian `T` and an
isometry `k`: its diagonal blocks are the frame Gram matrix of `1` and its off-diagonal blocks the
frame Gram matrix `Z` of `k` and `Zᴴ`. -/
theorem conjTranspose_besselFramePairMatrix_mul_splitGram_mul (hT : T.IsHermitian)
    {k : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hk : kᴴ * splitGram ϱ T * k = splitGram ϱ T) :
    (besselFramePairMatrix k)ᴴ * splitGram ϱ T * besselFramePairMatrix k =
      fromBlocks (frameGram T 1) (frameGram T k) (frameGram T k)ᴴ (frameGram T 1) := by
  have hJ : (splitGram ϱ T)ᴴ = splitGram ϱ T := (isHermitian_hyperbolicGram hT).eq
  -- `Fᴴ X F` is the frame block of `X`.
  have h_sel (X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
      (besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K)ᴴ * X * besselFrameMatrix =
        X.submatrix besselFrame besselFrame := by
    rw [Matrix.mul_assoc, mul_besselFrameMatrix, besselFrameMatrix_conjTranspose_mul,
      submatrix_submatrix, Function.id_comp, Function.comp_id]
  set F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K := besselFrameMatrix
  have h_one : Fᴴ * splitGram ϱ T * F = frameGram T 1 := by
    rw [h_sel]
    ext a b
    simp [frameGram_apply]
  have hZ : (splitGram ϱ T * k).submatrix besselFrame besselFrame = frameGram T k := by
    ext a b
    rw [submatrix_apply, frameGram_apply]
  rw [besselFramePairMatrix_def, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    fromRows_mul_fromCols, h_one]
  congr 1
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (splitGram ϱ T) k, h_sel, hZ]
  · -- `(k F)ᴴ J F = Fᴴ (J k)ᴴ F`, as `J` is hermitian.
    rw [conjTranspose_mul, Matrix.mul_assoc Fᴴ kᴴ, h_sel, ← hJ, ← conjTranspose_mul,
      ← conjTranspose_submatrix, hZ]
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Fᴴ kᴴ, Matrix.mul_assoc Fᴴ,
      hk]
    exact h_one

/-- The columns `e_a` of the split form are those of its conjugate transpose, for every `T`. -/
theorem splitGram_mul_submatrix_besselFrameMatrix_castSucc :
    splitGram ϱ T * (besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K).submatrix id
        Fin.castSucc =
      (splitGram ϱ T)ᴴ * (besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K).submatrix
        id Fin.castSucc := by
  ext i a
  rcases i with b | m | b <;>
    simp [Matrix.mul_apply, besselFrameMatrix_apply, Matrix.one_apply, besselFrame_castSucc,
      eq_comm]

/-- The products of the frame pair `(f, k f)` with its isotropic part `(e, k e)` for the split
form of `T` and an isometry `k`: the frame `f` pairs with `k e` through the columns `e_a` of the
frame Gram matrix `Z` of `k`, the image `k f` pairs with `e` through the rows `e_a` of `Z`, and
the other two blocks vanish. -/
theorem conjTranspose_besselFramePairMatrix_mul_splitGram_mul_submatrix
    {k : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hk : kᴴ * splitGram ϱ T * k = splitGram ϱ T) :
    (besselFramePairMatrix k)ᴴ * splitGram ϱ T *
        (besselFramePairMatrix k).submatrix id (Sum.map Fin.castSucc Fin.castSucc) =
      fromBlocks 0 ((frameGram T k).submatrix id Fin.castSucc)
        ((frameGram T k).submatrix Fin.castSucc id)ᴴ 0 := by
  -- `Fᴴ X F` is the frame block of `X`.
  have h_sel (X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
      (besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K)ᴴ * X * besselFrameMatrix =
        X.submatrix besselFrame besselFrame := by
    rw [Matrix.mul_assoc, mul_besselFrameMatrix, besselFrameMatrix_conjTranspose_mul,
      submatrix_submatrix, Function.id_comp, Function.comp_id]
  set F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K := besselFrameMatrix
  have hZ : (splitGram ϱ T * k).submatrix besselFrame besselFrame = frameGram T k := by
    ext a b
    rw [submatrix_apply, frameGram_apply]
  -- `Fᴴ X F'` is the block of `X` on the frame rows and the columns `e_a`.
  have h_iso (X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
      Fᴴ * X * F.submatrix id Fin.castSucc =
        (X.submatrix besselFrame besselFrame).submatrix id Fin.castSucc := by
    rw [mul_submatrix_id_left, h_sel]
  have h_one : (splitGram ϱ T).submatrix besselFrame besselFrame = frameGram T 1 := by
    ext a b
    rw [submatrix_apply, frameGram_apply, Matrix.mul_one]
  have h_zero : Fᴴ * splitGram ϱ T * F.submatrix id Fin.castSucc = 0 := by
    rw [h_iso, h_one]
    ext a b
    simp [(Fin.castSucc_lt_last b).ne']
  have hJF : splitGram ϱ T * F.submatrix id Fin.castSucc =
      (splitGram ϱ T)ᴴ * F.submatrix id Fin.castSucc :=
    splitGram_mul_submatrix_besselFrameMatrix_castSucc
  -- The isotropic part of the frame pair is `(F', k F')`.
  have h_cols : (fromCols F (k * F)).submatrix id (Sum.map Fin.castSucc Fin.castSucc) =
      fromCols (F.submatrix id Fin.castSucc) (k * F.submatrix id Fin.castSucc) := by
    rw [mul_submatrix_id_left]
    -- Both sides agree entrywise by the definitions of `fromCols` and `Sum.map`.
    ext i (a | a) <;> rfl
  rw [besselFramePairMatrix_def, h_cols, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul, fromRows_mul_fromCols, h_zero, conjTranspose_mul]
  congr 1
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc Fᴴ, h_iso, hZ]
  · -- `(k F)ᴴ J F' = Fᴴ (J k)ᴴ F'`, as the columns `e_a` of `J` and `Jᴴ` agree.
    simp only [Matrix.mul_assoc]
    rw [hJF, ← Matrix.mul_assoc kᴴ, ← conjTranspose_mul, ← Matrix.mul_assoc, h_iso,
      ← conjTranspose_submatrix, hZ, conjTranspose_submatrix]
  · rw [show Fᴴ * kᴴ * splitGram ϱ T * (k * F.submatrix id Fin.castSucc) =
        Fᴴ * (kᴴ * splitGram ϱ T * k) * F.submatrix id Fin.castSucc by
      simp only [Matrix.mul_assoc], hk, h_zero]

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
  have hFa : besselFrameMatrix *ᵥ a = y.val :=
    besselFrameMatrix_mulVec_comp_besselFrame
      (apply_eStar_eq_zero_of_mem_besselFramePerp y.property) fun i ↦ by
        simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using congr_fun hy i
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
  have hker := congrArg (fun S : Submodule K (BesselIndex ϱ κ → K) ↦ finrank K S)
    (besselFramePerp_eq_ker N γ)
  rw [← hker] at hrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit] at hrank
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
