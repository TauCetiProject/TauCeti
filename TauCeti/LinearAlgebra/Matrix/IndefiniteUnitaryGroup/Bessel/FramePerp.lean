/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.GroupWithZero.Pi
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
frame columns (`TauCeti.mul_besselFrameMatrix`), a diagonal matrix on the left rescales the
frame columns (`TauCeti.diagonal_mul_besselFrameMatrix`), and multiplying by its conjugate
transpose on the left selects the frame rows (`TauCeti.besselFrameMatrix_conjTranspose_mul`).
The complement matrix `F = TauCeti.besselComplementMatrix` has the coordinate columns `e_a` and
`x_i`. For the split form `J` of `middleGram 1` and `E = TauCeti.besselFrameMatrix`, the columns of
`J E` and of `F` are each orthonormal and mutually orthogonal
(`TauCeti.conjTranspose_mul_self_splitGram_mul_besselFrameMatrix`,
`TauCeti.besselComplementMatrix_conjTranspose_mul_self`,
`TauCeti.conjTranspose_splitGram_mul_besselFrameMatrix_mul_besselComplementMatrix`), so the tuples
`y` with `Eᴴ J y = Z` are the `J E Z + F p`.

The frame comparison is from `New/Spanning/Unfolding/TermStructure.lean`
(`New.Filling.disjoint_colSpan_frameImage`, `New.Filling.finrank_linkedX₀_add_one`) in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).

The coordinates of the combinations of the frame and of its image, read through the frame Gram
matrix (`TauCeti.besselFrameMatrix_mulVec_apply_besselFrame`,
`TauCeti.besselFrameMatrix_mulVec_comp_besselFrame`, `TauCeti.frameGram_mulVec_apply`,
`Matrix.frameGram_mulVec_eq_single_of_mulVec_eq`,
`TauCeti.star_dotProduct_splitGram_middleGram_mulVec_of_apply_eStar_eq_zero`), and the equality
of the frame discriminants of `γ` and `γ'` when `J γ' = γᴴ J` for self-adjoint `N`
(`TauCeti.besselFrameDiscriminant_eq_of_splitGram_mul_eq`, a step of
`New.Filling.HasCellRank.inv` in `src/New/Spanning/RemainingTerms/BorderedDeterminant.lean`), are
adapted from
`New.frameImage_one_mulVec`, `New.Filling.frameImage_one_conjTranspose_mulVec_ratGram`,
`New.Filling.form_frameImage_one` and `New.Filling.frameProducts_mulVec`
(`src/New/Spanning/Unfolding/BesselLevelStructure.lean`, `src/New/Spanning/Unfolding/Terms.lean`)
in https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from lsernau/grh-lean.

For `N ≠ 0`, a vector is orthogonal to the frame `f` exactly when it has no `e*`- and no
`z`-coordinates (`TauCeti.conjTranspose_besselFrameMatrix_mul_splitGram_mulVec_eq_zero_iff`), so
for an isometry `γ` a vector `y` is orthogonal to `f` and to `γ f` exactly when neither `y` nor
`γ⁻¹ y` has such coordinates (`TauCeti.mem_besselFramePerp_iff_apply_eq_zero`). These are adapted
from `New.Filling.mem_framePerp` (`src/New/Spanning/Unfolding/TermStructure.lean`) in the same
repository and commit.
For left-regular `N`, see `TauCeti.mem_besselFramePerp_iff_apply_eq_zero_of_isLeftRegular`
and `TauCeti.conjTranspose_besselFrameMatrix_mul_splitGram_mulVec_eq_zero_iff_of_isLeftRegular`.

The products of the frame `f` with its image `γ f` are the frame Gram matrix of `γ`
(`TauCeti.conjTranspose_besselFrameMatrix_mul_splitGram_mul`). For an isometry `k` of the split
form `J` of any `T`, the Gram matrix of the frame pair `(f, k f)` has the frame Gram matrix of
`k` for `T` and the conjugate transpose of the frame Gram matrix of `k` for `Tᴴ` off the
diagonal (`TauCeti.conjTranspose_besselFramePairMatrix_mul_splitGram_mul`). Restricting to the
isotropic part `(e, k e)` of the frame pair, with `e = (e₀, …, e_{ϱ-1})`, gives zero diagonal
blocks, the columns `e_a` of `Z = frameGram T k` and the conjugate transpose of the rows `e_a` of
`Z`
(`TauCeti.conjTranspose_besselFramePairMatrix_mul_splitGram_mul_besselIsotropicFramePairMatrix`).
These are adapted from `New.Filling.toRows₂_gram_framePair_isotropicFramePair` and
`New.Filling.toRows₁_gram_framePair_isotropicFramePair`
(`src/New/Spanning/RemainingTerms/OrthogonalLifts.lean`) in the same repository and commit.

The isotropic frame `e` is `TauCeti.besselIsotropicFrameMatrix`, the pair `(e, γ e)` is
`TauCeti.besselIsotropicFramePairMatrix`, and the vectors orthogonal to `e` and `γ e` form
`TauCeti.besselIsotropicFramePerp`, for the split form of any `T`. For `γ` in the unitary group of
the split form they are the `y` such that the `e*`-coordinates of `y` and of `γ⁻¹ y` vanish
(`TauCeti.mem_besselIsotropicFramePerp_iff_apply_eStar`). This is adapted from
`New.orthogonal_isotropicFramePair_iff` (`src/New/Spanning/Unfolding/Link.lean`) in
lsernau/grh-lean at the commit linked above.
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

/-- The isotropic part of the Bessel frame: the columns `e₀, …, e_{ϱ-1}`, dropping the last frame
vector `z`. -/
def besselIsotropicFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin ϱ) K :=
  besselFrameMatrix.submatrix id Fin.castSucc

/-- The isotropic frame matrix is the frame matrix restricted to its first `ϱ` columns. -/
theorem besselIsotropicFrameMatrix_eq_submatrix :
    besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K) =
      besselFrameMatrix.submatrix id Fin.castSucc := (rfl)

/-- The column `a` of the isotropic frame matrix is the coordinate vector at `e_a`. -/
@[simp] theorem besselIsotropicFrameMatrix_apply (i : BesselIndex ϱ κ) (a : Fin ϱ) :
    besselIsotropicFrameMatrix (K := K) i a = if i = Sum.inl a then 1 else 0 := by
  simp [besselIsotropicFrameMatrix_eq_submatrix]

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

/-- Rescaling the coordinates by a diagonal matrix `diagonal d` rescales the coefficients of the
frame vectors `f_b` by `d (f_b)`. -/
theorem diagonal_mul_besselFrameMatrix {R : Type*} [NonAssocSemiring R] [Fintype κ]
    (d : BesselIndex ϱ κ → R) :
    diagonal d * besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := R) =
      besselFrameMatrix * diagonal (d ∘ besselFrame) := by
  ext i j
  by_cases h : i = besselFrame j <;> simp [h]

section ComplementMatrix

variable {K : Type*} [Zero K] [One K]

/-- The matrix whose columns are the coordinate vectors of the `e` and `X₀` coordinates (the `e_a`
and the `x_i`): the tuples `y` with `Eᴴ J y = Z` are the `J E Z + F p`. -/
def besselComplementMatrix : Matrix (BesselIndex ϱ κ) (Fin ϱ ⊕ κ) K :=
  (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id
    (Sum.elim Sum.inl fun i : κ ↦ Sum.inr (Sum.inl (Sum.inl i)))

/-- The complement matrix is the identity matrix restricted to the `e` and `X₀` columns. -/
theorem besselComplementMatrix_eq_submatrix :
    besselComplementMatrix (ϱ := ϱ) (κ := κ) (K := K) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id
        (Sum.elim Sum.inl fun i : κ ↦ Sum.inr (Sum.inl (Sum.inl i))) := by
  rw [besselComplementMatrix]

/-- Each column of the complement matrix is the coordinate vector at its `e` or `X₀` index. -/
@[simp] theorem besselComplementMatrix_apply (i : BesselIndex ϱ κ) (j : Fin ϱ ⊕ κ) :
    besselComplementMatrix (K := K) i j =
      if i = Sum.elim Sum.inl (fun a : κ ↦ Sum.inr (Sum.inl (Sum.inl a))) j then 1 else 0 := by
  simp [besselComplementMatrix, Matrix.one_apply]

end ComplementMatrix

section FrameComplement

variable {R : Type*} [NonAssocSemiring R] [StarRing R] [Fintype κ]

local notation "F" => (besselComplementMatrix : Matrix (BesselIndex ϱ κ) (Fin ϱ ⊕ κ) R)

/-- The coordinate columns of the `e` and `X₀` coordinates (the `e_a` and the `x_i`) are
orthonormal for the standard hermitian form. -/
@[simp] theorem besselComplementMatrix_conjTranspose_mul_self : Fᴴ * F = 1 := by
  rw [besselComplementMatrix_eq_submatrix, conjTranspose_submatrix, conjTranspose_one]
  exact submatrix_one_mul_submatrix_one ⟨_, by rintro (a | a) (b | b) h <;> simp_all⟩

end FrameComplement

section FrameOrthonormal

variable {R : Type*} [Ring R] [StarRing R] [Fintype κ]

local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : R))
local notation "𝔼" => (besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) R)
local notation "F" => (besselComplementMatrix : Matrix (BesselIndex ϱ κ) (Fin ϱ ⊕ κ) R)

/-- For the split form `J` of `middleGram 1`, the columns of `J E` are orthonormal for the standard
hermitian form. -/
theorem conjTranspose_mul_self_splitGram_mul_besselFrameMatrix : (J * 𝔼)ᴴ * (J * 𝔼) = 1 := by
  rw [conjTranspose_mul, isHermitian_splitGram_middleGram_one.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc J, splitGram_middleGram_one_mul_self, Matrix.one_mul,
    besselFrameMatrix_conjTranspose_mul_self]

/-- The coordinate columns of the `e` and `X₀` coordinates (the `e_a` and the `x_i`) are
orthogonal to the columns of `J E` for the standard hermitian form. -/
theorem conjTranspose_splitGram_mul_besselFrameMatrix_mul_besselComplementMatrix :
    (J * 𝔼)ᴴ * F = 0 := by
  rw [conjTranspose_mul, isHermitian_splitGram_middleGram_one.eq]
  ext i (j | j) <;> induction i using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type]

end FrameOrthonormal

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

/-- The entry at `i` of the row vector `m f`, for the frame matrix `f`, is `m (f_i)`. -/
@[simp] theorem vecMul_besselFrameMatrix_apply {K : Type*} [NonAssocSemiring K] [Fintype κ]
    (m : BesselIndex ϱ κ → K) (i : Fin (ϱ + 1)) :
    (m ᵥ* besselFrameMatrix) i = m (besselFrame i) := by
  simp [vecMul, dotProduct]

/-- A form vanishing on the first `j + 1` frame vectors kills a combination of the frame whose
coefficients vanish above `j`. -/
theorem dotProduct_besselFrameMatrix_mulVec_eq_zero {K : Type*} [Semiring K] [Fintype κ]
    {j : Fin ϱ} {x : Fin (ϱ + 1) → K} (hx : ∀ i, j.castSucc < i → x i = 0)
    {m : BesselIndex ϱ κ → K} (hm : ∀ i < j.succ, m (besselFrame i) = 0) :
    m ⬝ᵥ (besselFrameMatrix *ᵥ x) = 0 := by
  rw [dotProduct_mulVec]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [vecMul_besselFrameMatrix_apply]
  rcases le_or_gt i j.castSucc with h | h
  · rw [hm i (h.trans_lt Fin.castSucc_lt_succ), zero_mul]
  · rw [hx i h, mul_zero]

/-- For a matrix `M` acting injectively, a combination `M f x` of the images of the frame vectors
determines its coefficients `x`. -/
theorem mulVec_besselFrameMatrix_mulVec_injective {m K : Type*} [NonAssocSemiring K] [Fintype κ]
    {M : Matrix m (BesselIndex ϱ κ) K} (hM : Function.Injective M.mulVec) :
    Function.Injective fun x : Fin (ϱ + 1) → K ↦ M *ᵥ (besselFrameMatrix *ᵥ x) := by
  intro x y hxy
  funext b
  rw [← besselFrameMatrix_mulVec_apply_besselFrame (κ := κ) x b, hM hxy,
    besselFrameMatrix_mulVec_apply_besselFrame]

/-- For a matrix `M` acting injectively, the images `M e₀, …, M e_{ϱ-1}, M z` of the frame vectors
are linearly independent. -/
theorem linearIndependent_col_mul_besselFrameMatrix {m K : Type*} [CommSemiring K] [Fintype κ]
    {M : Matrix m (BesselIndex ϱ κ) K} (hM : Function.Injective M.mulVec) :
    LinearIndependent K (M * besselFrameMatrix).col :=
  mulVec_injective_iff.1 <| by
    simpa only [mulVec_mulVec] using mulVec_besselFrameMatrix_mulVec_injective hM

/-- Restricting the columns of `M` to the frame indices is multiplying by the frame matrix. -/
theorem submatrix_besselFrame_mulVec {m K : Type*} [Semiring K] [Fintype κ]
    (M : Matrix m (BesselIndex ϱ κ) K) (x : Fin (ϱ + 1) → K) :
    M.submatrix id besselFrame *ᵥ x = M *ᵥ (besselFrameMatrix *ᵥ x) := by
  rw [mulVec_mulVec, besselFrameMatrix_eq_submatrix, mul_submatrix_one]
  simp only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp]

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

/-- If a combination `f x` of the frame equals a combination `γ f x'` of its image, the frame Gram
matrix of `γ` maps `x'` to `T z z * x_z` at the last index and to `0` elsewhere. -/
theorem _root_.Matrix.frameGram_mulVec_eq_single_of_mulVec_eq {K : Type*} [Semiring K]
    [Fintype κ]
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    {x x' : Fin (ϱ + 1) → K}
    (h : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ x =
      γ.submatrix id besselFrame *ᵥ x') :
    frameGram T γ *ᵥ x' = Pi.single (Fin.last ϱ) (T (.inr ()) (.inr ()) * x (Fin.last ϱ)) := by
  have hγ : γ *ᵥ (besselFrameMatrix *ᵥ x') =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ (besselFrameMatrix *ᵥ x) := by
    rw [mulVec_mulVec, one_mulVec, besselFrameMatrix_eq_submatrix, mul_submatrix_one]
    simpa using h.symm
  -- Both sides are the products of the frame with the vector `f x = γ f x'`.
  have hZ : frameGram T γ *ᵥ x' = frameGram T 1 *ᵥ x := by
    ext a
    rw [frameGram_mulVec_apply, frameGram_mulVec_apply, hγ]
  rw [hZ, frameGram_one, single_mulVec_eq, Pi.smul_single_one]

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

/-- The isotropic frames of a translate `γ`, side by side: the columns `e_a` and `γ e_a`. -/
def besselIsotropicFramePairMatrix {K : Type*} [NonAssocSemiring K] [Fintype κ]
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Matrix (BesselIndex ϱ κ) (Fin ϱ ⊕ Fin ϱ) K :=
  fromCols besselIsotropicFrameMatrix (γ * besselIsotropicFrameMatrix)

/-- The joint isotropic frame matrix, expressed as a column concatenation. -/
theorem besselIsotropicFramePairMatrix_def {K : Type*} [NonAssocSemiring K] [Fintype κ]
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselIsotropicFramePairMatrix γ =
      fromCols besselIsotropicFrameMatrix (γ * besselIsotropicFrameMatrix) := (rfl)

/-- The joint isotropic frame matrix is the joint frame matrix without the columns `z` and
`γ z`. -/
theorem besselIsotropicFramePairMatrix_eq_submatrix {K : Type*} [NonAssocSemiring K] [Fintype κ]
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselIsotropicFramePairMatrix γ =
      (besselFramePairMatrix γ).submatrix id (Sum.map Fin.castSucc Fin.castSucc) := by
  rw [besselIsotropicFramePairMatrix_def, besselFramePairMatrix_def,
    besselIsotropicFrameMatrix_eq_submatrix, mul_submatrix_id_left]
  ext i (a | a) <;> simp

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

/-! ### Products of the frame pair -/

section FramePair

variable {K : Type*} [Semiring K] [StarRing K] [Fintype κ]

/-- The products of the frame with its image under `γ` form the frame Gram matrix of `γ`:
`fᴴ J (γ f) = frameGram T γ` for the split form `J` of `T`. -/
theorem conjTranspose_besselFrameMatrix_mul_splitGram_mul (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    (besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K)ᴴ * splitGram ϱ T *
      (γ * besselFrameMatrix) = frameGram T γ := by
  rw [besselFrameMatrix_eq_submatrix]
  exact frameColumns_gram T γ

/-- The Gram matrix of the frame pair `(f, k f)` for the split form `J` of any `T` and an
isometry `k` of `J`: its diagonal blocks are the frame Gram matrix of `1`, its upper right block
is the frame Gram matrix `frameGram T k`, and its lower left block is the conjugate transpose of
the frame Gram matrix `frameGram Tᴴ k` of `k` for `Tᴴ`. -/
theorem conjTranspose_besselFramePairMatrix_mul_splitGram_mul (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K)
    {k : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hk : kᴴ * splitGram ϱ T * k = splitGram ϱ T) :
    (besselFramePairMatrix k)ᴴ * splitGram ϱ T * besselFramePairMatrix k =
      fromBlocks (frameGram T 1) (frameGram T k) (frameGram Tᴴ k)ᴴ (frameGram T 1) := by
  have hF := conjTranspose_besselFrameMatrix_mul_splitGram_mul (ϱ := ϱ) (κ := κ) (K := K)
  have h_one := hF T 1
  rw [Matrix.one_mul] at h_one
  rw [besselFramePairMatrix_def, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    fromRows_mul_fromCols, h_one, hF, ← hF Tᴴ k,
    show splitGram ϱ Tᴴ = (splitGram ϱ T)ᴴ from (conjTranspose_hyperbolicGram _ T).symm,
    conjTranspose_mul_mul_mul_of_star_mul_mul_eq hk, h_one]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The products of the frame pair `(f, k f)` with its isotropic part `(e, k e)`, where
`e = (e₀, …, e_{ϱ-1})`, for the split form of any `T` and an isometry `k`. The diagonal blocks
vanish. The upper right block, the products of `f` with `k e`, consists of the columns `e_a` of
the frame Gram matrix `Z = frameGram T k`. The lower left block, the products of `k f` with `e`,
is the conjugate transpose of the rows `e_a` of `Z`. -/
theorem conjTranspose_besselFramePairMatrix_mul_splitGram_mul_besselIsotropicFramePairMatrix
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {k : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hk : kᴴ * splitGram ϱ T * k = splitGram ϱ T) :
    (besselFramePairMatrix k)ᴴ * splitGram ϱ T * besselIsotropicFramePairMatrix k =
      fromBlocks 0 ((frameGram T k).submatrix id Fin.castSucc)
        ((frameGram T k).submatrix Fin.castSucc id)ᴴ 0 := by
  rw [besselIsotropicFramePairMatrix_eq_submatrix, mul_submatrix_id_left,
    conjTranspose_besselFramePairMatrix_mul_splitGram_mul T hk]
  ext (a | a) (b | b) <;>
    simp [(Fin.castSucc_lt_last b).ne']

/-- Reading the split form of any `T` against the isotropic frame vector `e_a` picks out the
`e*`-coordinate: for the isotropic frame matrix `E`, the entry `a` of `Eᴴ J w` is the entry `e*_a`
of `w`. -/
@[simp] theorem besselIsotropicFrameMatrix_conjTranspose_mul_splitGram_mulVec_apply
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) (w : BesselIndex ϱ κ → K) (a : Fin ϱ) :
    ((besselIsotropicFrameMatrixᴴ * splitGram ϱ T) *ᵥ w) a = w (.inr (.inr a)) := by
  rw [besselIsotropicFrameMatrix_eq_submatrix, conjTranspose_submatrix, ← mulVec_mulVec,
    submatrix_id_mulVec, mulVec_mulVec, besselFrameMatrix_conjTranspose_mul, submatrix_id_mulVec]
  simp only [Function.comp_apply, besselFrame_castSucc, splitGram_mulVec_apply_inl]

end FramePair

section IsotropicFramePerp

variable {K : Type*} [CommSemiring K] [StarRing K] [Fintype κ]

/-- The vectors orthogonal to the isotropic frame vectors `e_a` and their images `γ e_a`, for the
split form with any middle block `T`. Unlike in `besselFramePerp`, orthogonality to `z` and `γ z` is
not required. -/
def besselIsotropicFramePerp (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Submodule K (BesselIndex ϱ κ → K) :=
  LinearMap.ker (((besselIsotropicFramePairMatrix γ)ᴴ * splitGram ϱ T).mulVecLin)

/-- The isotropic frame complement is the kernel of the joint orthogonality equations. -/
theorem besselIsotropicFramePerp_eq_ker (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselIsotropicFramePerp T γ =
      LinearMap.ker (((besselIsotropicFramePairMatrix γ)ᴴ * splitGram ϱ T).mulVecLin) := (rfl)

/-- A vector lies in the isotropic frame complement exactly when it is orthogonal to each of the
two isotropic frames: one row block of equations per frame. -/
@[simp] theorem mem_besselIsotropicFramePerp_iff {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {y : BesselIndex ϱ κ → K} :
    y ∈ besselIsotropicFramePerp T γ ↔
      ((besselIsotropicFrameMatrix (ϱ := ϱ))ᴴ * splitGram ϱ T) *ᵥ y = 0 ∧
      ((γ * besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ * splitGram ϱ T) *ᵥ y = 0 := by
  simp only [besselIsotropicFramePerp_eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    besselIsotropicFramePairMatrix_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul, fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]

/-- For a translate `g` in the unitary group of the split form, a vector `y` lies in the isotropic
frame complement exactly when the `e*`-coordinates of both `y` and `g⁻¹ y` vanish. -/
theorem mem_besselIsotropicFramePerp_iff_apply_eStar
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {g : GL (BesselIndex ϱ κ) K}
    (hg : g ∈ unitaryGroupOf (splitGram ϱ T)) {y : BesselIndex ϱ κ → K} :
    y ∈ besselIsotropicFramePerp T (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ↔
      (∀ a : Fin ϱ, y (.inr (.inr a)) = 0) ∧
      ∀ a : Fin ϱ, ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y)
        (.inr (.inr a)) = 0 := by
  -- `(g E)ᴴ J = Eᴴ J g⁻¹`, so the second row block reads the `e*`-coordinates of `g⁻¹ y`.
  rw [mem_besselIsotropicFramePerp_iff, conjTranspose_mul, Matrix.mul_assoc,
    ← star_eq_conjTranspose (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K),
    ← mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf hg, ← Matrix.mul_assoc,
    ← mulVec_mulVec y _ (↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)]
  simp only [funext_iff, besselIsotropicFrameMatrix_conjTranspose_mul_splitGram_mulVec_apply,
    Pi.zero_apply]

end IsotropicFramePerp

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

/-- A vector orthogonal to both frames is orthogonal to their isotropic parts, for the split form
with middle block `diag(1, …, 1, -N)`. -/
theorem besselFramePerp_le_besselIsotropicFramePerp (N : K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselFramePerp N γ ≤ besselIsotropicFramePerp (middleGram N) γ := by
  intro y hy
  rw [besselFramePerp_eq_ker, LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec] at hy
  rw [besselIsotropicFramePerp_eq_ker, LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec,
    besselIsotropicFramePairMatrix_eq_submatrix, conjTranspose_submatrix, submatrix_id_mulVec, hy,
    Pi.zero_comp]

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

/-- For self-adjoint `N`, if `J γ' = γᴴ J` for the split form `J` of `diag(1_κ, -N)`, the frame
discriminants of `γ` and `γ'` agree. -/
theorem besselFrameDiscriminant_eq_of_splitGram_mul_eq {N : K} (hN : star N = N)
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (h : splitGram ϱ (middleGram N) * γ' = γᴴ * splitGram ϱ (middleGram N)) :
    besselFrameDiscriminant N γ' = besselFrameDiscriminant N γ := by
  simp only [besselFrameDiscriminant_def,
    frameGram_eq_conjTranspose_of_splitGram_mul_eq (isHermitian_middleGram hN) h,
    ← conjTranspose_submatrix, det_conjTranspose, star_star]
  ring

/-- For a translate preserving the split form, the joint Gram determinant is the frame
discriminant times `(-1) ^ (ϱ + 1)`. -/
theorem det_besselFramePairGram {N : K} (hN : star N = N)
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) :
    (besselFramePairGram N γ).det = (-1) ^ (ϱ + 1) * besselFrameDiscriminant N γ := by
  let F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K := besselFrameMatrix
  have hZ := conjTranspose_besselFrameMatrix_mul_splitGram_mul (ϱ := ϱ) (κ := κ) (middleGram N)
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

variable {K : Type*} [Ring K] [StarRing K] [Fintype κ] in
/-- For regular `N`, a vector is orthogonal to `f` for the split form of `diag(1_κ, -N)` exactly
when it has no `e*`- and no `z`-coordinates. -/
theorem conjTranspose_besselFrameMatrix_mul_splitGram_mulVec_eq_zero_iff_of_isLeftRegular
    {N : K} (hN : IsLeftRegular N)
    {w : BesselIndex ϱ κ → K} :
    ((besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ * splitGram ϱ (middleGram N)) *ᵥ w = 0 ↔
      (∀ a : Fin ϱ, w (.inr (.inr a)) = 0) ∧ w (BesselIndex.z ϱ κ) = 0 := by
  rw [besselFrameMatrix_conjTranspose_mul, submatrix_id_mulVec, funext_iff, Fin.forall_fin_succ']
  simp only [Function.comp_apply, Pi.zero_apply, besselFrame_castSucc, besselFrame_last,
    splitGram_mulVec_apply_inl, splitGram_middleGram_mulVec_apply_z, neg_mul, neg_eq_zero,
    hN.mul_left_eq_zero_iff]

section CommRing

variable {K : Type*} [CommRing K] [StarRing K] [Fintype κ]

/-- For `N ≠ 0`, a vector is orthogonal to the frame `f` for the split form of `diag(1_κ, -N)`
exactly when it has no `e*`- and no `z`-coordinates. -/
theorem conjTranspose_besselFrameMatrix_mul_splitGram_mulVec_eq_zero_iff [NoZeroDivisors K]
    {N : K} (hN : N ≠ 0) {w : BesselIndex ϱ κ → K} :
    ((besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ * splitGram ϱ (middleGram N)) *ᵥ w = 0 ↔
      (∀ a : Fin ϱ, w (.inr (.inr a)) = 0) ∧ w (BesselIndex.z ϱ κ) = 0 :=
  conjTranspose_besselFrameMatrix_mul_splitGram_mulVec_eq_zero_iff_of_isLeftRegular
    (IsRegular.of_ne_zero hN).left

/-- **The vectors orthogonal to both frames.** For an isometry `γ` of the split form of
`diag(1_κ, -N)` and regular `N`, a vector `y` is orthogonal to `f` and `γ f` exactly when `y` and
`γ⁻¹ y` have no `e*`- and no `z`-coordinates. -/
theorem mem_besselFramePerp_iff_apply_eq_zero_of_isLeftRegular {N : K} (hN : IsLeftRegular N)
    {γ : GL (BesselIndex ϱ κ) K}
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram N))) {y : BesselIndex ϱ κ → K} :
    y ∈ besselFramePerp N (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ↔
      ((∀ a : Fin ϱ, y (.inr (.inr a)) = 0) ∧ y (BesselIndex.z ϱ κ) = 0) ∧
        (∀ a : Fin ϱ, (((γ⁻¹ : GL (BesselIndex ϱ κ) K) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y) (.inr (.inr a)) = 0) ∧
        (((γ⁻¹ : GL (BesselIndex ϱ κ) K) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y) (BesselIndex.z ϱ κ) = 0 := by
  -- The products of `y` with `γ f` are those of `γ⁻¹ y` with `f`, as `J γ⁻¹ = γᴴ J`.
  have h : (((γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *
      besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ * splitGram ϱ (middleGram N)) *ᵥ y =
      ((besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K))ᴴ * splitGram ϱ (middleGram N)) *ᵥ
        (((γ⁻¹ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y) := by
    have hJ := mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf hγ
    rw [star_eq_conjTranspose] at hJ
    rw [mulVec_mulVec, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, hJ]
  rw [mem_besselFramePerp_iff, h,
    conjTranspose_besselFrameMatrix_mul_splitGram_mulVec_eq_zero_iff_of_isLeftRegular hN,
    conjTranspose_besselFrameMatrix_mul_splitGram_mulVec_eq_zero_iff_of_isLeftRegular hN]

/-- For `N ≠ 0`, a vector is orthogonal to `f` and `γ f` exactly when neither it nor its preimage
under the isometry `γ` has an `e*`- or `z`-coordinate. -/
theorem mem_besselFramePerp_iff_apply_eq_zero [NoZeroDivisors K] {N : K} (hN : N ≠ 0)
    {γ : GL (BesselIndex ϱ κ) K} (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram N)))
    {y : BesselIndex ϱ κ → K} :
    y ∈ besselFramePerp N (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ↔
      ((∀ a : Fin ϱ, y (.inr (.inr a)) = 0) ∧ y (BesselIndex.z ϱ κ) = 0) ∧
        (∀ a : Fin ϱ, ((γ⁻¹).val *ᵥ y) (.inr (.inr a)) = 0) ∧
        ((γ⁻¹).val *ᵥ y) (BesselIndex.z ϱ κ) = 0 :=
  mem_besselFramePerp_iff_apply_eq_zero_of_isLeftRegular (IsRegular.of_ne_zero hN).left hγ

end CommRing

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
