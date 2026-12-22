/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Projection onto a frame for a Hermitian form

If `Xᴴ * J * X` is invertible, `Matrix.frameProjector J X` is the projection onto the column
space of `X` that is self-adjoint relative to the Hermitian form `J`. The construction does
not require the ambient form itself to be nonsingular.

The *modified Gram projection* `Matrix.gramProjection γ J X Y` is the formula
`Y * (γ (Yᴴ * J * Y) * (Yᴴ * J * X))`, with an arbitrary function `γ` in the place of the inversion
of the Gram matrix of `Y`. It equals `Matrix.frameProjector J Y * X` when `γ` inverts the Gram
matrix of `Y`; for other `Y` it need not be a projection of `X`. For smooth `γ` it is smooth in `Y`
everywhere, also at the frames whose Gram matrix is singular.

## Provenance

`Matrix.frameProjector_mul_right` is adapted from `New.Exchange.mul_gram_inv_mul_of_isUnit_det` in
`src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which states it for complex matrices and the image of a second frame under the projection.
`Matrix.gramProjection` is adapted from `New.Exchange.frameProjection` in the same file, which is
the case of a diagonal form of signs and the frame `(1, 0)`.
-/

public section

namespace Matrix

variable {R n m : Type*} [CommRing R] [Fintype n] [Fintype m] [DecidableEq m]

section

variable [Star R]

/-- The Gram-inverse formula for the projection onto the columns of `X` relative to `J`.
It is a projection onto those columns when `Xᴴ * J * X` is invertible. -/
noncomputable def frameProjector (J : Matrix n n R) (X : Matrix n m R) : Matrix n n R :=
  X * ((Xᴴ * J * X)⁻¹ * (Xᴴ * J))

/-- The defining formula of the frame projector. -/
theorem frameProjector_def (J : Matrix n n R) (X : Matrix n m R) :
    frameProjector J X = X * ((Xᴴ * J * X)⁻¹ * (Xᴴ * J)) := (rfl)

/-- The frame projector is zero when the Gram matrix is not a unit. -/
@[simp]
theorem frameProjector_of_not_isUnit {J : Matrix n n R} {X : Matrix n m R}
    (hX : ¬IsUnit (Xᴴ * J * X)) : frameProjector J X = 0 := by
  rw [frameProjector_def, nonsing_inv_apply_not_isUnit _ (hX ∘ (isUnit_iff_isUnit_det _).mpr)]
  simp

/-- The frame projector fixes the columns when their Gram matrix is invertible. -/
@[simp]
theorem frameProjector_mul_frame {J : Matrix n n R} {X : Matrix n m R}
    (hX : IsUnit (Xᴴ * J * X)) : frameProjector J X * X = X := by
  calc
    frameProjector J X * X = X * ((Xᴴ * J * X)⁻¹ * (Xᴴ * J * X)) := by
      simp only [frameProjector_def, Matrix.mul_assoc]
    _ = X := by rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hX), Matrix.mul_one]

/-- The frame projector is idempotent. It is zero when the Gram matrix is not a unit. -/
theorem isIdempotentElem_frameProjector (J : Matrix n n R) (X : Matrix n m R) :
    IsIdempotentElem (frameProjector J X) := by
  by_cases hX : IsUnit (Xᴴ * J * X)
  · calc
      frameProjector J X * frameProjector J X =
          (frameProjector J X * X) * ((Xᴴ * J * X)⁻¹ * (Xᴴ * J)) := by
        rw [Matrix.mul_assoc, ← frameProjector_def]
      _ = frameProjector J X := by rw [frameProjector_mul_frame hX, ← frameProjector_def]
  · simp [frameProjector_of_not_isUnit hX, IsIdempotentElem]

/-- For an invertible Gram matrix, the frame projector has the same column space as the frame. -/
theorem range_mulVecLin_frameProjector {J : Matrix n n R} {X : Matrix n m R}
    (hX : IsUnit (Xᴴ * J * X)) :
    LinearMap.range (frameProjector J X).mulVecLin = LinearMap.range X.mulVecLin := by
  apply le_antisymm
  · rw [frameProjector_def, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · conv_lhs => rw [← frameProjector_mul_frame hX, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

/-- If a unit `K` intertwines the frame projectors of `X` and `Y`, and the Gram matrix of `Y`
is a unit, then the columns of `Y` are linear combinations of those of `K * X`. -/
theorem exists_eq_mul_mul_of_mul_frameProjector_eq {l : Type*} [Fintype l] [DecidableEq l]
    [DecidableEq n] {J K : Matrix n n R} {X : Matrix n m R} {Y : Matrix n l R}
    (hY : IsUnit (Yᴴ * J * Y)) (hK : IsUnit K)
    (h : K * frameProjector J X = frameProjector J Y * K) :
    ∃ C : Matrix m l R, Y = K * X * C := by
  let Z := K⁻¹ * Y
  have hKZ : K * Z = Y := by
    dsimp only [Z]
    exact mul_nonsing_inv_cancel_left K Y ((isUnit_iff_isUnit_det _).mp hK)
  refine ⟨(Xᴴ * J * X)⁻¹ * Xᴴ * J * Z, ?_⟩
  calc
    Y = frameProjector J Y * (K * Z) := by rw [hKZ, frameProjector_mul_frame hY]
    _ = K * frameProjector J X * Z := by rw [← Matrix.mul_assoc, ← h]
    _ = _ := by simp only [frameProjector_def, Matrix.mul_assoc]

end

/-- The frame projector depends only on the span of the columns: it does not change when the frame
is multiplied on the right by an invertible matrix. -/
@[simp]
theorem frameProjector_mul_right [StarRing R] (J : Matrix n n R) (X : Matrix n m R)
    {C : Matrix m m R} (hC : IsUnit C) : frameProjector J (X * C) = frameProjector J X := by
  have hCdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC
  have hCdet' : IsUnit Cᴴ.det := by rw [det_conjTranspose]; exact hCdet.star
  have h_gram : (X * C)ᴴ * J * (X * C) = Cᴴ * (Xᴴ * J * X) * C := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [frameProjector_def, frameProjector_def, h_gram, mul_inv_rev, mul_inv_rev, conjTranspose_mul]
  simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hCdet,
    nonsing_inv_mul_cancel_left _ _ hCdet']

/-- The frame projector is self-adjoint relative to the Hermitian form `J`. -/
theorem star_frameProjector_mul [StarRing R] {J : Matrix n n R} (hJ : J.IsHermitian)
    (X : Matrix n m R) :
    star (frameProjector J X) * J = J * frameProjector J X := by
  simp [frameProjector_def, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv,
    hJ.eq, Matrix.mul_assoc]

end Matrix

/-! ### Modified Gram projections -/

namespace Matrix

variable {R n m p : Type*} [Fintype n] [Fintype m]

section

variable [AddCommMonoid R] [Mul R] [Star R]

/-- The *modified Gram projection* of the columns of `X` along the frame `Y`: the formula for the
projection to the span of `Y`, orthogonal for the form `J`, with the function `γ` in the place of
the inversion of the Gram matrix `Yᴴ * J * Y`. It is that projection of `X` where `γ` inverts
the Gram matrix (`gramProjection_eq_frameProjector_mul`). -/
def gramProjection (γ : Matrix m m R → Matrix m m R) (J : Matrix n n R) (X : Matrix n p R)
    (Y : Matrix n m R) : Matrix n p R :=
  Y * (γ (Yᴴ * J * Y) * (Yᴴ * J * X))

/-- The defining formula of `gramProjection`. -/
theorem gramProjection_def (γ : Matrix m m R → Matrix m m R) (J : Matrix n n R)
    (X : Matrix n p R) (Y : Matrix n m R) :
    gramProjection γ J X Y = Y * (γ (Yᴴ * J * Y) * (Yᴴ * J * X)) :=
  (rfl)

end

variable [CommRing R] [DecidableEq m] {γ : Matrix m m R → Matrix m m R} {J : Matrix n n R}

/-- Where `γ` inverts the Gram matrix of `Y`, the modified Gram projection of `X` is the image of
`X` under the frame projector of `Y`. -/
theorem gramProjection_eq_frameProjector_mul [Star R] {Y : Matrix n m R}
    (hY : γ (Yᴴ * J * Y) = (Yᴴ * J * Y)⁻¹) (X : Matrix n p R) :
    gramProjection γ J X Y = frameProjector J Y * X := by
  rw [gramProjection_def, frameProjector_def, hY]
  simp only [Matrix.mul_assoc]

/-- The modified Gram projection does not change when the frame `Y` is multiplied on the right by an
invertible matrix, if `γ` inverts the Gram matrices of both frames. The hypothesis on `Y * C` is
stated with `(Y * C)ᴴ` expanded to `Cᴴ * Yᴴ`, its simp normal form. -/
@[simp]
theorem gramProjection_mul_right [StarRing R] {Y : Matrix n m R} {C : Matrix m m R}
    (hY : γ (Yᴴ * J * Y) = (Yᴴ * J * Y)⁻¹)
    (hYC : γ (Cᴴ * Yᴴ * J * (Y * C)) = (Cᴴ * Yᴴ * J * (Y * C))⁻¹) (hC : IsUnit C)
    (X : Matrix n p R) : gramProjection γ J X (Y * C) = gramProjection γ J X Y := by
  rw [← conjTranspose_mul] at hYC
  rw [gramProjection_eq_frameProjector_mul hYC, gramProjection_eq_frameProjector_mul hY,
    frameProjector_mul_right J Y hC]

end Matrix
