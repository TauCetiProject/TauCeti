/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Matrix
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basis
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean
import TauCeti.LinearAlgebra.TotallyReal.Finrank

/-!
# Real matrices acting on frames of real subspaces of `ℂⁿ`

A real `(n ⊕ n) × (n ⊕ n)` matrix `P` acts on `ℂⁿ` as the real-linear map `Matrix.realCoordLin P`
with matrix `P` in the real basis `(e, i e)` of the standard basis `e`, that is, in the real
coordinates `(Re z, Im z)` of `TauCeti.complexToRealPi`. It moves the columns of a frame `U` to
the columns of `Matrix.realCoordMul P U`, a frame of the image `P (U ℝⁿ)`
(`Matrix.realImage_realCoordMul`); for the realification of a complex matrix `W` this is
multiplication by `W` (`Matrix.realCoordMul_realify`).

In the basis `(e, i e)` the symplectic form `Im ⟪·, ·⟫` of `ℂⁿ` has the matrix `-Matrix.J`
(`OrthonormalBasis.toMatrix_reindex_sumComm_imInnerSymplecticForm`), so a real matrix `P` preserves
it exactly when `P` is symplectic (`Matrix.isIsometry_realCoordLin_iff`). Every real-linear map of
`ℂⁿ` acts by its matrix in this basis (`Matrix.realCoordLin_toMatrix`), so the real-linear maps
preserving `Im ⟪·, ·⟫` are the symplectic matrices acting in real coordinates
(`Matrix.toMatrix_mem_symplecticGroup_iff_isIsometry`). A symplectic `P`
also preserves the pairings of the columns of a frame
(`Matrix.map_im_conjTranspose_mul_self_realCoordMul`). The frame of the image of a Lagrangian
under a symplectic matrix is then again invertible (`Matrix.det_realCoordMul_ne_zero`), so the
image is again Lagrangian. The frame of `ℝⁿ` itself is the identity matrix, and `ℝⁿ` is Lagrangian
(`TauCeti.isLagrangian_realSubspace`).

## Main declarations

* `Matrix.realCoordLin`: a real matrix acting on `ℂⁿ` in real coordinates.
* `TauCeti.isLagrangian_realSubspace`: `ℝⁿ` is a Lagrangian subspace of `ℂⁿ`.
* `Matrix.isIsometry_realCoordLin`: a symplectic matrix preserves `Im ⟪·, ·⟫`, and
  `Matrix.isIsometry_realCoordLin_iff`: only a symplectic matrix does.
* `Matrix.toMatrix_mem_symplecticGroup_iff_isIsometry`: a real-linear map of `ℂⁿ` preserves
  `Im ⟪·, ·⟫` exactly when its matrix in real coordinates is symplectic.
* `Matrix.realCoordMul`: a real matrix acting on the columns of a frame.
* `Matrix.map_im_conjTranspose_mul_self_realCoordMul`: a symplectic matrix preserves the
  pairings `Im ⟪Uⱼ, Uₖ⟫` of the columns of a frame.
* `Matrix.det_realCoordMul_ne_zero`: a symplectic matrix moves an invertible Lagrangian frame to
  an invertible frame.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.3 (the action of the symplectic group on the Lagrangian
  Grassmannian).
-/

public section

noncomputable section

open TauCeti
open scoped Matrix

namespace EuclideanSpace

variable {n : Type*} [Fintype n]

/-- The coordinates of a vector in the real basis `(e, i e)` of the standard basis `e` are its
real coordinates `(Re z, Im z)`. -/
theorem basisFun_imInnerSymplecticBasis_reindex_sumComm_repr (v : EuclideanSpace ℂ n) :
    ⇑(((basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n)).repr v) =
      complexToRealPi n (WithLp.ofLp v) := by
  ext (j | j) <;> simp [complexToRealPi_apply]

end EuclideanSpace

namespace TauCeti

/-- The real subspace `ℝⁿ` is a Lagrangian subspace of `ℂⁿ` for the symplectic form
`Im ⟪·, ·⟫`. -/
theorem isLagrangian_realSubspace {n : Type*} [Fintype n] :
    (imInnerSymplecticForm (EuclideanSpace ℂ n)).IsLagrangian (realSubspace n) := by
  refine isLagrangian_imInnerSymplecticForm_iff.2 ⟨fun v hv w hw ↦ ?_, ?_⟩
  · simp only [PiLp.inner_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Complex.mul_im, (mem_realSubspace.1 hv) i, (mem_realSubspace.1 hw) i]
  · refine isMaximalTotallyReal_realSubspace.two_mul_finrank_eq fun v w h ↦ ?_
    have h' : Complex.I • (v : EuclideanSpace ℂ n) = Complex.I • (w : EuclideanSpace ℂ n) := by
      simpa using h
    exact Subtype.ext (smul_right_injective _ Complex.I_ne_zero h')

end TauCeti

namespace Matrix

variable {n : Type*} [Fintype n]

/-! ### Real matrices acting on `ℂⁿ` in real coordinates -/

section RealCoordLin

variable [DecidableEq n]

/-- The real-linear map of `ℂⁿ` with matrix `P` in the real basis `(e, i e)` of the standard
basis `e`, that is, in the real coordinates `(Re z, Im z)` of `TauCeti.complexToRealPi`
(`Matrix.complexToRealPi_realCoordLin`). In this basis a complex matrix `W` has the matrix
`W.realify` (`Matrix.realCoordLin_realify`), and `Im ⟪·, ·⟫` has the matrix `-Matrix.J`. -/
def realCoordLin (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n :=
  toLin ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n))
    ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n)) P

/-- In real coordinates, `Matrix.realCoordLin P` is multiplication by `P`. -/
@[simp]
theorem complexToRealPi_realCoordLin (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (v : EuclideanSpace ℂ n) :
    complexToRealPi n (WithLp.ofLp (realCoordLin P v)) =
      P *ᵥ complexToRealPi n (WithLp.ofLp v) := by
  have h := LinearMap.toMatrix_mulVec_repr
    ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n))
    ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n))
    (realCoordLin P) v
  rw [realCoordLin, LinearMap.toMatrix_toLin,
    EuclideanSpace.basisFun_imInnerSymplecticBasis_reindex_sumComm_repr,
    EuclideanSpace.basisFun_imInnerSymplecticBasis_reindex_sumComm_repr] at h
  exact h.symm

theorem realCoordLin_apply (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (v : EuclideanSpace ℂ n) :
    realCoordLin P v =
      WithLp.toLp 2 ((complexToRealPi n).symm (P *ᵥ complexToRealPi n (WithLp.ofLp v))) := by
  rw [← complexToRealPi_realCoordLin, ContinuousLinearEquiv.symm_apply_apply, WithLp.toLp_ofLp]

theorem realCoordLin_mul (P Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    realCoordLin (P * Q) = realCoordLin P ∘ₗ realCoordLin Q :=
  toLin_mul _ _ _ P Q

@[simp]
theorem realCoordLin_one : realCoordLin (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = LinearMap.id :=
  toLin_one _

/-- A real-linear map of `ℂⁿ` has only one matrix in real coordinates: `Matrix.realCoordLin` is
injective. -/
@[simp]
theorem realCoordLin_inj {P Q : Matrix (n ⊕ n) (n ⊕ n) ℝ} :
    realCoordLin P = realCoordLin Q ↔ P = Q :=
  (toLin _ _).injective.eq_iff

/-- On the realification of a complex matrix `W`, `Matrix.realCoordLin` is multiplication by
`W`. -/
@[simp]
theorem realCoordLin_realify (W : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    realCoordLin W.realify v = WithLp.toLp 2 (W *ᵥ WithLp.ofLp v) := by
  simp [realCoordLin_apply, ← complexToRealPi_mulVec]

/-- An invertible real matrix acts injectively on `ℂⁿ`. -/
theorem realCoordLin_injective {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hP : IsUnit P) :
    Function.Injective (realCoordLin P) :=
  Function.LeftInverse.injective (g := realCoordLin P⁻¹) fun v ↦ by
    rw [← LinearMap.comp_apply, ← realCoordLin_mul,
      nonsing_inv_mul P ((isUnit_iff_isUnit_det P).1 hP), realCoordLin_one, LinearMap.id_apply]

/-- **A real matrix preserves `Im ⟪·, ·⟫` exactly when it is symplectic.** In the real basis
`(e, i e)` the form `Im ⟪·, ·⟫` has the matrix `-Matrix.J`, which a matrix preserves exactly when
it preserves `Matrix.J`. -/
theorem isIsometry_realCoordLin_iff {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} :
    BilinForm.IsIsometry (imInnerSymplecticForm (EuclideanSpace ℂ n)).toBilinForm
      (realCoordLin P) ↔ P ∈ symplecticGroup n ℝ := by
  rw [BilinForm.isIsometry_iff_toMatrix
      ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n)),
    realCoordLin, LinearMap.toMatrix_toLin,
    OrthonormalBasis.toMatrix_reindex_sumComm_imInnerSymplecticForm, Matrix.mul_neg,
    Matrix.neg_mul, neg_inj, SymplecticGroup.mem_iff']

/-- **A symplectic matrix preserves the symplectic form of `ℂⁿ`.** A symplectic matrix acts on
`ℂⁿ` as an isometry of `Im ⟪·, ·⟫`. -/
theorem isIsometry_realCoordLin {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hP : P ∈ symplecticGroup n ℝ) :
    BilinForm.IsIsometry (imInnerSymplecticForm (EuclideanSpace ℂ n)).toBilinForm
      (realCoordLin P) :=
  isIsometry_realCoordLin_iff.2 hP

/-- The real-linear map of `ℂⁿ` acting by the matrix of `f` in real coordinates is `f`. -/
@[simp]
theorem realCoordLin_toMatrix (f : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n) :
    realCoordLin (LinearMap.toMatrix
      ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n))
      ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n)) f) =
      f :=
  toLin_toMatrix _ _ f

/-- **The matrix of a real-linear map preserving `Im ⟪·, ·⟫` is symplectic.** A real-linear map of
`ℂⁿ` preserves `Im ⟪·, ·⟫` exactly when its matrix in the real basis `(e, i e)` is symplectic. -/
theorem toMatrix_mem_symplecticGroup_iff_isIsometry
    {f : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n} :
    LinearMap.toMatrix
        ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n))
        ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n)) f ∈
          symplecticGroup n ℝ ↔
      BilinForm.IsIsometry (imInnerSymplecticForm (EuclideanSpace ℂ n)).toBilinForm f := by
  rw [← isIsometry_realCoordLin_iff, realCoordLin_toMatrix]

end RealCoordLin

/-! ### Real matrices acting on frames -/

/-- The matrix whose columns are the columns of `U` moved by the real-linear map of `ℂⁿ` with
matrix `P` in real coordinates (`Matrix.realCoordLin`). It frames the image `P (U ℝⁿ)`
(`Matrix.realImage_realCoordMul`). -/
def realCoordMul (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ) : Matrix n n ℂ :=
  of fun i j ↦ (complexToRealPi n).symm (P *ᵥ complexToRealPi n (Uᵀ j)) i

theorem realCoordMul_apply (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ) (i j : n) :
    realCoordMul P U i j = (complexToRealPi n).symm (P *ᵥ complexToRealPi n (Uᵀ j)) i :=
  (rfl)

/-- In real coordinates, the columns of `Matrix.realCoordMul P U` are those of `U` multiplied by
`P`. -/
@[simp]
theorem complexToRealPi_transpose_realCoordMul (P : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (U : Matrix n n ℂ) (j : n) :
    complexToRealPi n ((realCoordMul P U)ᵀ j) = P *ᵥ complexToRealPi n (Uᵀ j) := by
  have hcol : (realCoordMul P U)ᵀ j = (complexToRealPi n).symm (P *ᵥ complexToRealPi n (Uᵀ j)) :=
    funext fun i ↦ (transpose_apply _ j i).trans (realCoordMul_apply P U i j)
  rw [hcol, ContinuousLinearEquiv.apply_symm_apply]

/-- `Matrix.realCoordMul` is jointly continuous in the matrix and the frame. -/
@[fun_prop]
theorem _root_.Continuous.matrix_realCoordMul {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (n ⊕ n) (n ⊕ n) ℝ} {g : X → Matrix n n ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ realCoordMul (f x) (g x) := by
  unfold realCoordMul
  fun_prop

theorem realCoordMul_mul (P Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ) :
    realCoordMul (P * Q) U = realCoordMul P (realCoordMul Q U) := by
  ext i j
  rw [realCoordMul_apply P, complexToRealPi_transpose_realCoordMul, mulVec_mulVec,
    realCoordMul_apply]

/-- On the realification of a complex matrix `W`, `Matrix.realCoordMul` is multiplication by
`W`. -/
@[simp]
theorem realCoordMul_realify (W U : Matrix n n ℂ) : realCoordMul W.realify U = W * U := by
  ext i j
  rw [realCoordMul_apply, ← complexToRealPi_mulVec, ContinuousLinearEquiv.symm_apply_apply]
  simp [mulVec, dotProduct, Matrix.mul_apply]

variable [DecidableEq n]

/-- The columns of `Matrix.realCoordMul P U` are the columns of `U` moved by
`Matrix.realCoordLin P`. -/
theorem toLp_transpose_realCoordMul (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ) (j : n) :
    WithLp.toLp 2 ((realCoordMul P U)ᵀ j) = realCoordLin P (WithLp.toLp 2 (Uᵀ j)) := by
  rw [realCoordLin_apply, WithLp.ofLp_toLp, ← complexToRealPi_transpose_realCoordMul,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The image under `Matrix.realCoordMul P U` of a real vector `x` is the image of `U x` under
`Matrix.realCoordLin P`. -/
theorem toLp_realCoordMul_mulVec_ofReal (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ)
    (x : n → ℝ) :
    WithLp.toLp 2 (realCoordMul P U *ᵥ fun k ↦ (x k : ℂ)) =
      realCoordLin P (WithLp.toLp 2 (U *ᵥ fun k ↦ (x k : ℂ))) := by
  -- Both sides are the real combination `∑ j, x j • _` of the moved columns.
  have hcols (V : Matrix n n ℂ) : (V *ᵥ fun k ↦ (x k : ℂ)) = ∑ j, x j • Vᵀ j := by
    ext k
    simp [mulVec, dotProduct, mul_comm]
  rw [hcols, hcols, WithLp.toLp_sum, WithLp.toLp_sum, map_sum]
  simp only [WithLp.toLp_smul, map_smul, toLp_transpose_realCoordMul]

/-- `Matrix.realCoordMul P U` frames the image of `U ℝⁿ` under `Matrix.realCoordLin P`. -/
@[simp]
theorem realImage_realCoordMul (P : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (U : Matrix n n ℂ) : (realCoordMul P U).realImage = U.realImage.map (realCoordLin P) := by
  ext v
  simp only [mem_realImage_iff_exists_mulVec, Submodule.mem_map, toLp_realCoordMul_mulVec_ofReal,
    exists_exists_eq_and]

@[simp]
theorem realCoordMul_one (U : Matrix n n ℂ) : realCoordMul 1 U = U := by
  ext i j
  simp [realCoordMul_apply]

/-- Moving the columns of `U` by a symplectic matrix `P` does not change their pairings
`Im ⟪Uⱼ, Uₖ⟫` (`Matrix.isIsometry_realCoordLin`). -/
theorem map_im_conjTranspose_mul_self_realCoordMul {P : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hP : P ∈ symplecticGroup n ℝ) (U : Matrix n n ℂ) :
    ((realCoordMul P U)ᴴ * realCoordMul P U).map Complex.im = (Uᴴ * U).map Complex.im := by
  ext j k
  have h := BilinForm.isIsometry_iff.1 (isIsometry_realCoordLin hP) (WithLp.toLp 2 (Uᵀ j))
    (WithLp.toLp 2 (Uᵀ k))
  rw [← toLp_transpose_realCoordMul, ← toLp_transpose_realCoordMul] at h
  simpa [Matrix.mul_apply, PiLp.inner_apply, mul_comm] using h

/-- **The image of a Lagrangian frame under a symplectic matrix is invertible.** If `U` is
invertible and `U ℝⁿ` is Lagrangian, then the frame `Matrix.realCoordMul P U` of its image under a
symplectic matrix `P` is invertible. Together with
`Matrix.map_im_conjTranspose_mul_self_realCoordMul`, the image is again Lagrangian. -/
theorem det_realCoordMul_ne_zero {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hP : P ∈ symplecticGroup n ℝ)
    {U : Matrix n n ℂ} (hU : IsUnit U) (hUL : (Uᴴ * U).map Complex.im = 0) :
    (realCoordMul P U).det ≠ 0 := by
  refine det_ne_zero_of_map_im_conjTranspose_mul_self_eq_zero ?_ fun x hx ↦ ?_
  · rw [map_im_conjTranspose_mul_self_realCoordMul hP, hUL]
  · -- `P` and `U` are injective, so `P U x = 0` forces `x = 0`.
    have hPx : realCoordLin P (WithLp.toLp 2 (U *ᵥ fun k ↦ (x k : ℂ))) = realCoordLin P 0 := by
      rw [← toLp_realCoordMul_mulVec_ofReal, hx, map_zero, WithLp.toLp_zero]
    have hUx : (U *ᵥ fun k ↦ (x k : ℂ)) = U *ᵥ 0 := by
      simpa using congrArg WithLp.ofLp (realCoordLin_injective
        ((isUnit_iff_isUnit_det P).2 (SymplecticGroup.symplectic_det hP)) hPx)
    ext k
    simpa using congrFun (mulVec_injective_iff_isUnit.2 hU hUx) k

end Matrix
