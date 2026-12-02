/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Matrix
public import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Pair
public import TauCeti.LinearAlgebra.TotallyReal.Lagrangian

/-!
# Symplectic naturality of the Maslov index of a pair of Lagrangian paths

The Maslov index of a pair of paths of Lagrangians `Λ t = γ t ℝⁿ` and `Λ' t = δ t ℝⁿ` of `ℂⁿ`
(`Matrix.UnitaryGroup.pairMaslovIndex`) is defined through unitary frames, and it is invariant
under moving both paths by a path of unitary matrices
(`Matrix.UnitaryGroup.pairMaslovIndex_mul_mul`). Robbin and Salamon's naturality axiom is
invariance under the larger group of real symplectic matrices, which is the group of changes of
symplectic trivialization. This file proves it: moving both paths by a path `Ψ` of symplectic
matrices does not change the pair index,
`μ(Ψ Λ, Ψ Λ') = μ(Λ, Λ')` (`Matrix.UnitaryGroup.pairMaslovIndex_imageUnitaryFrame`).

A real `(n ⊕ n) × (n ⊕ n)` matrix `P` acts on `ℂⁿ` as a real-linear map, through the real
coordinates `(Re z, Im z)` of `TauCeti.complexToRealPi` (`Matrix.realCoordLin`); for the
realification of a complex matrix `W` this is multiplication by `W`
(`Matrix.realCoordMul_realify`). It moves the columns of a frame `U` to the columns of
`Matrix.realCoordMul P U`, a frame of the image `P (U ℝⁿ)` (`Matrix.realImage_realCoordMul`). In
real coordinates the symplectic form `Im ⟪·, ·⟫` of `ℂⁿ` is the form of `Matrix.J`
(`TauCeti.im_star_dotProduct_eq_J_mulVec_dotProduct`), so a symplectic `P` preserves it
(`Matrix.map_im_conjTranspose_mul_self_realCoordMul`) and maps Lagrangians to Lagrangians. The
frame of the image of a Lagrangian is then invertible
(`Matrix.det_realCoordMul_ne_zero`), and its real orthonormalization is a unitary
frame of the image (`TauCeti.GLSymplectic.imageUnitaryFrame`), continuous in `P` and `U`.

The proof of naturality joins the identity to `Ψ` inside the symplectic group, which is path
connected, and moves the two paths of Lagrangians along the way. Each symplectic matrix is a
linear isomorphism, so at the two ends of the paths the intersections keep their dimension, and the
homotopy axiom with moving endpoints
(`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_homotopy_of_finrank_eq`) applies. The general form
(`Matrix.UnitaryGroup.pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin`) accepts any unitary
frames of the moved Lagrangians.

## Main declarations

* `Matrix.realCoordLin`, `Matrix.realCoordMul`: a real matrix acting on `ℂⁿ` and on frames.
* `TauCeti.GLSymplectic.imageUnitaryFrame`: a unitary frame of the image of a Lagrangian under a
  symplectic matrix.
* `Matrix.UnitaryGroup.pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin`,
  `Matrix.UnitaryGroup.pairMaslovIndex_imageUnitaryFrame`: the naturality axiom.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Theorem 3.2 (the naturality axiom for pairs of Lagrangian paths).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.3 (the action of the symplectic group on the Lagrangian
  Grassmannian).
-/

public section

noncomputable section

open Module TauCeti Matrix.GeneralLinearGroup
open scoped unitInterval Matrix

namespace Matrix

/-! ### Real matrices acting on `ℂⁿ` in real coordinates -/

section RealCoord

variable {n : Type*} [Fintype n]

/-- The real-linear map of `ℂⁿ` whose matrix in the real coordinates `(Re z, Im z)` of
`TauCeti.complexToRealPi` is `P`, that is, in the real basis `(e, i e)` of the standard basis `e`.
In these coordinates a complex matrix `W` has the matrix `W.realify`
(`Matrix.realCoordLin_realify`), and `Im ⟪·, ·⟫` has the matrix `-Matrix.J`. -/
def realCoordLin (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n :=
  (WithLp.linearEquiv 2 ℝ (n → ℂ)).symm.toLinearMap ∘ₗ (complexToRealPi n).symm.toLinearMap ∘ₗ
    P.mulVecLin ∘ₗ (complexToRealPi n).toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (n → ℂ)).toLinearMap

theorem realCoordLin_apply (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (v : EuclideanSpace ℂ n) :
    realCoordLin P v =
      WithLp.toLp 2 ((complexToRealPi n).symm (P *ᵥ complexToRealPi n (WithLp.ofLp v))) :=
  (rfl)

/-- In real coordinates, `Matrix.realCoordLin P` is multiplication by `P`. -/
@[simp]
theorem complexToRealPi_realCoordLin (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (v : EuclideanSpace ℂ n) :
    complexToRealPi n (WithLp.ofLp (realCoordLin P v)) =
      P *ᵥ complexToRealPi n (WithLp.ofLp v) := by
  simp [realCoordLin_apply]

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

/-- The image under `Matrix.realCoordMul P U` of a real vector `x` is the image of `U x` under
`Matrix.realCoordLin P`. -/
theorem realCoordMul_mulVec_ofReal (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ)
    (x : n → ℝ) :
    realCoordMul P U *ᵥ (fun k ↦ (x k : ℂ)) =
      (complexToRealPi n).symm (P *ᵥ complexToRealPi n (U *ᵥ fun k ↦ (x k : ℂ))) := by
  -- Both sides are the real-linear map `L` applied to the combination `∑ j, x j • Uⱼ` of the
  -- columns `Uⱼ` of `U`.
  let L : (n → ℂ) →ₗ[ℝ] (n → ℂ) := (complexToRealPi n).symm.toLinearMap ∘ₗ P.mulVecLin ∘ₗ
    (complexToRealPi n).toLinearMap
  have hU : (U *ᵥ fun k ↦ (x k : ℂ)) = ∑ j, x j • Uᵀ j := by
    ext k
    simp [mulVec, dotProduct, mul_comm]
  have hL (v : n → ℂ) : (complexToRealPi n).symm (P *ᵥ complexToRealPi n v) = L v := (rfl)
  rw [hL, hU, map_sum]
  ext i
  simp only [mulVec, dotProduct, realCoordMul_apply, map_smul, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [L, Complex.real_smul, mul_comm, mul_add]

theorem realCoordLin_mul (P Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    realCoordLin (P * Q) = realCoordLin P ∘ₗ realCoordLin Q := by
  ext v : 1
  simp [realCoordLin_apply, mulVec_mulVec]

theorem realCoordMul_mul (P Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ) :
    realCoordMul (P * Q) U = realCoordMul P (realCoordMul Q U) := by
  ext i j
  rw [realCoordMul_apply P, complexToRealPi_transpose_realCoordMul, mulVec_mulVec,
    realCoordMul_apply]

/-- On the realification of a complex matrix `W`, `Matrix.realCoordLin` is multiplication by
`W`. -/
@[simp]
theorem realCoordLin_realify (W : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    realCoordLin W.realify v = WithLp.toLp 2 (W *ᵥ WithLp.ofLp v) := by
  simp [realCoordLin_apply, ← complexToRealPi_mulVec]

/-- On the realification of a complex matrix `W`, `Matrix.realCoordMul` is multiplication by
`W`. -/
@[simp]
theorem realCoordMul_realify (W U : Matrix n n ℂ) : realCoordMul W.realify U = W * U := by
  ext i j
  rw [realCoordMul_apply, ← complexToRealPi_mulVec, ContinuousLinearEquiv.symm_apply_apply]
  simp [mulVec, dotProduct, Matrix.mul_apply]

/-- `Matrix.realCoordMul P U` frames the image of `U ℝⁿ` under `Matrix.realCoordLin P`. -/
theorem realImage_realCoordMul [DecidableEq n] (P : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (U : Matrix n n ℂ) : (realCoordMul P U).realImage = U.realImage.map (realCoordLin P) := by
  ext v
  simp only [mem_realImage_iff_exists_mulVec, Submodule.mem_map, realCoordMul_mulVec_ofReal]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

variable [DecidableEq n]

@[simp]
theorem realCoordLin_one : realCoordLin (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = LinearMap.id := by
  ext v : 1
  simp [realCoordLin_apply]

/-- An invertible real matrix acts injectively on `ℂⁿ`. -/
theorem injective_realCoordLin {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hP : IsUnit P) :
    Function.Injective (realCoordLin P) := by
  intro v w h
  have h' := congrArg (fun u ↦ complexToRealPi n (WithLp.ofLp u)) h
  simp only [complexToRealPi_realCoordLin] at h'
  exact WithLp.ofLp_injective 2 ((complexToRealPi n).injective
    (mulVec_injective_iff_isUnit.2 hP h'))

@[simp]
theorem realCoordMul_one (U : Matrix n n ℂ) : realCoordMul 1 U = U := by
  ext i j
  simp [realCoordMul_apply]

/-- **A symplectic matrix preserves the symplectic form of `ℂⁿ`.** Moving the columns of `U` by
a symplectic matrix `P` does not change their pairings `Im ⟪Uⱼ, Uₖ⟫`. -/
theorem map_im_conjTranspose_mul_self_realCoordMul {P : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hP : P ∈ symplecticGroup n ℝ) (U : Matrix n n ℂ) :
    ((realCoordMul P U)ᴴ * realCoordMul P U).map Complex.im = (Uᴴ * U).map Complex.im := by
  have hgram (M : Matrix n n ℂ) (j k : n) :
      (Mᴴ * M) j k = star (Mᵀ j) ⬝ᵥ Mᵀ k := by
    simp [Matrix.mul_apply, dotProduct]
  -- In real coordinates `Im ⟪·, ·⟫` is `(a, b) ↦ J a ⬝ᵥ b`, which `P` preserves.
  have hPJ : Pᵀ * (J n ℝ)ᵀ * P = (J n ℝ)ᵀ := by
    have h := SymplecticGroup.mem_iff.1 (SymplecticGroup.transpose_mem hP)
    rw [transpose_transpose] at h
    rw [J_transpose, Matrix.mul_neg, Matrix.neg_mul, h]
  have key (a b : n ⊕ n → ℝ) : J n ℝ *ᵥ (P *ᵥ a) ⬝ᵥ P *ᵥ b = J n ℝ *ᵥ a ⬝ᵥ b := by
    rw [dotProduct_mulVec, mulVec_mulVec, ← vecMul_transpose, vecMul_vecMul, transpose_mul,
      hPJ, vecMul_transpose]
  ext j k
  simp only [map_apply, hgram, im_star_dotProduct_eq_J_mulVec_dotProduct,
    complexToRealPi_transpose_realCoordMul, key]

/-- **A symplectic matrix maps Lagrangian frames to Lagrangian frames.** If `U` is invertible
and `U ℝⁿ` is Lagrangian, then the frame `Matrix.realCoordMul P U` of its image under a symplectic
matrix `P` is invertible. -/
theorem det_realCoordMul_ne_zero {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hP : P ∈ symplecticGroup n ℝ)
    {U : Matrix n n ℂ} (hU : IsUnit U) (hUL : (Uᴴ * U).map Complex.im = 0) :
    (realCoordMul P U).det ≠ 0 := by
  refine det_ne_zero_of_map_im_conjTranspose_mul_self_eq_zero ?_ fun x hx ↦ ?_
  · rw [map_im_conjTranspose_mul_self_realCoordMul hP, hUL]
  · -- `P` and `U` are injective, so `P U x = 0` forces `x = 0`.
    rw [realCoordMul_mulVec_ofReal] at hx
    have h1 : P *ᵥ complexToRealPi n (U *ᵥ fun k ↦ (x k : ℂ)) = 0 := by
      simpa using congrArg (complexToRealPi n) hx
    have h2 := mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det P).2 (SymplecticGroup.symplectic_det hP))
      (h1.trans (mulVec_zero _).symm)
    have h3 : U *ᵥ (fun k ↦ (x k : ℂ)) = 0 := by
      simpa using congrArg (complexToRealPi n).symm h2
    have h4 := mulVec_injective_iff_isUnit.2 hU (h3.trans (mulVec_zero _).symm)
    ext k
    simpa using congrFun h4 k

end RealCoord

end Matrix

/-! ### Unitary frames of images of Lagrangians under symplectic matrices -/

open Matrix

namespace TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The columns of a unitary matrix `U` are orthogonal for `Im ⟪·, ·⟫`: `U ℝⁿ` is Lagrangian. -/
private theorem map_im_conjTranspose_mul_self_unitary (U : unitaryGroup n ℂ) :
    ((U : Matrix n n ℂ)ᴴ * U).map Complex.im = 0 := by
  rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.property]
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The invertible frame `Matrix.realCoordMul Ψ U` of `Ψ (U ℝⁿ)`. -/
private def realCoordMulUnit (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) : GL n ℂ :=
  ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
    (det_realCoordMul_ne_zero (mem_iff_mem_symplecticGroup.1 Ψ.property) (Unitary.toUnits U).isUnit
      (map_im_conjTranspose_mul_self_unitary U)))).unit

private theorem coe_realCoordMulUnit (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) :
    (realCoordMulUnit Ψ U : Matrix n n ℂ) =
      realCoordMul ((Ψ : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) U :=
  IsUnit.unit_spec _

/-- **A unitary frame of the image of a Lagrangian under a symplectic matrix.** The image
`Ψ (U ℝⁿ)` of the Lagrangian `U ℝⁿ` under a symplectic matrix `Ψ`, acting on `ℂⁿ` in real
coordinates (`Matrix.realCoordLin`), is again Lagrangian; this is the real orthonormalization of
its frame `Matrix.realCoordMul Ψ U`, which is unitary. -/
def imageUnitaryFrame (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) : unitaryGroup n ℂ :=
  ⟨realOrthonormalize (realCoordMulUnit Ψ U), realOrthonormalize_mem_unitaryGroup (by
    rw [coe_realCoordMulUnit,
      map_im_conjTranspose_mul_self_realCoordMul (mem_iff_mem_symplecticGroup.1 Ψ.property),
      map_im_conjTranspose_mul_self_unitary])⟩

/-- `TauCeti.GLSymplectic.imageUnitaryFrame Ψ U` frames the image of `U ℝⁿ` under `Ψ`. -/
theorem realImage_imageUnitaryFrame (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) :
    (imageUnitaryFrame Ψ U : Matrix n n ℂ).realImage =
      (U : Matrix n n ℂ).realImage.map
        (realCoordLin ((Ψ : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) := by
  rw [imageUnitaryFrame, Subtype.coe_mk, realImage_realOrthonormalize, coe_realCoordMulUnit,
    realImage_realCoordMul]

/-- The identity moves no frame. -/
@[simp]
theorem imageUnitaryFrame_one (U : unitaryGroup n ℂ) : imageUnitaryFrame 1 U = U := by
  have h : (realCoordMulUnit 1 U : Matrix n n ℂ) = U := by simp [coe_realCoordMulUnit]
  refine Subtype.ext ?_
  rw [imageUnitaryFrame, Subtype.coe_mk,
    coe_realOrthonormalize_of_map_re_conjTranspose_mul_self_eq_one, h]
  rw [h, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.property,
    Matrix.map_one _ Complex.zero_re Complex.one_re]

open scoped Matrix.Norms.L2Operator in
theorem continuous_imageUnitaryFrame :
    Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦ imageUnitaryFrame p.1 p.2 := by
  have hP : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦
      ((p.1 : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
    Units.continuous_val.comp (continuous_subtypeVal.comp continuous_fst)
  have hU : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦ (p.2 : Matrix n n ℂ) :=
    continuous_subtypeVal.comp continuous_snd
  have hM : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦
      realCoordMul ((p.1 : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) p.2 :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp
      ((complexToRealPi n).symm.continuous.comp (hP.matrix_mulVec
        ((complexToRealPi n).continuous.comp (continuous_pi fun k ↦ hU.matrix_elem k j))))
  have hM' : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦ realCoordMulUnit p.1 p.2 :=
    (Units.isOpenEmbedding_val (R := Matrix n n ℂ)).continuous_iff.2
      (hM.congr fun p ↦ (coe_realCoordMulUnit p.1 p.2).symm)
  exact (Units.continuous_val.comp (continuous_realOrthonormalize hM')).subtype_mk _

/-- A symplectic matrix carries the intersection of two Lagrangians onto the intersection of
their images, so the two intersections have the same dimension. -/
theorem finrank_realImage_imageUnitaryFrame_inf (Ψ : GLSymplectic n ℝ)
    (U V : unitaryGroup n ℂ) :
    finrank ℝ ((imageUnitaryFrame Ψ U : Matrix n n ℂ).realImage ⊓
        (imageUnitaryFrame Ψ V : Matrix n n ℂ).realImage : Submodule ℝ (EuclideanSpace ℂ n)) =
      finrank ℝ ((U : Matrix n n ℂ).realImage ⊓ (V : Matrix n n ℂ).realImage :
        Submodule ℝ (EuclideanSpace ℂ n)) := by
  have hinj := injective_realCoordLin (Units.isUnit (Ψ : GL (n ⊕ n) ℝ))
  rw [realImage_imageUnitaryFrame, realImage_imageUnitaryFrame, ← Submodule.map_inf _ hinj]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

end TauCeti.GLSymplectic

/-! ### The naturality axiom -/

namespace Matrix.UnitaryGroup

open TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Symplectic naturality of the pair index.** Let `Ψ` be a path of symplectic matrices, and
let `γ'` and `δ'` be paths of unitary frames of the images `Ψ t (γ t ℝⁿ)` and `Ψ t (δ t ℝⁿ)` of
the paths of Lagrangians framed by `γ` and `δ`. Then the pairs `(γ', δ')` and `(γ, δ)` have the
same pair index: `μ(Ψ Λ, Ψ Λ') = μ(Λ, Λ')`. -/
theorem pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin {A B : GLSymplectic n ℝ}
    (Ψ : Path A B) {U V U' V' X Y X' Y' : unitaryGroup n ℂ} (γ : Path U V) (δ : Path U' V')
    (γ' : Path X Y) (δ' : Path X' Y')
    (hγ : ∀ t, (γ' t : Matrix n n ℂ).realImage = (γ t : Matrix n n ℂ).realImage.map
      (realCoordLin ((Ψ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)))
    (hδ : ∀ t, (δ' t : Matrix n n ℂ).realImage = (δ t : Matrix n n ℂ).realImage.map
      (realCoordLin ((Ψ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :
    pairMaslovIndex γ' δ' = pairMaslovIndex γ δ := by
  -- Join the identity to `Ψ` through the symplectic matrices `g (s, t) = c s A⁻¹ Ψ (s t)`, where
  -- `c` joins `1` to `A`, and move the two paths of Lagrangians along it. At the ends `t = 0`
  -- and `t = 1` the pairs move by a symplectic matrix, so their intersections keep their
  -- dimension.
  let c := PathConnectedSpace.somePath (1 : GLSymplectic n ℝ) A
  let g : C(I × I, GLSymplectic n ℝ) := ⟨fun p ↦ c p.1 * A⁻¹ * Ψ (p.1 * p.2), by fun_prop⟩
  let F : C(I × I, unitaryGroup n ℂ) :=
    ⟨fun p ↦ imageUnitaryFrame (g p) (γ p.2),
      continuous_imageUnitaryFrame.comp (f := fun p : I × I ↦ (g p, γ p.2)) (by fun_prop)⟩
  let G : C(I × I, unitaryGroup n ℂ) :=
    ⟨fun p ↦ imageUnitaryFrame (g p) (δ p.2),
      continuous_imageUnitaryFrame.comp (f := fun p : I × I ↦ (g p, δ p.2)) (by fun_prop)⟩
  let F₀ : Path (F (0, 0)) (F (0, 1)) := ⟨⟨fun t ↦ F (0, t), by fun_prop⟩, rfl, rfl⟩
  let F₁ : Path (F (1, 0)) (F (1, 1)) := ⟨⟨fun t ↦ F (1, t), by fun_prop⟩, rfl, rfl⟩
  let G₀ : Path (G (0, 0)) (G (0, 1)) := ⟨⟨fun t ↦ G (0, t), by fun_prop⟩, rfl, rfl⟩
  let G₁ : Path (G (1, 0)) (G (1, 1)) := ⟨⟨fun t ↦ G (1, t), by fun_prop⟩, rfl, rfl⟩
  have hg₀ (t : I) : g (0, t) = 1 := by simp [g, c]
  have hg₁ (t : I) : g (1, t) = Ψ t := by simp [g, c]
  have hk (x : I) (s : I) : finrank ℝ ((F (s, x) : Matrix n n ℂ).realImage ⊓
      (G (s, x) : Matrix n n ℂ).realImage : Submodule ℝ (EuclideanSpace ℂ n)) =
      finrank ℝ ((γ x : Matrix n n ℂ).realImage ⊓ (δ x : Matrix n n ℂ).realImage :
        Submodule ℝ (EuclideanSpace ℂ n)) :=
    finrank_realImage_imageUnitaryFrame_inf _ _ _
  calc pairMaslovIndex γ' δ' = pairMaslovIndex F₁ G₁ :=
        pairMaslovIndex_eq_of_souriau_eq
          (fun t ↦ souriau_eq_of_realImage_eq (by
            simp [F₁, F, hg₁, realImage_imageUnitaryFrame, hγ]))
          (fun t ↦ souriau_eq_of_realImage_eq (by
            simp [G₁, G, hg₁, realImage_imageUnitaryFrame, hδ]))
    _ = pairMaslovIndex F₀ G₀ :=
        (pairMaslovIndex_eq_of_homotopy_of_finrank_eq F₀ F₁ G₀ G₁ F G (fun _ ↦ rfl)
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (hk 0) (hk 1)).symm
    _ = pairMaslovIndex γ δ :=
        pairMaslovIndex_eq_of_souriau_eq (fun t ↦ by simp [F₀, F, hg₀])
          (fun t ↦ by simp [G₀, G, hg₀])

/-- **Symplectic naturality of the pair index.** Moving both paths of Lagrangians by the same path
`Ψ` of symplectic matrices, through the unitary frames
`TauCeti.GLSymplectic.imageUnitaryFrame`, does not change the pair index. -/
@[simp]
theorem pairMaslovIndex_imageUnitaryFrame {A B : GLSymplectic n ℝ} (Ψ : Path A B)
    {U V U' V' : unitaryGroup n ℂ} (γ : Path U V) (δ : Path U' V') :
    pairMaslovIndex ((Ψ.prod γ).map continuous_imageUnitaryFrame)
        ((Ψ.prod δ).map continuous_imageUnitaryFrame) =
      pairMaslovIndex γ δ :=
  pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin Ψ γ δ _ _
    (fun _ ↦ realImage_imageUnitaryFrame _ _) (fun _ ↦ realImage_imageUnitaryFrame _ _)

end Matrix.UnitaryGroup
