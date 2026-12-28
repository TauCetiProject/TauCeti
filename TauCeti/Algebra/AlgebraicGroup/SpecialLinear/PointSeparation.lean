/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# Points of `SLₙ` separate its coordinate functions

Over an infinite field `K`, an element of the coordinate Hopf algebra `O(SLₙ)` vanishing at every
point of `SLₙ(K)` is zero. This is
the Zariski density of `SLₙ(K)` in `SLₙ`. It follows from the density of `GLₙ(K)` in `GLₙ`
(`TauCeti.GeneralLinear.eq_of_forall_generalLinearToPoint_apply_eq`) through the retraction
`g ↦ g diag(det g⁻¹, 1, …, 1)` of `GLₙ` onto `SLₙ`, whose comorphism is a section of the
restriction `O(GLₙ) → O(SLₙ)`.

## Main results

* `TauCeti.SpecialLinear.eq_zero_of_forall_point_apply_eq_zero`: points of `SLₙ(K)` separate the
  elements of `O(SLₙ)`.
## References

* Adapted from B. Braams, `lean-POLY`, file `POLY/Invariants/FormInvariantsFG.lean`
  (<https://github.com/bjbraams/lean-POLY>).
-/

public section

open WithConv

namespace TauCeti

namespace SpecialLinear

section CommRing

variable (K : Type*) [CommRing K] (n : ℕ)

local notation "OGL" => GeneralLinear.coordinateHopfAlgebra K n
local notation "OSL" => coordinateHopfAlgebra K n

/-- The determinant-one matrix over `O(GLₙ)` obtained from the generic matrix by dividing the
first column by the determinant. -/
private noncomputable def retractionMatrix : Matrix.SpecialLinearGroup (Fin n) OGL :=
  let g := Matrix.GeneralLinearGroup.mk'' (GeneralLinear.genericMatrix K n)
    (GeneralLinear.isUnit_det_genericMatrix K n)
  ⟨(detOneRescale g).val, by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_detOneRescale, Units.val_one]⟩

/-- The retraction `O(SLₙ) → O(GLₙ)` of the closed embedding `SLₙ ⊆ GLₙ`, the comorphism of
`g ↦ g diag(det g⁻¹, 1, …, 1)`. -/
private noncomputable def retraction : OSL →ₐ[K] OGL :=
  ((pointsMulEquiv (A := OGL) K n).symm (retractionMatrix K n)).ofConv

/-- As an invertible matrix, the determinant-one point `retractionMatrix` is the rescaling
`detOneRescale` of the generic invertible matrix (both have the same underlying matrix). -/
private theorem toGL_retractionMatrix :
    Matrix.SpecialLinearGroup.toGL (retractionMatrix K n) =
      detOneRescale (Matrix.GeneralLinearGroup.mk'' (GeneralLinear.genericMatrix K n)
        (GeneralLinear.isUnit_det_genericMatrix K n)) :=
  Units.ext (rfl)

/-- The generic invertible matrix, with entries mapped to `O(SLₙ)`, is the generic matrix of
`O(SLₙ)`. -/
private theorem coe_map_mk''_genericMatrix :
    (Matrix.GeneralLinearGroup.map ((coordinateMap K n).hom : OGL →ₐ[K] OSL).toRingHom
        (Matrix.GeneralLinearGroup.mk'' (GeneralLinear.genericMatrix K n)
          (GeneralLinear.isUnit_det_genericMatrix K n)) : Matrix (Fin n) (Fin n) OSL) =
      (GeneralLinear.genericMatrix K n).map (coordinateMap K n).hom := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.val_mk'', Matrix.map_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, BialgHom.coe_toAlgHom]

/-- The retraction is a section of the restriction `O(GLₙ) → O(SLₙ)`. -/
private theorem coordinateMap_comp_retraction :
    ((coordinateMap K n).hom : OGL →ₐ[K] OSL).comp (retraction K n) = AlgHom.id K OSL := by
  let f : OGL →ₐ[K] OSL := (coordinateMap K n).hom
  let g := Matrix.GeneralLinearGroup.mk'' (GeneralLinear.genericMatrix K n)
    (GeneralLinear.isUnit_det_genericMatrix K n)
  have hdet : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f.toRingHom g) = 1 :=
    Units.ext <| by
      rw [Matrix.GeneralLinearGroup.val_det_apply, coe_map_mk''_genericMatrix, Units.val_one,
        det_map_genericMatrix_coordinateMap]
  apply toConv_injective
  apply (pointsMulEquiv (A := OSL) K n).injective
  have h : toConv (f.comp (retraction K n)) = AlgHom.mapValue f
      ((pointsMulEquiv (A := OGL) K n).symm (retractionMatrix K n)) := by
    rw [AlgHom.mapValue_apply, retraction]
  rw [h, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [Matrix.SpecialLinearGroup.toGL_map, toGL_retractionMatrix, map_detOneRescale,
    detOneRescale_of_det_eq_one hdet]
  ext i j
  rw [coe_map_mk''_genericMatrix, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    coe_pointsMulEquiv_apply, ofConv_toConv, AlgHom.id_apply]

end CommRing

variable (K : Type*) [Field K] (n : ℕ)

local notation "OGL" => GeneralLinear.coordinateHopfAlgebra K n
local notation "OSL" => coordinateHopfAlgebra K n

/-- **Points of `SLₙ(K)` separate the functions on `SLₙ`** over an infinite field: an element of
`O(SLₙ)` vanishing at every point of `SLₙ(K)` is zero. -/
theorem eq_zero_of_forall_point_apply_eq_zero [Infinite K] {x : OSL}
    (h : ∀ g : WithConv (OSL →ₐ[K] K), g.ofConv x = 0) : x = 0 := by
  have hρ : retraction K n x = 0 :=
    GeneralLinear.eq_of_forall_generalLinearToPoint_apply_eq fun g ↦ by
      rw [map_zero]
      exact h (toConv ((GeneralLinear.generalLinearToPoint n g).ofConv.comp (retraction K n)))
  have h' := congrArg (((coordinateMap K n).hom : OGL →ₐ[K] OSL)) hρ
  rwa [map_zero, ← AlgHom.comp_apply, coordinateMap_comp_retraction, AlgHom.id_apply] at h'

end SpecialLinear

end TauCeti
