/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Points of `SLₙ` separate its coordinate functions

Over an infinite field `K`, an element of the coordinate Hopf algebra `O(SLₙ)` vanishing at every
point of `SLₙ(K)` is zero, and the same holds for `M ⊗ O(SLₙ)` with any vector space `M`. This is
the Zariski density of `SLₙ(K)` in `SLₙ`. It follows from the density of `GLₙ(K)` in `GLₙ`
(`TauCeti.GeneralLinear.eq_of_forall_generalLinearToPoint_apply_eq`) through the retraction
`g ↦ g diag(det g⁻¹, 1, …, 1)` of `GLₙ` onto `SLₙ`, whose comorphism is a section of the
restriction `O(GLₙ) → O(SLₙ)`.

## Main results

* `TauCeti.SpecialLinear.eq_zero_of_forall_point_apply_eq_zero`: points of `SLₙ(K)` separate the
  elements of `O(SLₙ)`.
* `TauCeti.SpecialLinear.tensor_eq_zero_of_forall_point_lTensor_eq_zero`: points of `SLₙ(K)`
  separate the elements of `M ⊗ O(SLₙ)`.
* `TauCeti.SpecialLinear.coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq`: a vector of
  an `O(SLₙ)`-comodule is invariant exactly when every point of `SLₙ(K)` fixes it.

## References

* Adapted from B. Braams, `lean-POLY`, file `POLY/Invariants/FormInvariantsFG.lean`
  (<https://github.com/bjbraams/lean-POLY>).
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

namespace SpecialLinear

variable (K : Type*) [Field K] (n : ℕ)

local notation "OGL" => GeneralLinear.coordinateHopfAlgebra K n
local notation "OSL" => coordinateHopfAlgebra K n

/-- The determinant-one matrix over `O(GLₙ)` obtained from the generic matrix by dividing the
first column by the determinant. -/
private noncomputable def retractionMatrix : Matrix.SpecialLinearGroup (Fin n) OGL :=
  ⟨GeneralLinear.genericMatrix K n * Matrix.diagonal fun i : Fin n ↦
    if (i : ℕ) = 0 then (↑(GeneralLinear.isUnit_det_genericMatrix K n).unit⁻¹ : OGL) else 1, by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    rcases n with _ | m
    · simp
    · rw [Fin.prod_univ_succ]
      simp⟩

/-- The entries of the retraction matrix. -/
private theorem coe_retractionMatrix : (retractionMatrix K n : Matrix (Fin n) (Fin n) OGL) =
    GeneralLinear.genericMatrix K n * Matrix.diagonal fun i : Fin n ↦
      if (i : ℕ) = 0 then (↑(GeneralLinear.isUnit_det_genericMatrix K n).unit⁻¹ : OGL) else 1 :=
  rfl

/-- The retraction `O(SLₙ) → O(GLₙ)` of the closed embedding `SLₙ ⊆ GLₙ`, the comorphism of
`g ↦ g diag(det g⁻¹, 1, …, 1)`. -/
private noncomputable def retraction : OSL →ₐ[K] OGL :=
  ((pointsMulEquiv (A := OGL) K n).symm (retractionMatrix K n)).ofConv

/-- The retraction is a section of the restriction `O(GLₙ) → O(SLₙ)`. -/
private theorem coordinateMap_comp_retraction :
    ((coordinateMap K n).hom : OGL →ₐ[K] OSL).comp (retraction K n) = AlgHom.id K OSL := by
  set f : OGL →ₐ[K] OSL := ↑(coordinateMap K n).hom
  have hdet : f (GeneralLinear.genericMatrix K n).det = 1 := by
    rw [AlgHom.map_det]
    exact det_map_genericMatrix_coordinateMap K n
  have hinv : f (↑(GeneralLinear.isUnit_det_genericMatrix K n).unit⁻¹ : OGL) = 1 := by
    have h1 := congrArg f ((GeneralLinear.isUnit_det_genericMatrix K n).unit.inv_mul)
    rwa [map_mul, IsUnit.unit_spec, hdet, mul_one, map_one] at h1
  apply toConv_injective
  apply (pointsMulEquiv (A := OSL) K n).injective
  have h : toConv (f.comp (retraction K n)) = AlgHom.mapValue f
      ((pointsMulEquiv (A := OGL) K n).symm (retractionMatrix K n)) := by
    rw [AlgHom.mapValue_apply, retraction]
  rw [h, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
  ext i j
  rw [coe_pointsMulEquiv_apply, ofConv_toConv, AlgHom.id_apply,
    Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, coe_retractionMatrix,
    Matrix.mul_diagonal, map_mul, Matrix.map_apply]
  -- In both cases the remaining goal is `f x = (coordinateMap K n).hom x`, where `f` is the
  -- coercion of `(coordinateMap K n).hom` introduced by `set` above.
  split_ifs
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hinv, mul_one]
    rfl
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one, mul_one]
    rfl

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

/-- **Points of `SLₙ(K)` separate `M ⊗ O(SLₙ)`** over an infinite field: a tensor that every
point of `SLₙ(K)`, applied to the right factor, sends to zero is zero. -/
theorem tensor_eq_zero_of_forall_point_lTensor_eq_zero [Infinite K] {M : Type*}
    [AddCommMonoid M] [Module K M] (T : M ⊗[K] OSL)
    (h : ∀ g : WithConv (OSL →ₐ[K] K), g.ofConv.toLinearMap.lTensor M T = 0) : T = 0 := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  rw [← (TensorProduct.comm K M OSL).map_eq_zero_iff]
  refine tensor_eq_zero_of_forall_rTensor_eq_zero
    (fun g : WithConv (OSL →ₐ[K] K) ↦ g.ofConv.toLinearMap)
    (fun x hx ↦ eq_zero_of_forall_point_apply_eq_zero K n hx) _ fun g ↦ ?_
  rw [LinearMap.rTensor_comm, h g, map_zero]

/-- **Invariants are detected by the points of `SLₙ(K)`** over an infinite field: a vector of a
comodule over `O(SLₙ)` is fixed by the coaction exactly when every point of `SLₙ(K)` fixes it. -/
theorem coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq [Infinite K] {M : Type*}
    [AddCommMonoid M] [Module K M] [Comodule K OSL M] (m : M) :
    Comodule.coact (R := K) (C := OSL) m = m ⊗ₜ[K] (1 : OSL) ↔
      ∀ g : WithConv (OSL →ₐ[K] K), Comodule.basePointsRepresentation M g m = m := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  refine ⟨fun hm g ↦ Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one m hm g,
    fun h ↦ ?_⟩
  rw [← sub_eq_zero]
  refine tensor_eq_zero_of_forall_point_lTensor_eq_zero K n _ fun g ↦ ?_
  rw [map_sub, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  apply (TensorProduct.comm K _ K).injective
  rw [map_sub, Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation, h g,
    TensorProduct.comm_tmul, sub_self, map_zero]

end SpecialLinear

end TauCeti
