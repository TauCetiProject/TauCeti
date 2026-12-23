/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection

/-!
# Reflections as points of the orthogonal group scheme

Let `q` be a quadratic form on `Rⁿ` and `A` an `R`-algebra. A vector `v` of `Aⁿ` for which `q_A(v)`
is a unit has a reflection `y ↦ y - (b_q(v, y) / q(v)) v`, an orthogonal automorphism of `q_A`
(`TauCeti.QuadraticMap.reflectionOrthogonal`), hence a point of `O(q)` with values in `A`
(`TauCeti.QuadraticOrthogonal.pointsMulEquivOrthogonalGroup`). This file proves that the point is
natural in `A`. Nothing is assumed of `2`.

## Main results

* `TauCeti.QuadraticOrthogonal.mapValue_pointsMulEquivOrthogonalGroup_symm_reflectionOrthogonal`:
  along `A → B`, the point given by the reflection in `v` maps to the point given by the reflection
  in the image of `v`.
-/

public section

open Matrix
open QuadraticForm (baseChangeForm)
open TauCeti.QuadraticMap (reflection reflection_apply reflectionOrthogonal
  coe_reflectionOrthogonal)

namespace TauCeti.QuadraticOrthogonal

universe u w

variable {R : Type u} [CommRing R] {n : ℕ} {q : QuadraticForm R (Fin n → R)}
  {A : Type w} [CommRing A] [Algebra R A]

/-- **Reflections commute with extension of the value algebra**: along `A → B`, the point of `O(q)`
given by the reflection in a vector `v` over `A` maps to the point given by the reflection in the
image of `v` over `B`. -/
theorem mapValue_pointsMulEquivOrthogonalGroup_symm_reflectionOrthogonal {B : Type*}
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] (v : Fin n → A)
    [Invertible (baseChangeForm q A v)] [Invertible (baseChangeForm q B (algebraMap A B ∘ v))] :
    AlgHom.mapValue (H := coordinateHopfAlgebra R n q) (IsScalarTower.toAlgHom R A B)
        ((pointsMulEquivOrthogonalGroup R n q A).symm
          (reflectionOrthogonal (baseChangeForm q A) v)) =
      (pointsMulEquivOrthogonalGroup R n q B).symm
        (reflectionOrthogonal (baseChangeForm q B) (algebraMap A B ∘ v)) := by
  set p := (pointsMulEquivOrthogonalGroup R n q A).symm
    (reflectionOrthogonal (baseChangeForm q A) v)
  have hq (x : Fin n → A) : baseChangeForm q B (algebraMap A B ∘ x) =
      algebraMap A B (baseChangeForm q A x) :=
    _root_.QuadraticForm.baseChangeForm_algHom_comp q (IsScalarTower.toAlgHom R A B) x
  have hpolar (x : Fin n → A) :
      QuadraticMap.polar (baseChangeForm q B) (algebraMap A B ∘ v) (algebraMap A B ∘ x) =
        algebraMap A B (QuadraticMap.polar (baseChangeForm q A) v x) :=
    _root_.QuadraticForm.polar_baseChangeForm_algHom_comp q (IsScalarTower.toAlgHom R A B) v x
  have hinv : ⅟(baseChangeForm q B (algebraMap A B ∘ v)) =
      algebraMap A B (⅟(baseChangeForm q A v)) := by
    refine invOf_eq_right_inv ?_
    rw [hq, ← map_mul, mul_invOf_self, map_one]
  rw [MulEquiv.eq_symm_apply]
  refine Subtype.ext (LinearEquiv.toLinearMap_injective ((Pi.basisFun B _).ext fun i ↦ ?_))
  have hi : (Pi.single i 1 : Fin n → B) = algebraMap A B ∘ Pi.single i 1 := by
    ext j
    simp [Pi.single_apply, apply_ite (algebraMap A B)]
  rw [Pi.basisFun_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    pointsMulEquivOrthogonalGroup_apply, coe_pointsMulEquiv_mapValue, coe_reflectionOrthogonal, hi,
    reflection_apply, hpolar, hinv, ← map_mul]
  have hp : ((pointsMulEquiv R n q A p : GL (Fin n) A) :
      Matrix (Fin n) (Fin n) A) *ᵥ Pi.single i 1 =
        reflection (baseChangeForm q A) v (Pi.single i 1) := by
    rw [← pointsMulEquivOrthogonalGroup_apply, MulEquiv.apply_symm_apply, coe_reflectionOrthogonal]
  funext j
  have h := congrArg (algebraMap A B) (congrFun hp j)
  rw [reflection_apply] at h
  refine (RingHom.map_mulVec (algebraMap A B) _ _ j).symm.trans (h.trans ?_)
  simp

end TauCeti.QuadraticOrthogonal
