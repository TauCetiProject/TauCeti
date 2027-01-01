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
  along a morphism `A → B` of `R`-algebras, the point given by the reflection in `v` maps to the
  point given by the reflection in the image of `v`.
-/

public section

open QuadraticForm (baseChangeForm)
open TauCeti.QuadraticMap (reflection reflection_apply reflectionOrthogonal
  coe_reflectionOrthogonal)

namespace TauCeti.QuadraticOrthogonal

universe u w

variable {R : Type u} [CommRing R] {n : ℕ} {q : QuadraticForm R (Fin n → R)}
  {A : Type w} [CommRing A] [Algebra R A]

/-- **Reflections are natural in the value algebra**: along a morphism `φ : A → B` of
`R`-algebras, the point of `O(q)` given by the reflection in a vector `v` over `A` maps to the point
given by the reflection in the image of `v` over `B`. -/
theorem mapValue_pointsMulEquivOrthogonalGroup_symm_reflectionOrthogonal {B : Type*}
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (v : Fin n → A)
    [Invertible (baseChangeForm q A v)] [Invertible (baseChangeForm q B (φ ∘ v))] :
    AlgHom.mapValue (H := coordinateHopfAlgebra R n q) φ
        ((pointsMulEquivOrthogonalGroup R n q A).symm
          (reflectionOrthogonal (baseChangeForm q A) v)) =
      (pointsMulEquivOrthogonalGroup R n q B).symm
        (reflectionOrthogonal (baseChangeForm q B) (φ ∘ v)) := by
  have hinv : ⅟(baseChangeForm q B (φ ∘ v)) = φ (⅟(baseChangeForm q A v)) := by
    refine invOf_eq_right_inv ?_
    rw [_root_.QuadraticForm.baseChangeForm_algHom_comp, ← map_mul, mul_invOf_self, map_one]
  refine points_ext_of_algHom φ fun x ↦ ?_
  rw [pointsMulEquivOrthogonalGroup_mapValue_apply, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, coe_reflectionOrthogonal, coe_reflectionOrthogonal,
    reflection_apply, reflection_apply, _root_.QuadraticForm.polar_baseChangeForm_algHom_comp,
    hinv, ← map_mul]
  ext j
  simp

end TauCeti.QuadraticOrthogonal
