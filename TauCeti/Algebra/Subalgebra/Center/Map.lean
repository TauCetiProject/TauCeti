/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The map on centres induced by a surjective algebra homomorphism

A surjective algebra homomorphism `f : A → B` carries the centre of `A` into the centre of `B`
(Mathlib's `Subalgebra.map_center_le_center`). This file bundles the restriction as an algebra
homomorphism of centres. Surjectivity is needed: the image of a central element commutes only with
the range of `f`. The map on centres need not be surjective.

## Main definitions

* `Subalgebra.centerMap f hf`: the algebra homomorphism `Z(A) → Z(B)` induced by a surjective
  algebra homomorphism `f : A →ₐ[R] B`.

## Main results

* `Subalgebra.centerMap_id`, `Subalgebra.centerMap_comp`: functoriality.
* `Subalgebra.centerMap_algEquiv`: for an isomorphism it is Mathlib's `Subalgebra.centerCongr`.
-/

public section

namespace Subalgebra

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C] [Algebra R A]
  [Algebra R B] [Algebra R C]

/-- The algebra homomorphism `Z(A) → Z(B)` of centres induced by a surjective algebra homomorphism
`f : A →ₐ[R] B`: the restriction of `f`. -/
def centerMap (f : A →ₐ[R] B) (hf : Function.Surjective f) : center R A →ₐ[R] center R B :=
  (f.comp (center R A).val).codRestrict (center R B) fun x ↦
    map_center_le_center hf ⟨x, x.property, rfl⟩

/-- `centerMap f hf x`, read in `B`, is `f x`. -/
@[simp]
theorem coe_centerMap (f : A →ₐ[R] B) (hf : Function.Surjective f) (x : center R A) :
    (centerMap f hf x : B) = f x := by
  simp [centerMap]

/-- The map on centres induced by the identity is the identity. -/
@[simp]
theorem centerMap_id (x : center R A) :
    centerMap (AlgHom.id R A) Function.surjective_id x = x :=
  Subtype.ext (coe_centerMap (AlgHom.id R A) _ x)

/-- The map on centres induced by a composite is the composite of the maps. -/
theorem centerMap_comp (g : B →ₐ[R] C) (hg : Function.Surjective g) (f : A →ₐ[R] B)
    (hf : Function.Surjective f) (x : center R A) :
    centerMap (g.comp f) (hg.comp hf) x = centerMap g hg (centerMap f hf x) :=
  Subtype.ext <| (coe_centerMap (g.comp f) _ x).trans (by simp)

/-- The map on centres induced by an isomorphism `e` is `Subalgebra.centerCongr e`. -/
theorem centerMap_algEquiv (e : A ≃ₐ[R] B) (he : Function.Surjective e.toAlgHom)
    (x : center R A) : centerMap e.toAlgHom he x = centerCongr e x :=
  Subtype.ext <| (coe_centerMap _ he x).trans (centerCongr_apply_coe e x).symm

end Subalgebra
