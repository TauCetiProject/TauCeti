/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom

/-!
# Nonunital homomorphisms

`NonUnitalRingHom.toIntNonUnitalAlgHom` regards a homomorphism of nonunital,
nonassociative rings as a homomorphism of nonunital `ℤ`-algebras, using their canonical
integer scalar actions.

The linear map underlying an identity or composite nonunital algebra homomorphism is exposed by
`NonUnitalAlgHom.toLinearMap_id` and `NonUnitalAlgHom.toLinearMap_comp`.
-/

public section

namespace NonUnitalRingHom

variable {R A : Type*} [NonUnitalNonAssocRing R] [NonUnitalNonAssocRing A]

/-- Reinterpret a nonunital ring homomorphism as a nonunital `ℤ`-algebra homomorphism. -/
def toIntNonUnitalAlgHom (f : R →ₙ+* A) : R →ₙₐ[ℤ] A :=
  { f with map_smul' := fun z x ↦ f.map_zsmul z x }

@[simp]
theorem toIntNonUnitalAlgHom_apply (f : R →ₙ+* A) (x : R) :
    f.toIntNonUnitalAlgHom x = f x := by
  rfl

end NonUnitalRingHom

namespace NonUnitalAlgHom

variable {R A B C : Type*} [CommSemiring R]
  [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]
  [NonUnitalNonAssocSemiring B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B]
  [NonUnitalNonAssocSemiring C] [Module R C] [IsScalarTower R C C]
  [SMulCommClass R C C]

/-- The linear map underlying the identity nonunital algebra homomorphism is the identity. -/
@[simp]
theorem toLinearMap_id : (NonUnitalAlgHom.id R A).toLinearMap = LinearMap.id :=
  LinearMap.ext fun _ ↦ (rfl)

/-- The linear map underlying a composite of nonunital algebra homomorphisms is the composite of
their underlying linear maps. -/
@[simp]
theorem toLinearMap_comp (g : B →ₙₐ[R] C) (f : A →ₙₐ[R] B) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap :=
  LinearMap.ext fun _ ↦ (rfl)

end NonUnitalAlgHom
