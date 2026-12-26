/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Regular.SMul
import TauCeti.Algebra.Ring.Hom

/-!
# Nonunital homomorphisms

`NonUnitalRingHom.toIntNonUnitalAlgHom` regards a homomorphism of nonunital,
nonassociative rings as a homomorphism of nonunital `ℤ`-algebras, using their canonical
integer scalar actions.

The linear map underlying an identity or composite nonunital algebra homomorphism is exposed by
`NonUnitalAlgHom.toLinearMap_id` and `NonUnitalAlgHom.toLinearMap_comp`.

When multiplication in both `A` and `B` is commutative, `LinearMap.toNonUnitalAlgHomOfMapMulSelf`
bundles a square-preserving linear map from `A` to `B` as a nonunital algebra homomorphism.
It uses `AddHomClass.map_mul_of_map_mul_self`, which requires cancellative addition and
injective doubling in `B`. Using `NonUnitalAlgHom.inverse`, bijectivity is equivalent to having
a two-sided inverse in the same category of maps.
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
  [NonUnitalNonAssocSemiring A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Module R B]
  [NonUnitalNonAssocSemiring C] [Module R C]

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

section Squares

variable {R A B : Type*} [Semiring R]
  [NonUnitalNonAssocCommSemiring A] [Module R A]
  [NonUnitalNonAssocCommSemiring B] [IsLeftCancelAdd B] [Module R B]

/-- Bundle a square-preserving linear map as a nonunital algebra homomorphism when multiplication
in both `A` and `B` is commutative, addition in `B` cancels and doubling in `B` is injective. -/
def LinearMap.toNonUnitalAlgHomOfMapMulSelf (f : A →ₗ[R] B)
    (h₂ : IsSMulRegular B (2 : ℕ)) (hsq : ∀ x, f (x * x) = f x * f x) : A →ₙₐ[R] B where
  __ := f.toDistribMulActionHom
  map_mul' := AddHomClass.map_mul_of_map_mul_self f h₂ hsq

@[simp]
theorem LinearMap.toNonUnitalAlgHomOfMapMulSelf_apply (f : A →ₗ[R] B)
    (h₂ : IsSMulRegular B (2 : ℕ)) (hsq : ∀ x, f (x * x) = f x * f x) (x : A) :
    f.toNonUnitalAlgHomOfMapMulSelf h₂ hsq x = f x := (rfl)

/-- Bundling a square-preserving linear map preserves its underlying linear map. -/
@[simp]
theorem LinearMap.toLinearMap_toNonUnitalAlgHomOfMapMulSelf (f : A →ₗ[R] B)
    (h₂ : IsSMulRegular B (2 : ℕ)) (hsq : ∀ x, f (x * x) = f x * f x) :
    (f.toNonUnitalAlgHomOfMapMulSelf h₂ hsq).toLinearMap = f :=
  LinearMap.ext fun _ ↦ (rfl)

end Squares

/-- A nonunital algebra homomorphism is bijective exactly when it has a two-sided
inverse which is itself a nonunital algebra homomorphism. -/
theorem NonUnitalAlgHom.bijective_iff_has_inverse {R A B : Type*} [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [DistribMulAction R B] (f : A →ₙₐ[R] B) :
    Function.Bijective f ↔ ∃ g : B →ₙₐ[R] A,
      g.comp f = NonUnitalAlgHom.id R A ∧ f.comp g = NonUnitalAlgHom.id R B := by
  rw [Function.bijective_iff_has_inverse]
  constructor
  · rintro ⟨g, hl, hr⟩
    refine ⟨f.inverse g hl hr, ?_, ?_⟩
    · ext x
      simpa only [comp_apply, coe_inverse, coe_id, id_eq] using hl x
    · ext y
      simpa only [comp_apply, coe_inverse, coe_id, id_eq] using hr y
  · rintro ⟨g, hl, hr⟩
    exact ⟨g, fun x ↦ by simpa using DFunLike.congr_fun hl x,
      fun y ↦ by simpa using DFunLike.congr_fun hr y⟩

-- The first summand has its own identity (1, 0).
example : NonUnitalAlgHom.inl ℕ ℕ ℕ 1 ≠ 1 := by
  simp [NonUnitalAlgHom.inl_apply]
