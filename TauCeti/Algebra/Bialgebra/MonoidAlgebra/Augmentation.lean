/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The monoid-algebra counit is the coefficient sum

This identifies the bialgebra counit with the augmentation used in the ideal-theoretic
exactness of monoid algebras, and the bialgebra map induced by a monoid homomorphism with the
ring map `MonoidAlgebra.mapDomainRingHom` appearing there. In particular, a surjective monoid
homomorphism induces a surjective bialgebra map of monoid algebras. For a group algebra, the
Hopf-algebra identity `counit ∘ antipode = counit` says that the antipode preserves the
augmentation (`MonoidAlgebra.augmentation_antipode`).
-/

public section

namespace TauCeti.MonoidAlgebra

/-- The counit of a monoid algebra over its coefficient semiring is its coefficient-sum
augmentation. -/
@[simp]
theorem counitAlgHom_toRingHom (R M : Type*) [CommSemiring R] [Monoid M] :
    (Bialgebra.counitAlgHom R (MonoidAlgebra R M) : MonoidAlgebra R M →+* R) =
      MonoidAlgebra.augmentation R M := by
  apply MonoidAlgebra.ringHom_ext <;> intro <;> simp

/-- The bialgebra map of monoid algebras induced by a monoid homomorphism is, as a ring
homomorphism, `MonoidAlgebra.mapDomainRingHom`. -/
@[simp]
theorem mapDomainBialgHom_toRingHom (R : Type*) {M N : Type*} [CommSemiring R] [Monoid M]
    [Monoid N] (f : M →* N) :
    ((MonoidAlgebra.mapDomainBialgHom R f : MonoidAlgebra R M →ₐ[R] MonoidAlgebra R N) :
        MonoidAlgebra R M →+* MonoidAlgebra R N) =
      MonoidAlgebra.mapDomainRingHom R f :=
  rfl

/-- A surjective monoid homomorphism induces a surjective bialgebra map of monoid algebras. -/
theorem mapDomainBialgHom_surjective_of_surjective (R : Type*) {M N : Type*} [CommSemiring R]
    [Monoid M] [Monoid N] {f : M →* N} (hf : Function.Surjective f) :
    Function.Surjective (MonoidAlgebra.mapDomainBialgHom R f) := by
  rw [← BialgHom.coe_toAlgHom, ← RingHom.coe_coe, mapDomainBialgHom_toRingHom]
  exact fun y ↦ (MonoidAlgebra.mapDomain_surjective hf y).imp fun x hx ↦
    (MonoidAlgebra.mapDomainRingHom_apply R f x).trans hx

end TauCeti.MonoidAlgebra

namespace MonoidAlgebra

/-- The antipode of a group algebra preserves the augmentation: it only inverts the group
elements, leaving the coefficients unchanged. This is `HopfAlgebra.counit_antipode` read through
`TauCeti.MonoidAlgebra.counitAlgHom_toRingHom`. -/
@[simp]
theorem augmentation_antipode {R G : Type*} [CommSemiring R] [Group G] (x : MonoidAlgebra R G) :
    augmentation R G (HopfAlgebra.antipode R x) = augmentation R G x := by
  rw [← TauCeti.MonoidAlgebra.counitAlgHom_toRingHom]
  exact HopfAlgebra.counit_antipode x

end MonoidAlgebra
