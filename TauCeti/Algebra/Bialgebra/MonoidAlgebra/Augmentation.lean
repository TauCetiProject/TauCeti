/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.ComapDomain
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The monoid-algebra counit is the coefficient sum

This identifies the bialgebra counit with the augmentation used in the ideal-theoretic
exactness of monoid algebras, and the bialgebra map induced by a monoid homomorphism with the
ring map `MonoidAlgebra.mapDomainRingHom` appearing there. In particular, a surjective monoid
homomorphism induces a surjective bialgebra map of monoid algebras. For an injective monoid
homomorphism, the restriction of coefficients is a linear left inverse of the bialgebra map.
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

/-- A monoid homomorphism that induces a surjective bialgebra map of monoid algebras is surjective.
This is the converse of `mapDomainBialgHom_surjective_of_surjective`. -/
theorem surjective_of_mapDomainBialgHom_surjective {R M N : Type*} [CommSemiring R] [Nontrivial R]
    [Monoid M] [Monoid N] {f : M →* N}
    (hf : Function.Surjective (MonoidAlgebra.mapDomainBialgHom R f)) : Function.Surjective f := by
  rw [← BialgHom.coe_toAlgHom, ← RingHom.coe_coe, mapDomainBialgHom_toRingHom] at hf
  intro x
  obtain ⟨p, hp⟩ := hf (MonoidAlgebra.single x 1)
  rw [MonoidAlgebra.mapDomainRingHom_apply] at hp
  exact (MonoidAlgebra.mem_range_mapDomain_iff (MonoidAlgebra.single x (1 : R))).1
    ⟨p, hp⟩ x (by simp)

/-- An injective monoid homomorphism induces an injective bialgebra map of monoid algebras. -/
theorem mapDomainBialgHom_injective_of_injective (R : Type*) {M N : Type*} [CommSemiring R]
    [Monoid M] [Monoid N] {f : M →* N} (hf : Function.Injective f) :
    Function.Injective (MonoidAlgebra.mapDomainBialgHom R f) := by
  rw [← BialgHom.coe_toAlgHom, ← RingHom.coe_coe, mapDomainBialgHom_toRingHom]
  intro x y h
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomainRingHom_apply] at h
  exact MonoidAlgebra.mapDomain_injective hf h

/-- For an injective monoid homomorphism `f`, the restriction of coefficients along `f` is a linear
left inverse of the bialgebra map induced by `f`. -/
theorem comapDomainLinearMap_comp_mapDomainBialgHom {R M N : Type*} [CommSemiring R] [Monoid M]
    [Monoid N] (f : M →* N) (hf : Function.Injective f) :
    MonoidAlgebra.comapDomainLinearMap f hf ∘ₗ
      (MonoidAlgebra.mapDomainBialgHom R f :
        MonoidAlgebra R M →ₐ[R] MonoidAlgebra R N).toLinearMap = .id := by
  refine LinearMap.ext fun x ↦ ?_
  have h : MonoidAlgebra.mapDomainBialgHom R f x = MonoidAlgebra.mapDomain f x :=
    MonoidAlgebra.ext <| by
      rw [MonoidAlgebra.coeff_mapDomainBialgHom_apply, MonoidAlgebra.coeff_mapDomain]
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom, h,
    MonoidAlgebra.comapDomainLinearMap_mapDomain, LinearMap.id_apply]

end TauCeti.MonoidAlgebra
