/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import TauCeti.Algebra.Algebra.Epi

/-!
# Monomorphisms of affine schemes

A monomorphism of affine schemes corresponds to an epimorphism of commutative rings.
Consequently two algebra maps from the target ring of that epimorphism to an algebra are equal as
soon as their composites with it agree, even across universes.

The monomorphism criterion and the proof that the coordinate map is an epimorphism were first
written by the Tau Ceti contributors for affine open immersions, in
`TauCeti.AlgebraicGeometry.AffineScheme.OpenImmersion`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

/-- The morphism of affine schemes defined by a homomorphism `f` of commutative rings is a
monomorphism of schemes exactly when `f` is an epimorphism of commutative rings. -/
theorem AlgebraicGeometry.mono_SpecMap_iff_epi {R S : CommRingCat.{u}} (f : R ⟶ S) :
    Mono (Spec.map f) ↔ Epi f := by
  rw [← op_mono_iff, ← Scheme.Spec.mono_map_iff_mono, Scheme.Spec_map, Quiver.Hom.unop_op]

/-- The coordinate map of a monomorphism of affine schemes is an epimorphism. -/
theorem RingHom.isEpi_of_mono_specMap {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    [Mono (Spec.map (CommRingCat.ofHom φ))] :
    letI := φ.toAlgebra
    Algebra.IsEpi R S :=
  letI := φ.toAlgebra
  -- The structure map of this algebra is `φ`.
  CommRingCat.epi_iff_epi.mp ((mono_SpecMap_iff_epi (CommRingCat.ofHom φ)).mp inferInstance)

/-- If `Spec C → Spec H` is a monomorphism, an algebra map from `H` to an algebra `A` factors
through `C` in at most one way. The algebra `A` can be noncommutative and may lie in a different
universe. For commutative semirings `H` and `C` see `AlgHom.comp_left_injective_of_isEpi`. -/
theorem AlgHom.comp_left_injective_of_mono_specMap {R : Type*} {H C : Type u} [CommSemiring R]
    [CommRing H] [CommRing C] [Algebra R H] [Algebra R C] (φ : H →ₐ[R] C)
    [Mono (Spec.map (CommRingCat.ofHom φ.toRingHom))]
    (A : Type*) [Semiring A] [Algebra R A] :
    Function.Injective fun c : C →ₐ[R] A ↦ c.comp φ :=
  φ.comp_left_injective_of_isEpi φ.toRingHom.isEpi_of_mono_specMap A
