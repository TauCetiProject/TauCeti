/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.RingTheory.ReesAlgebra.Extended.Map

/-!
# Maps of affine special fibres of deformations

The special fibre of the affine deformation to the normal cone is the quotient of the extended
Rees algebra by its parameter `t⁻¹`. A coefficient homomorphism preserving the chosen ideals
therefore induces a map of special fibres. When the coefficient map is surjective and carries the
source ideal onto the target ideal, this map is a closed immersion.

This adapts the special-fibre quotient comparison in
`GromovWitten/AlgebraicGeometry/Cones/DeformationSpecialization.lean` at commit
`f27f369076556f42df6f09bb02cdd802fc0bfa2f` (Apache-2.0). It advances
`SchemeAndStackFoundations/README.md`, §5.5.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Ideal.extendedReesAlgebra

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

/-- The coordinate ring of the special fibre of the affine deformation for `I`. -/
abbrev specialFibreRing {R : Type u} [CommRing R] (I : Ideal R) :=
  I.extendedReesAlgebra ⧸ Ideal.span {tInv I}

/-- A coefficient map preserving the ideals induces a map on their deformation special fibres. -/
noncomputable def specialFibreMap (f : R →+* S) (h : I ≤ J.comap f) :
    specialFibreRing (R := R) I →+* specialFibreRing (R := S) J :=
  Ideal.quotientMap (Ideal.span {tInv J}) (map f h) (by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    change map f h (tInv I) ∈ Ideal.span {tInv J}
    rw [map_tInv]
    exact Ideal.mem_span_singleton_self _)

@[simp]
theorem specialFibreMap_mk (f : R →+* S) (h : I ≤ J.comap f)
    (x : I.extendedReesAlgebra) :
    specialFibreMap f h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (map f h x) :=
  Ideal.quotientMap_mk

/-- If the coefficient map is surjective and the target ideal is its image of `I`, then the
induced map of special-fibre coordinate rings is surjective. -/
theorem specialFibreMap_surjective (f : R →+* S) (h : I ≤ J.comap f)
    (hf : Function.Surjective f) (hJ : J ≤ I.map f) :
    Function.Surjective (specialFibreMap f h) := by
  apply Ideal.quotientMap_surjective
  exact map_surjective f h hf hJ

/-- The scheme map between affine special fibres induced by a coefficient map. -/
noncomputable def specialFibreSpecMap (f : R →+* S) (h : I ≤ J.comap f) :
    Spec (.of (specialFibreRing (R := S) J)) ⟶
      Spec (.of (specialFibreRing (R := R) I)) :=
  Spec.map (CommRingCat.ofHom (specialFibreMap f h))

/-- A surjective coefficient map whose target ideal is the image of the source ideal induces a
closed immersion on the affine special fibres. -/
theorem specialFibreSpecMap_isClosedImmersion (f : R →+* S) (h : I ≤ J.comap f)
    (hf : Function.Surjective f) (hJ : J ≤ I.map f) :
    IsClosedImmersion (specialFibreSpecMap f h) := by
  apply IsClosedImmersion.spec_of_surjective
  exact specialFibreMap_surjective f h hf hJ

end Ideal.extendedReesAlgebra
