/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended.Localization
public import TauCeti.RingTheory.ReesAlgebra.Extended.Map
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Generic fibres of affine deformations

After inverting the deformation parameter, the extended Rees algebra becomes a Laurent
polynomial ring. Coefficient homomorphisms therefore induce maps of these generic fibres, and
the maps commute with the inclusions into the affine deformation spaces.

This adapts the generic-fibre comparison in
`GromovWitten/AlgebraicGeometry/Cones/DeformationSpecialization.lean` at commit
`f27f369076556f42df6f09bb02cdd802fc0bfa2f` (Apache-2.0). It advances
`SchemeAndStackFoundations/README.md`, §5.5.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped LaurentPolynomial

namespace Ideal.extendedReesAlgebra

universe u

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

/-- The map between the trivial Laurent families induced by a coefficient homomorphism. -/
noncomputable def genericFibreMap (f : R →+* S) :
    Spec (.of S[T;T⁻¹]) ⟶ Spec (.of R[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ f))

/-- The generic fibre of an affine deformation maps into its total space. -/
noncomputable def genericFibreι (I : Ideal R) :
    Spec (.of R[T;T⁻¹]) ⟶ Spec (.of I.extendedReesAlgebra) :=
  Spec.map (CommRingCat.ofHom I.extendedReesAlgebra.val.toRingHom)

/-- The generic fibre is the open subscheme where the deformation parameter is invertible. -/
theorem genericFibreι_isOpenImmersion (I : Ideal R) :
    IsOpenImmersion (genericFibreι I) := by
  unfold genericFibreι
  exact IsOpenImmersion.of_isLocalization (tInv I)

/-- The generic-fibre maps commute with the coefficient comparison of affine deformations. -/
theorem genericFibreMap_comp_genericFibreι (f : R →+* S) (h : I ≤ J.comap f) :
    genericFibreMap f ≫ genericFibreι I = genericFibreι J ≫
      Spec.map (CommRingCat.ofHom (map f h)) := by
  unfold genericFibreMap genericFibreι
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (RingHom.ext fun x ↦ (coe_map f h x).symm)

end Ideal.extendedReesAlgebra
