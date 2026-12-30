/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.RingTheory.ReesAlgebra.Extended.Map
import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-!
# Affine maps of deformation spaces

The extended Rees algebra `R[It, t⁻¹]` presents the affine deformation to the normal cone.
A coefficient homomorphism that carries `I` into `J` therefore induces a scheme map in the
opposite direction. When the coefficient map is surjective and `J` is the image of `I`, this
scheme map is a closed immersion.

This adapts the affine quotient-deformation comparison by the GromovWitten contributors in
`GromovWitten/AlgebraicGeometry/Cones/DeformationSpecialization.lean` at commit
`f27f369076556f42df6f09bb02cdd802fc0bfa2f` (Apache-2.0).
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry (SpecMap_ofHom_comp)

namespace Ideal.extendedReesAlgebra

universe u

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

/-- The affine scheme map induced contravariantly by a coefficient homomorphism of extended
Rees algebras. -/
noncomputable def specMap (f : R →+* S) (h : I ≤ J.comap f) :
    Spec (.of J.extendedReesAlgebra) ⟶ Spec (.of I.extendedReesAlgebra) :=
  Spec.map (CommRingCat.ofHom (map f h))

/-- The affine comparison is induced by the extended Rees coefficient map. -/
theorem specMap_def (f : R →+* S) (h : I ≤ J.comap f) :
    specMap f h = Spec.map (CommRingCat.ofHom (map f h)) := (rfl)

/-- The map from an affine deformation space to the affine parameter line. -/
noncomputable def parameterMap (I : Ideal R) :
    Spec (.of I.extendedReesAlgebra) ⟶ Spec (.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (aevalTInv I))

/-- The parameter projection is induced by evaluation at the inverse Rees variable. -/
theorem parameterMap_def (I : Ideal R) :
    parameterMap I = Spec.map (CommRingCat.ofHom (aevalTInv I)) := (rfl)

/-- Coefficient comparison of extended Rees algebras is a map over the corresponding affine-line
map: both deformation parameters are the image of `X`. -/
@[reassoc (attr := simp)]
theorem specMap_comp_parameterMap (f : R →+* S) (h : I ≤ J.comap f) :
    specMap f h ≫ parameterMap I = parameterMap J ≫
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f)) := by
  rw [specMap_def, parameterMap_def, parameterMap_def]
  rw [SpecMap_ofHom_comp (map_aevalTInv f h), SpecMap_ofHom_comp rfl]
  rfl

/-- A surjective coefficient map whose target ideal is the image of the source ideal induces a
closed immersion of affine deformation spaces. -/
theorem isClosedImmersion_specMap (f : R →+* S) (h : I ≤ J.comap f)
    (hf : Function.Surjective f) (hJ : J ≤ I.map f) :
    IsClosedImmersion (specMap f h) := by
  rw [specMap_def]
  apply IsClosedImmersion.spec_of_surjective
  exact map_surjective f h hf hJ

end Ideal.extendedReesAlgebra
