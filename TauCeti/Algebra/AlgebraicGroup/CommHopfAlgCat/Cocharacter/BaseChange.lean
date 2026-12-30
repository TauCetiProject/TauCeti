/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange

/-!
# Scalar extension of cocharacters of affine groups

A cocharacter is given contravariantly by a morphism to the Laurent polynomial Hopf algebra.
Sending the cocharacter along a group homomorphism commutes with extension of scalars.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

/-- Extending a composite cocharacter gives the composite of the extended morphisms. -/
theorem ofHom_baseChangeCocharacter_comp {R : Type u} [CommRing R]
    (S : Type u) [CommRing S] [Algebra R S] {G H : CommHopfAlgCat.{u} R}
    (f : H ⟶ G) (μ : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)) :
    CommHopfAlgCat.ofHom ((f ≫ μ).hom.baseChangeCocharacter S) =
      baseChangeMap (K := S) f ≫ CommHopfAlgCat.ofHom (μ.hom.baseChangeCocharacter S) := by
  apply CommHopfAlgCat.hom_ext
  simp only [CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_comp,
    BialgHom.baseChangeCocharacter_comp]

end TauCeti.CommHopfAlgCat
