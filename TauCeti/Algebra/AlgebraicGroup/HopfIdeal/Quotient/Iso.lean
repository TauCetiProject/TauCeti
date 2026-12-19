/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic

/-!
# Quotient morphisms followed by an isomorphism

A Hopf-ideal quotient `H ⧸ I` is often known only up to an isomorphism `e : H ⧸ I ≅ X`, for
example with the coordinate ring of a split torus. The composite `H ⟶ H ⧸ I ≅ X` is then a
surjective morphism of commutative Hopf algebras whose Hopf-ideal kernel is `I`: contravariantly,
the closed immersion of `Spec X` with image the closed subgroup cut out by `I`.

## Main declarations

* `CommHopfAlgCat.mkQuotient_comp_hom_surjective`: the composite is surjective.
* `CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom`: its Hopf-ideal kernel is `I`.
-/

public section

open CategoryTheory TauCeti

universe u v

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H X : CommHopfAlgCat.{v} R} {I : HopfIdeal R H}

/-- The quotient morphism by `I` followed by an isomorphism out of the quotient is surjective. -/
theorem mkQuotient_comp_hom_surjective (e : quotient H I ≅ X) :
    Function.Surjective (mkQuotient H I ≫ e.hom).hom := by
  rw [hom_comp, BialgHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso e.hom).2.comp (mkQuotient_surjective H I)

/-- The quotient morphism by `I` followed by an isomorphism out of the quotient has Hopf-ideal
kernel `I`. -/
theorem kerOfSurjective_mkQuotient_comp_hom (e : quotient H I ≅ X) :
    HopfIdeal.kerOfSurjective (mkQuotient H I ≫ e.hom).hom (mkQuotient_comp_hom_surjective e) =
      I := by
  ext x
  rw [HopfIdeal.mem_kerOfSurjective, ← mkQuotient_eq_zero_iff, hom_comp, BialgHom.comp_apply]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso e.hom).1

end CommHopfAlgCat
