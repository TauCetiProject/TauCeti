/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Correspondence
public import TauCeti.Order.GaloisConnection.Image

/-!
# The order in the Auslander–Reiten correspondence

Order tilting classes by inclusion of their positive right Ext perpendiculars.
Taking the left perpendicular reverses inclusion and identifies these classes with
the bounded contravariantly finite resolving subcategories. The inverse takes the
right perpendicular. For cotilting, interchange left and right throughout.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Theorem 5.5.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty TauCeti OrderDual

universe u v

attribute [local instance] hasExt_of_enoughProjectives

variable {A : Type u} [Ring A]

section Tilting

variable (R : Type v) [CommRing R] [IsArtinianRing R] [Algebra R A] [Module.Finite R A]

/-- The order anti-isomorphism from right perpendiculars of bounded tilting modules
to contravariantly finite resolving subcategories of the same bound. -/
noncomputable def tiltingOrderIso (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    (positiveExtRightOrthogonal.{u} ''
      {Q : ObjectProperty (FGModuleCat.{u} A) | ∃ T : FGModuleCat.{u} A,
        T.IsClassicalTilting ∧ HasProjectiveDimensionLE T n ∧ Q = additiveClosure T})ᵒᵈ ≃o
    {P : ObjectProperty (FGModuleCat.{u} A) // P.IsARResolving ∧
      P.IsContravariantlyFinite ∧ ∀ X, P X → HasProjectiveDimensionLE X n} := by
  have := IsArtinianRing.of_finite R A
  exact GaloisConnection.orderIsoDualImage
    (g := positiveExtLeftOrthogonal.{u})
    gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal
    (bijOn_positiveExtLeftOrthogonal_positiveExtRightOrthogonal_additiveClosure_tilting
      (A := A) R n).image_eq

@[simp]
theorem tiltingOrderIso_apply (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    ∀ X : (positiveExtRightOrthogonal.{u} ''
        {Q : ObjectProperty (FGModuleCat.{u} A) | ∃ T : FGModuleCat.{u} A,
          T.IsClassicalTilting ∧ HasProjectiveDimensionLE T n ∧ Q = additiveClosure T})ᵒᵈ,
      (tiltingOrderIso (A := A) R n X).val = (ofDual X).val.positiveExtLeftOrthogonal.{u} := by
  have := IsArtinianRing.of_finite R A
  intro X
  exact GaloisConnection.orderIsoDualImage_apply _ _ X

@[simp]
theorem tiltingOrderIso_symm_apply (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    ∀ P : {P : ObjectProperty (FGModuleCat.{u} A) // P.IsARResolving ∧
        P.IsContravariantlyFinite ∧ ∀ X, P X → HasProjectiveDimensionLE X n},
      (ofDual ((tiltingOrderIso (A := A) R n).symm P)).val =
        P.val.positiveExtRightOrthogonal.{u} := by
  have := IsArtinianRing.of_finite R A
  intro P
  apply GaloisConnection.orderIsoDualImage_symm_apply

end Tilting

section Cotilting

variable {R : Type v} [CommRing R] [IsArtinianRing R] [Small.{u} R]
  [Algebra R A] [Module.Finite R A]
  {E : Type u} [AddCommGroup E] [Module R E] {f : R ⧸ Ring.jacobson R →ₗ[R] E}
  (hf : IsInjectiveEnvelope f)

/-- The order anti-isomorphism from left perpendiculars of bounded cotilting modules
to covariantly finite coresolving subcategories of the same bound. -/
noncomputable def cotiltingOrderIso (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    (positiveExtLeftOrthogonal.{u} ''
      {Q : ObjectProperty (FGModuleCat.{u} A) | ∃ T : FGModuleCat.{u} A,
        T.IsClassicalCotilting hf ∧ HasInjectiveDimensionLE T n ∧ Q = additiveClosure T})ᵒᵈ ≃o
    {P : ObjectProperty (FGModuleCat.{u} A) // P.IsARCoresolving ∧
      P.IsCovariantlyFinite ∧ ∀ X, P X → HasInjectiveDimensionLE X n} := by
  have := IsArtinianRing.of_finite R A
  exact GaloisConnection.orderIsoDualImage
    (g := positiveExtRightOrthogonal.{u})
    (f := positiveExtLeftOrthogonal.{u})
    -- In the dual connection the double order dual on the source cancels,
    -- so the left perpendicular now serves as the lower adjoint.
    gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.dual
    (bijOn_positiveExtRightOrthogonal_positiveExtLeftOrthogonal_additiveClosure_cotilting
      (A := A) hf n).image_eq

@[simp]
theorem cotiltingOrderIso_apply (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    ∀ X : (positiveExtLeftOrthogonal.{u} ''
        {Q : ObjectProperty (FGModuleCat.{u} A) | ∃ T : FGModuleCat.{u} A,
          T.IsClassicalCotilting hf ∧ HasInjectiveDimensionLE T n ∧ Q = additiveClosure T})ᵒᵈ,
      (cotiltingOrderIso (A := A) hf n X).val = (ofDual X).val.positiveExtRightOrthogonal.{u} := by
  have := IsArtinianRing.of_finite R A
  intro X
  exact GaloisConnection.orderIsoDualImage_apply _ _ X

@[simp]
theorem cotiltingOrderIso_symm_apply (n : ℕ) :
    letI := IsArtinianRing.of_finite R A
    ∀ P : {P : ObjectProperty (FGModuleCat.{u} A) // P.IsARCoresolving ∧
        P.IsCovariantlyFinite ∧ ∀ X, P X → HasInjectiveDimensionLE X n},
      (ofDual ((cotiltingOrderIso (A := A) hf n).symm P)).val =
        P.val.positiveExtLeftOrthogonal.{u} := by
  have := IsArtinianRing.of_finite R A
  intro P
  apply GaloisConnection.orderIsoDualImage_symm_apply

end Cotilting

end FGModuleCat
