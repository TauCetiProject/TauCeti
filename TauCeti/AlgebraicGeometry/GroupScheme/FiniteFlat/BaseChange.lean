/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.BaseChange

/-!
# Affine comparison and base change for finite locally free commutative group schemes

For an `R`-algebra `S`, both directions of `affineEquivalence` commute with pullback along
`Spec.algebraMap R S : Spec S ⟶ Spec R`. The two natural isomorphisms are
`baseChangeFunctorCompFromAffineIso` and `baseChangeFunctorCompToAffineIso`.
The comparison is induced by the two descriptions of the pullback in `Grp (Over (Spec S))`.
This lets one use the affine Cartier duality base-change isomorphism with group schemes
obtained by restriction from an arbitrary base.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Forgetting the affine bundling commutes with base change along `Spec S ⟶ Spec R`. -/
noncomputable def baseChangeFunctorCompFromAffineIso :
    FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S ⋙
        fromAffine (CommRingCat.of S) ≅
      fromAffine (CommRingCat.of R) ⋙
        baseChangeFunctor (Spec.algebraMap R S) :=
  -- Both composites with toGrp have the same underlying group objects as in
  -- fromAffineCompToGrpIso. The affine base change is a lift of pullback on these objects.
  Functor.fullyFaithfulCancelRight (toGrp (Spec (CommRingCat.of S))) <|
    Functor.isoWhiskerRight
        (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S)
        (affineGroupSchemeProperty (CommRingCat.of S)).ι ≪≫
      (Functor.isoWhiskerLeft (fromAffine (CommRingCat.of R))
        (baseChangeFunctorCompToGrpIso (Spec.algebraMap R S))).symm

/-- On group objects the comparison is the composite of the two pullback
identifications. -/
@[simp]
theorem baseChangeFunctorCompFromAffineIso_hom_app_hom
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((baseChangeFunctorCompFromAffineIso R S).hom.app G).hom =
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).hom.app G).hom ≫
      eqToHom (((fromAffine (CommRingCat.of R)).obj G).grpMk_baseChange
        (Spec.algebraMap R S)).symm := by
  rw [baseChangeFunctorCompFromAffineIso, Functor.fullyFaithfulCancelRight_hom_app,
    toGrp_preimage, homMk_hom]
  -- Whiskering on the right forgets the affine bundling, leaving the second factor.
  exact congrArg (fun f => _ ≫ f) (baseChangeFunctorCompToGrpIso_inv_app
    (Spec.algebraMap R S) ((fromAffine (CommRingCat.of R)).obj G))

/-- On group objects the inverse comparison is the composite of the two pullback
identifications. -/
@[simp]
theorem baseChangeFunctorCompFromAffineIso_inv_app_hom
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((baseChangeFunctorCompFromAffineIso R S).inv.app G).hom =
      eqToHom (((fromAffine (CommRingCat.of R)).obj G).grpMk_baseChange
        (Spec.algebraMap R S)) ≫
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.app
        G).hom := by
  rw [baseChangeFunctorCompFromAffineIso, Functor.fullyFaithfulCancelRight_inv_app,
    toGrp_preimage, homMk_hom]
  -- In the inverse composite it is the first factor that identifies the pullback.
  exact congrArg (fun f => f ≫ _) (baseChangeFunctorCompToGrpIso_hom_app
    (Spec.algebraMap R S) ((fromAffine (CommRingCat.of R)).obj G))

/-- Passing to the affine category commutes with base change along `Spec S ⟶ Spec R`. -/
noncomputable def baseChangeFunctorCompToAffineIso :
    baseChangeFunctor (Spec.algebraMap R S) ⋙ toAffine (CommRingCat.of S) ≅
      toAffine (CommRingCat.of R) ⋙
        FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S :=
  -- The unit and counit of affineEquivalence are identities, so the reverse square
  -- is obtained simply by whiskering the inverse comparison.
  Functor.isoWhiskerLeft (toAffine (CommRingCat.of R)) <|
    Functor.isoWhiskerRight (baseChangeFunctorCompFromAffineIso R S).symm
      (toAffine (CommRingCat.of S))

/-- The comparison in the affine category is the rebundled inverse comparison
over the spectrum. -/
theorem baseChangeFunctorCompToAffineIso_hom_app
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    (baseChangeFunctorCompToAffineIso R S).hom.app G =
      (toAffine (CommRingCat.of S)).map
        ((baseChangeFunctorCompFromAffineIso R S).inv.app ((toAffine (CommRingCat.of R)).obj G)) :=
  (rfl)

/-- The inverse comparison in the affine category is the rebundled comparison
over the spectrum. -/
theorem baseChangeFunctorCompToAffineIso_inv_app
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    (baseChangeFunctorCompToAffineIso R S).inv.app G =
      (toAffine (CommRingCat.of S)).map
        ((baseChangeFunctorCompFromAffineIso R S).hom.app ((toAffine (CommRingCat.of R)).obj G)) :=
  (rfl)

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
