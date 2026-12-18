/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
import TauCeti.CategoryTheory.Equivalence.Trans

/-!
# Cartier duality over spectra

For a commutative ring `R`, `specCartierDuality` gives an anti-equivalence on finite locally
free commutative group schemes over `Spec R`. It transports
`FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDuality` through `affineEquivalence` to
`FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))`.

This gives Cartier duality on `FiniteFlatCommGroupScheme` over the affine base `Spec R`.
Gluing over a general base also requires compatibility with base change between spectra,
which we do not prove here.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé VIIA, §3.3.
* B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*, (3.22)–(3.24).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

open FiniteLocallyFreeCommAffineGroupSchemeCat (cartierDualFunctor cartierDuality)

variable (R : Type u) [CommRing R]

/-- Cartier duality on finite locally free commutative group schemes over a spectrum. -/
-- The endpoints in specCartierDuality_unitIso_hom_app must agree definitionally with
-- those of the affine unit mapped by (fromAffine _).op, and likewise for the counit.
@[expose]
noncomputable def specCartierDuality :
    (FiniteFlatCommGroupScheme (Spec (CommRingCat.of R)))ᵒᵖ ≌
      FiniteFlatCommGroupScheme (Spec (CommRingCat.of R)) :=
  (affineEquivalence (CommRingCat.of R)).op.trans <|
    (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDuality R).trans
      (affineEquivalence (CommRingCat.of R)).symm

/-- Cartier duality over a spectrum transports the affine dualization functor. -/
@[simp]
theorem specCartierDuality_functor :
    (specCartierDuality R).functor =
      (toAffine (CommRingCat.of R)).op ⋙ cartierDualFunctor R ⋙ fromAffine (CommRingCat.of R) :=
  (rfl)

/-- The inverse functor of Cartier duality is dualization again. -/
@[simp]
theorem specCartierDuality_inverse :
    (specCartierDuality R).inverse = (specCartierDuality R).functor.rightOp :=
  (rfl)

/-- The unit component is the image of the affine unit under `(fromAffine _).op`. -/
@[simp]
theorem specCartierDuality_unitIso_hom_app
    (G : (FiniteFlatCommGroupScheme (Spec (CommRingCat.of R)))ᵒᵖ) :
    (specCartierDuality R).unitIso.hom.app G =
      (fromAffine (CommRingCat.of R)).op.map
        ((cartierDuality R).unitIso.hom.app ((toAffine (CommRingCat.of R)).op.obj G)) := by
  simp only [specCartierDuality, Equivalence.trans_unit_app, Equivalence.unit,
    Equivalence.op_unitIso, Iso.symm_hom, NatIso.op_inv, NatTrans.op_app,
    affineEquivalence_unitIso_inv_app, Equivalence.symm_unitIso,
    affineEquivalence_counitIso_inv_app]
  -- Rebundling changes the implicit endpoints, so simp misses the two identities.
  refine (op_id_unop =≫ _).trans ((Category.id_comp _).trans (Functor.congr_map _ ?_))
  exact (_ ≫= (cartierDuality R).inverse.map_id _).trans (Category.comp_id _)

/-- The inverse unit component is the image of the affine inverse unit under `(fromAffine _).op`. -/
@[simp]
theorem specCartierDuality_unitIso_inv_app
    (G : (FiniteFlatCommGroupScheme (Spec (CommRingCat.of R)))ᵒᵖ) :
    (specCartierDuality R).unitIso.inv.app G =
      (fromAffine (CommRingCat.of R)).op.map
        ((cartierDuality R).unitIso.inv.app ((toAffine (CommRingCat.of R)).op.obj G)) := by
  simp only [← Iso.app_inv, ← Functor.mapIso_inv]
  apply (Iso.inv_eq_inv _ _).mpr
  simpa only [Iso.app_hom, Functor.mapIso_hom] using specCartierDuality_unitIso_hom_app R G

/-- The counit component is the image of the affine counit under `fromAffine`. -/
@[simp]
theorem specCartierDuality_counitIso_hom_app
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    (specCartierDuality R).counitIso.hom.app G =
      (fromAffine (CommRingCat.of R)).map
        ((cartierDuality R).counitIso.hom.app ((toAffine (CommRingCat.of R)).obj G)) := by
  simp only [specCartierDuality, Equivalence.trans_counit_app, Equivalence.counit,
    Equivalence.op_counitIso, Iso.symm_hom, NatIso.op_inv, NatTrans.op_app,
    affineEquivalence_counitIso_inv_app, Equivalence.symm_counitIso,
    affineEquivalence_unitIso_inv_app]
  -- Here the opposite identity is inside the composite functor's map.
  refine (Functor.congr_map _ op_id_unop =≫ _).trans ?_
  exact (CategoryTheory.Functor.map_id _ _ =≫ _).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The inverse counit component is the image of the affine inverse counit under `fromAffine`. -/
@[simp]
theorem specCartierDuality_counitIso_inv_app
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    (specCartierDuality R).counitIso.inv.app G =
      (fromAffine (CommRingCat.of R)).map
        ((cartierDuality R).counitIso.inv.app ((toAffine (CommRingCat.of R)).obj G)) := by
  simp only [← Iso.app_inv, ← Functor.mapIso_inv]
  apply (Iso.inv_eq_inv _ _).mpr
  simpa only [Iso.app_hom, Functor.mapIso_hom] using specCartierDuality_counitIso_hom_app R G

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
