/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.CartierDuality.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence
public import TauCeti.CategoryTheory.Monoidal.Mon
import TauCeti.CategoryTheory.Equivalence.Trans

/-!
# Cartier duality over an affine base

This file transports finite locally free Cartier duality from coordinate Hopf algebras to
commutative affine group schemes over an arbitrary commutative ring. A morphism to an affine base
is finite locally free when it is finite, flat, and locally of finite presentation. For a Hopf
spectrum these three conditions say exactly that its coordinate algebra is finite projective over
the base (`TauCeti.moduleProjective_iff_flat_and_locallyOfFinitePresentation_hopfSpec`).
Commutativity of the group object is cocommutativity of the coordinate Hopf algebra
(`TauCeti.isCocomm_iff_isCommMonObj_hopfSpec`).

The resulting anti-equivalence is Cartier duality over an arbitrary affine base. Its objects
explicitly include flatness and finite presentation; these hypotheses cannot be omitted over a
general ring. Because the Hopf-algebra equivalence being transported already knows its own
inverse, so does this one: the inverse is Cartier dualization again, and the counit is the
inverse of the double-dual isomorphism `cartierDualDualIso`.

## Main declarations

* `TauCeti.finiteLocallyFreeCommAffineGroupSchemeProperty`: the object property selecting finite
  locally free commutative affine group schemes over an affine base.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat`: the category selected by that property.
* `finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat`:
  the restricted anti-equivalence over a commutative ring.
  Its `functorCompFullSubcategoryιIso`, `functorCompιIso`, `inverseCompιIso`, and
  `rightOpInverseCompιIso` describe the two functors after forgetting the property proofs.
  The components of the first comparison in both directions are transports along
  `functor_obj_obj`. The formula `functor_map_hom` gives the corresponding map on spectra.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDuality`: Cartier duality over an
  arbitrary affine base, with `cartierDuality_functor` and `cartierDuality_inverse` computing
  both of its directions as transported finite dualization.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual` and
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra`: the Cartier dual of a
  group scheme and its coordinate Hopf algebra, related by `cartierDual_eq` and
  `coordinateHopfAlgebraCartierDualIso`.
  `cartierDualFunctor_map` computes the dual of a morphism. The forward coordinate comparison
  comes from the unit of the equivalence by `coordinateHopfAlgebraCartierDualIso_hom`.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.finrank_coordinateHopfAlgebra_pos`: over a
  local ring, the coordinate Hopf algebra has positive rank.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.isIso_iff_bijective`: a homomorphism is an
  isomorphism exactly when its comorphism on coordinate Hopf algebras is bijective.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso`:
  the comparison with the Hopf spectrum of the coordinate algebra in the ambient affine category.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualIso`: the double-dual
  isomorphism `G ≅ D(D(G))`, natural by `cartierDualDualIso_hom_naturality`.
  `cartierDualDualIso_inv` describes the inverse via evaluation on the coordinate Hopf
  algebra, the dual of the coordinate comparison and the Hopf spectrum counit.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé VIIA, §3.3,
  for Cartier duality.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), Section 11.c, with Aside 11.17 for a base ring.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace TauCeti

universe u

/-- The object property selecting finite locally free commutative affine group schemes over an
affine base. Finite local freeness is expressed by the standard scheme-theoretic conjunction of
finiteness, flatness, and local finite presentation. -/
def finiteLocallyFreeCommAffineGroupSchemeProperty (S : CommRingCat.{u}) :
    ObjectProperty (AffineGroupSchemeCat S) :=
  fun G => IsFinite G.obj.X.hom ∧ Flat G.obj.X.hom ∧
    LocallyOfFinitePresentation G.obj.X.hom ∧ IsCommMonObj G.obj.X

/-- Membership in the finite-locally-free commutative affine-group-scheme property. -/
@[simp]
theorem finiteLocallyFreeCommAffineGroupSchemeProperty_iff
    (S : CommRingCat.{u}) (G : AffineGroupSchemeCat S) :
    finiteLocallyFreeCommAffineGroupSchemeProperty S G ↔
      IsFinite G.obj.X.hom ∧ Flat G.obj.X.hom ∧
        LocallyOfFinitePresentation G.obj.X.hom ∧ IsCommMonObj G.obj.X :=
  Iff.rfl

instance (S : CommRingCat.{u}) :
    (finiteLocallyFreeCommAffineGroupSchemeProperty S).IsClosedUnderIsomorphisms where
  of_iso e hG := by
    let e' := (affineGroupSchemeProperty S).ι.mapIso e
    exact ⟨(MorphismProperty.over_iso_iff (@IsFinite) ((Grp.forget _).mapIso e')).mp hG.1,
      (MorphismProperty.over_iso_iff (@Flat) ((Grp.forget _).mapIso e')).mp hG.2.1,
      (MorphismProperty.over_iso_iff (@LocallyOfFinitePresentation)
        ((Grp.forget _).mapIso e')).mp hG.2.2.1,
      isCommMonObj_of_grp_iso e' hG.2.2.2⟩

/-- Under the affine Hopf/group-scheme anti-equivalence over a commutative ring, finite
projectivity and cocommutativity of the coordinate Hopf algebra correspond to finite local
freeness and commutativity of the affine group scheme. -/
theorem finiteLocallyFreeCommAffineGroupSchemeProperty_inverseImage
    (R : Type u) [CommRing R] :
    (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).inverseImage
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor =
      (finiteLocallyFreeBicommutativeHopfAlgProperty R).op := by
  apply objectProperty_inverseImage_commHopfAlgCatOpEquiv R
  intro H
  rw [finiteLocallyFreeCommAffineGroupSchemeProperty_iff,
    finiteLocallyFreeBicommutativeHopfAlgProperty_iff]
  constructor
  · intro h
    have hfinite : Module.Finite R H :=
      (moduleFinite_iff_isFinite_hopfSpec R H).mpr h.1
    let _ : Module.Finite R H := hfinite
    exact ⟨hfinite,
      (moduleProjective_iff_flat_and_locallyOfFinitePresentation_hopfSpec R H).mpr
        ⟨h.2.1, h.2.2.1⟩,
      (isCocomm_iff_isCommMonObj_hopfSpec R H).mpr h.2.2.2⟩
  · intro h
    let _ : Module.Finite R H := h.1
    have hprojective :=
      (moduleProjective_iff_flat_and_locallyOfFinitePresentation_hopfSpec R H).mp h.2.1
    exact ⟨(moduleFinite_iff_isFinite_hopfSpec R H).mp h.1,
      hprojective.1, hprojective.2,
      (isCocomm_iff_isCommMonObj_hopfSpec R H).mp h.2.2⟩

/-- The category of finite locally free commutative affine group schemes over an affine base. -/
abbrev FiniteLocallyFreeCommAffineGroupSchemeCat (S : CommRingCat.{u}) : Type _ :=
  (finiteLocallyFreeCommAffineGroupSchemeProperty S).FullSubcategory

instance {S : CommRingCat.{u}} (G : FiniteLocallyFreeCommAffineGroupSchemeCat S) :
    IsFinite G.obj.obj.X.hom := G.property.1

instance {S : CommRingCat.{u}} (G : FiniteLocallyFreeCommAffineGroupSchemeCat S) :
    Flat G.obj.obj.X.hom := G.property.2.1

instance {S : CommRingCat.{u}} (G : FiniteLocallyFreeCommAffineGroupSchemeCat S) :
    LocallyOfFinitePresentation G.obj.obj.X.hom := G.property.2.2.1

instance {S : CommRingCat.{u}} (G : FiniteLocallyFreeCommAffineGroupSchemeCat S) :
    IsCommMonObj G.obj.obj.X := G.property.2.2.2

/-- `Spec` as an anti-equivalence from finite locally free bicommutative Hopf algebras to finite
locally free commutative affine group schemes over an arbitrary commutative ring. -/
noncomputable def
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    (R : Type u) [CommRing R] :
    (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)ᵒᵖ ≌
      FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  (ObjectProperty.opEquivalence
    (finiteLocallyFreeBicommutativeHopfAlgProperty R)).symm.trans <|
    (commHopfAlgCatOpEquivAffineGroupSchemeCat
      (CommRingCat.of R)).congrFullSubcategory
        (finiteLocallyFreeCommAffineGroupSchemeProperty_inverseImage R)

namespace
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

/-- The restricted equivalence followed by the finite-locally-free inclusion is the unrestricted
equivalence applied after forgetting the property proofs. This isomorphism isolates the
implementation of the object-property restrictions, so that downstream files never have to unfold
them. -/
noncomputable def functorCompFullSubcategoryιIso (R : Type u) [CommRing R] :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor ⋙
        (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ≅
      (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
          (CommHopfAlgCat.{u} R)).op ⋙
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor :=
  Iso.refl _

section

variable (R : Type u) [CommRing R] (H : (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)ᵒᵖ)

/-- Forgetting the restrictions on the spectrum gives the ambient Hopf spectrum. -/
theorem functor_obj_obj :
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).functor.obj H).obj =
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor.obj
          (op H.unop.obj) := by
  -- The opposite and full subcategory equivalences retain the underlying object.
  rfl

/-- The forward comparison transports the restricted spectrum to the ambient one. -/
@[simp]
theorem functorCompFullSubcategoryιIso_hom_app :
    (functorCompFullSubcategoryιIso R).hom.app H = eqToHom (functor_obj_obj R H) := by
  rw [functorCompFullSubcategoryιIso, Iso.refl_hom, NatTrans.id_app]
  -- The full subcategory lift makes the object identification reflexive.
  exact (eqToHom_refl _ (functor_obj_obj R H)).symm

/-- The inverse comparison transports the ambient spectrum to the restricted one. -/
@[simp]
theorem functorCompFullSubcategoryιIso_inv_app :
    (functorCompFullSubcategoryιIso R).inv.app H = eqToHom (functor_obj_obj R H).symm :=
  (Iso.inv_eq_inv ((functorCompFullSubcategoryιIso R).app H)
    (eqToIso (functor_obj_obj R H))).mpr (functorCompFullSubcategoryιIso_hom_app R H)

/-- After forgetting the restrictions, the spectrum map is the ambient spectrum map
transported along the two object identifications. -/
theorem functor_map_hom {A B : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : A ⟶ B) :
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).functor.map f.op).hom =
        eqToHom (functor_obj_obj R (op B)) ≫
          (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor.map f.hom.op ≫
          eqToHom (functor_obj_obj R (op A)).symm := by
  -- The forgetful functor on the full subcategory sends f to f.hom by definition.
  simpa only [functorCompFullSubcategoryιIso_hom_app, functorCompFullSubcategoryιIso_inv_app,
    Functor.comp_map, ObjectProperty.ι_map, Functor.op_map, Quiver.Hom.unop_op] using!
    (NatIso.naturality_2 (functorCompFullSubcategoryιIso R) f.op).symm

end

/-- The restricted anti-equivalence followed by the inclusions into affine group schemes and all
group schemes is Mathlib's `hopfSpec` after forgetting the finiteness, projectivity, and
cocommutativity proofs. -/
noncomputable def functorCompιIso (R : Type u) [CommRing R] :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor ⋙
        (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
        (affineGroupSchemeProperty (CommRingCat.of R)).ι ≅
      (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
          (CommHopfAlgCat.{u} R)).op ⋙ hopfSpec (CommRingCat.of R) :=
  Functor.isoWhiskerRight
      (functorCompFullSubcategoryιIso R)
      (affineGroupSchemeProperty (CommRingCat.of R)).ι ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
        (CommHopfAlgCat.{u} R)).op
      (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso (CommRingCat.of R))

/-- The object produced by the finite-locally-free Hopf/group-scheme anti-equivalence is
its bundled Hopf spectrum. -/
noncomputable def functorObjIso (R : Type u) [CommRing R]
    (H : (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)ᵒᵖ) :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).functor.obj H ≅
      ⟨⟨(hopfSpec (CommRingCat.of R)).obj (op H.unop.obj), by
          rw [affineGroupSchemeProperty_iff, hopfSpec_obj_X_left]
          infer_instance⟩, by
        have hH := (finiteLocallyFreeBicommutativeHopfAlgProperty_iff R H.unop.obj).mp
          H.unop.property
        let _ : Module.Finite R H.unop.obj := hH.1
        have hp := (moduleProjective_iff_flat_and_locallyOfFinitePresentation_hopfSpec
          R H.unop.obj).mp hH.2.1
        exact ⟨(moduleFinite_iff_isFinite_hopfSpec R H.unop.obj).mp
          hH.1, hp.1, hp.2,
          (isCocomm_iff_isCommMonObj_hopfSpec R H.unop.obj).mp hH.2.2⟩⟩ :=
  ObjectProperty.isoMk _ <| ObjectProperty.isoMk _ ((functorCompιIso R).app H)

/-- After forgetting the property proofs, the object comparison is the Hopf--spectrum
functor comparison. -/
theorem functorObjIso_hom_hom_hom (R : Type u) [CommRing R]
    (H : (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)ᵒᵖ) :
    (functorObjIso R H).hom.hom.hom = (functorCompιIso R).hom.app H :=
  (rfl)

/-- The inverse restricted anti-equivalence computes as the unrestricted coordinate-Hopf-algebra
functor after forgetting finite local freeness and commutativity. -/
noncomputable def inverseCompιIso (R : Type u) [CommRing R] :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).inverse ⋙
        (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
          (CommHopfAlgCat.{u} R)).op ≅
      (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse :=
  Iso.refl _

/-- The `rightOp` inverse used in scheme-level Cartier duality computes, after forgetting
finiteness, projectivity and cocommutativity, as the opposite of the unrestricted coordinate
Hopf-algebra functor. -/
noncomputable def rightOpInverseCompιIso (R : Type u) [CommRing R] :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.inverse ⋙
        forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R) ≅
      ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse).leftOp := by
  let e := inverseCompιIso R
  exact
    { hom := e.inv.leftOp
      inv := e.hom.leftOp }

end
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

namespace FiniteLocallyFreeCommAffineGroupSchemeCat

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

/-- **Cartier duality for finite locally free commutative affine group schemes over an arbitrary
commutative base ring.**

Transporting `FiniteLocallyFreeBicommutativeHopfAlgCat.cartierDuality` rather than the bare
dualization functor keeps the inverse computable: it is again Cartier dualization, and the counit
is the inverse of the double-dual evaluation isomorphism `cartierDualDualIso`.

The body is exposed so that `cartierDuality_inverse` holds definitionally, without which
`cartierDualDualNatIso` does not typecheck. -/
@[expose]
noncomputable def cartierDuality
    (R : Type u) [CommRing R] :
    (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))ᵒᵖ ≌
      FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).rightOp).symm.trans <|
    (FiniteLocallyFreeBicommutativeHopfAlgCat.cartierDuality (k := R)).rightOp.trans
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R)

/-- The forward functor of Cartier duality over an arbitrary affine base is finite dualization
transported through the finite-locally-free Hopf--spectrum anti-equivalence. -/
@[simp]
theorem cartierDuality_functor (R : Type u) [CommRing R] :
    (cartierDuality R).functor =
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse ⋙
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := R)).rightOp ⋙
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor :=
  (rfl)

/-- Cartier dualization as a contravariant endofunctor on finite locally free commutative affine
group schemes. -/
noncomputable abbrev cartierDualFunctor (R : Type u) [CommRing R] :
    (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))ᵒᵖ ⥤
      FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  (cartierDuality R).functor

/-- The inverse of Cartier duality is Cartier dualization again. This is the identification that
`CategoryTheory.Functor.asEquivalence` cannot provide. -/
@[simp]
theorem cartierDuality_inverse (R : Type u) [CommRing R] :
    (cartierDuality R).inverse = (cartierDualFunctor R).rightOp :=
  (rfl)

/-- The coordinate Hopf algebra of a finite locally free commutative affine group scheme. -/
noncomputable abbrev coordinateHopfAlgebra (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R :=
  (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).rightOp.inverse.obj (op G)

/-- Over a local ring, the coordinate Hopf algebra of a finite locally free commutative affine group
scheme, which is then free, has positive rank. -/
theorem finrank_coordinateHopfAlgebra_pos {R : Type u} [CommRing R] [IsLocalRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    0 < Module.finrank R (coordinateHopfAlgebra R G) := by
  have : Module.Free R (coordinateHopfAlgebra R G) := Module.free_of_flat_of_isLocalRing
  have : Nontrivial (coordinateHopfAlgebra R G) := Bialgebra.nontrivial R
  exact (Module.finrank_pos_iff_of_free R _).2 inferInstance

/-- A homomorphism of finite locally free commutative affine group schemes is an isomorphism
exactly when its comorphism on coordinate Hopf algebras is bijective. -/
theorem isIso_iff_bijective {R : Type u} [CommRing R]
    {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ H) :
    IsIso f ↔ Function.Bijective
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map f.op).hom.hom := by
  rw [← ConcreteCategory.isIso_iff_bijective, ← ObjectProperty.ι_map, isIso_iff_of_reflects_iso,
    isIso_iff_of_reflects_iso, isIso_op_iff]

/-- The Hopf spectrum of the coordinate Hopf algebra recovers the underlying group scheme
over `Spec R`. -/
noncomputable def hopfSpecCoordinateHopfAlgebraGrpIso (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (hopfSpec (CommRingCat.of R)).obj (op (coordinateHopfAlgebra R G).obj) ≅
      (affineGroupSchemeProperty (CommRingCat.of R)).ι.obj G.obj := by
  -- `coordinateHopfAlgebra` uses `rightOp.inverse`; after taking `op` and forgetting the
  -- property proofs it is the source of `inverseCompιIso.app G`.
  let e := (inverseCompιIso R).app G
  exact (hopfSpec (CommRingCat.of R)).mapIso e ≪≫
    AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso R G.obj

/-- The Hopf spectrum of the coordinate Hopf algebra recovers the original affine group scheme,
after forgetting finite local freeness and commutativity. -/
noncomputable def hopfSpecCoordinateHopfAlgebraIso (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor.obj
        (op (coordinateHopfAlgebra R G).obj) ≅
      (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.obj G :=
  (affineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
    ((commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso (CommRingCat.of R)).app
        (op (coordinateHopfAlgebra R G).obj) ≪≫
      hopfSpecCoordinateHopfAlgebraGrpIso R G)

/-- The Cartier dual of a finite locally free commutative affine group scheme. -/
noncomputable abbrev cartierDual (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  (cartierDualFunctor R).obj (op G)

/-- The Cartier dual is represented by the finite dual of the coordinate Hopf algebra. -/
@[simp]
theorem cartierDual_eq (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    cartierDual R G =
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).functor.obj
          (op (FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra R G))) :=
  (rfl)

open TauCeti renaming
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat → E in
/-- The Cartier dual of a morphism is the Hopf spectrum of the dual coordinate map. -/
@[simp]
theorem cartierDualFunctor_map {R : Type u} [CommRing R]
    {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ H) :
    (cartierDualFunctor R).map f.op =
      (E R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap ((E R).inverse.map f).unop).op := by
  -- The source and target depend on the functor. Apply the map law to the composite
  -- in cartierDuality_functor so that both endpoints reduce along with the map.
  refine (Functor.comp_map (E R).rightOp.inverse
    (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.rightOp ⋙ (E R).functor) f.op).trans ?_
  rw [Functor.comp_map, Equivalence.rightOp_inverse_map, Quiver.Hom.unop_op,
    Functor.rightOp_map, Quiver.Hom.op_unop]
  exact (E R).functor.congr_map (congrArg Quiver.Hom.op
    (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor_map ((E R).inverse.map f)))

/-- Cartier dualization of a Hopf spectrum is the Hopf spectrum of the finite dual. -/
noncomputable def cartierDualHopfSpecIso (R : Type u) [CommRing R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    cartierDual R
        ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor.obj (op H)) ≅
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).functor.obj (op (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H)) := by
  rw [cartierDual_eq]
  exact
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).functor.mapIso
        ((FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.mapIso
          ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
            R).unitIso.app (op H))).op)

/-- On morphisms, the Hopf--spectrum duality comparison is induced by the equivalence unit
and finite dualization. -/
theorem cartierDualHopfSpecIso_hom (R : Type u) [CommRing R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    let E :=
      finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
    (cartierDualHopfSpecIso R H).hom =
      eqToHom (cartierDual_eq R _) ≫ E.functor.map
        ((FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.mapIso
          (E.unitIso.app (op H))).op.hom) := by
  rfl

/-- **The coordinate Hopf algebra of a Cartier dual is the finite dual of the coordinate Hopf
algebra**, naturally in the group scheme. -/
noncomputable def coordinateHopfAlgebraCartierDualNatIso (R : Type u) [CommRing R] :
    (cartierDualFunctor R).rightOp ⋙
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse ≅
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse.rightOp ⋙ FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor :=
  Functor.isoWhiskerLeft
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.rightOp ⋙ FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor)
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.unitIso.symm

/-- The coordinate Hopf algebra of the Cartier dual of a single group scheme. -/
noncomputable abbrev coordinateHopfAlgebraCartierDualIso (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    coordinateHopfAlgebra R (cartierDual R G) ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra R G) :=
  (coordinateHopfAlgebraCartierDualNatIso R).app G

open TauCeti renaming
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat → E in
open FiniteLocallyFreeBicommutativeHopfAlgCat (dual) in
/-- The map from the coordinates of the Cartier dual to the finite dual of the coordinates
of `G` is the unit of the Hopf spectrum equivalence viewed in the opposite direction. -/
theorem coordinateHopfAlgebraCartierDualIso_hom {R : Type u} [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (coordinateHopfAlgebraCartierDualIso R G).hom =
      ((E R).unit.app (op (dual (coordinateHopfAlgebra R G)))).unop := by
  rw [coordinateHopfAlgebraCartierDualIso, Iso.app_hom,
    coordinateHopfAlgebraCartierDualNatIso, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom]
  -- The whiskering functor is the composite of coordinates and finite dualization,
  -- so its value at G is definitionally the dual of coordinateHopfAlgebra R G.
  exact (E R).rightOp_unitIso_inv_app (dual (coordinateHopfAlgebra R G))

/-- **Cartier duality is involutive.** Every finite locally free commutative affine group scheme
is naturally isomorphic to its Cartier double dual. -/
noncomputable def cartierDualDualNatIso (R : Type u) [CommRing R] :
    𝟭 (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) ≅
      (cartierDualFunctor R).rightOp ⋙ cartierDualFunctor R :=
  (cartierDuality R).counitIso.symm

/-- The double-dual isomorphism of a single finite locally free commutative affine group
scheme. -/
noncomputable abbrev cartierDualDualIso (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    G ≅ cartierDual R (cartierDual R G) :=
  (cartierDualDualNatIso R).app G

/-- The double-dual isomorphism is the inverse counit of `cartierDuality`. -/
@[simp]
theorem cartierDualDualNatIso_hom_app (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (cartierDualDualNatIso R).hom.app G = (cartierDuality R).counitIso.inv.app G :=
  (rfl)

/-- The inverse double-dual isomorphism is the counit of `cartierDuality`. -/
@[simp]
theorem cartierDualDualNatIso_inv_app (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (cartierDualDualNatIso R).inv.app G = (cartierDuality R).counitIso.hom.app G :=
  (rfl)

open TauCeti renaming
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat → E in
open FiniteLocallyFreeBicommutativeHopfAlgCat
  (evalIso dualMap dual dualFunctor_map cartierDuality_counitIso_inv_app) in
/-- The inverse biduality map from the double Cartier dual to `G` is the Hopf spectrum of
evaluation followed on coordinates by the dual of the coordinate comparison. The counit
identifies the spectrum of the coordinate algebra of `G` with `G`. -/
@[reassoc]
theorem cartierDualDualIso_inv {R : Type u} [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (cartierDualDualIso R G).inv =
      (E R).functor.map ((evalIso (coordinateHopfAlgebra R G)).hom ≫
        dualMap (coordinateHopfAlgebraCartierDualIso R G).hom).op ≫ (E R).counit.app G := by
  rw [cartierDualDualIso, Iso.app_inv, cartierDualDualNatIso_inv_app]
  simp only [cartierDuality, Equivalence.trans_counit_app, Equivalence.trans_functor,
    Equivalence.trans_inverse, Functor.comp_map, Functor.comp_obj]
  simp only [Equivalence.counit, Equivalence.symm_counitIso, Iso.symm_hom,
    Equivalence.rightOp_unitIso_inv_app, Equivalence.rightOp_counitIso_hom_app,
    Equivalence.rightOp_functor_map, Equivalence.rightOp_inverse_obj,
    cartierDuality_counitIso_inv_app, Quiver.Hom.op_unop]
  rw [coordinateHopfAlgebraCartierDualIso_hom, op_comp, Functor.map_comp_assoc]
  -- By the Hopf cartierDuality_functor and cartierDuality_inverse, the remaining
  -- map is finite dualization applied to the spectrum unit at the dual algebra.
  have hmap := dualFunctor_map ((E R).unit.app (op (dual (coordinateHopfAlgebra R G))))
  exact congrArg (· ≫ _) ((E R).functor.congr_map (congrArg Quiver.Hom.op hmap))

/-- The double-dual isomorphism is natural in the group scheme. -/
@[reassoc]
theorem cartierDualDualIso_hom_naturality (R : Type u) [CommRing R]
    {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ H) :
    f ≫ (cartierDualDualIso R H).hom =
      (cartierDualDualIso R G).hom ≫
        (cartierDualFunctor R).map ((cartierDualFunctor R).map f.op).op :=
  (cartierDualDualNatIso R).hom.naturality f

/-- The unit of affine Cartier duality is opposite inverse biduality. -/
@[simp]
theorem cartierDuality_unitIso_hom_app {R : Type u} [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (cartierDuality R).unitIso.hom.app (op G) = (cartierDualDualIso R G).inv.op := by
  rw [cartierDualDualIso, Iso.app_inv, cartierDualDualNatIso_inv_app]
  apply Quiver.Hom.unop_inj
  refine Eq.trans ?_ (Quiver.Hom.unop_op ((cartierDuality R).counitIso.hom.app G)).symm
  simp only [cartierDuality, Equivalence.trans_unit_app, Equivalence.trans_counit_app,
    Equivalence.trans_functor, Equivalence.trans_inverse, Functor.comp_map, Functor.comp_obj]
  simp only [Equivalence.unit, Equivalence.counit, Equivalence.symm_unitIso,
    Equivalence.symm_functor, Equivalence.symm_inverse, op_comp, Functor.map_comp, Category.assoc,
    FiniteLocallyFreeBicommutativeHopfAlgCat.cartierDuality_functor,
    FiniteLocallyFreeBicommutativeHopfAlgCat.cartierDuality_inverse,
    Functor.rightOp_map, Functor.rightOp_obj, op_unop, unop_op,
    Equivalence.symm_counitIso, Iso.symm_hom, Equivalence.rightOp_counitIso_inv_app,
    Equivalence.rightOp_unitIso_hom_app, Equivalence.rightOp_inverse_map,
    Equivalence.rightOp_unitIso_inv_app, Equivalence.rightOp_counitIso_hom_app,
    Equivalence.rightOp_functor_map, Equivalence.rightOp_inverse_obj,
    Equivalence.rightOp_functor_obj, Quiver.Hom.op_unop, Quiver.Hom.unop_op, unop_comp,
    FiniteLocallyFreeBicommutativeHopfAlgCat.cartierDuality_unitIso_inv_app,
    FiniteLocallyFreeBicommutativeHopfAlgCat.cartierDuality_counitIso_inv_app]
  -- The composite functor endpoints hide the final op-unop cancellation on evaluation.
  rfl

/-- The inverse unit of affine Cartier duality is opposite biduality. -/
@[simp]
theorem cartierDuality_unitIso_inv_app {R : Type u} [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (cartierDuality R).unitIso.inv.app (op G) = (cartierDualDualIso R G).hom.op :=
  (Iso.inv_eq_inv ((cartierDuality R).unitIso.app (op G))
    (cartierDualDualIso R G).symm.op).mpr (cartierDuality_unitIso_hom_app G)

/-- The dual of inverse biduality followed by inverse biduality on the dual is the identity. -/
@[reassoc (attr := simp↓)]
theorem cartierDualFunctor_map_cartierDualDualIso_inv_comp {R : Type u} [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (cartierDualFunctor R).map (cartierDualDualIso R G).inv.op ≫
      (cartierDualDualIso R (cartierDual R G)).inv = 𝟙 _ := by
  rw [← cartierDuality_unitIso_hom_app, cartierDualDualIso, Iso.app_inv,
    cartierDualDualNatIso_inv_app]
  -- The functor of cartierDuality sends op G to cartierDual R G by definition.
  exact (cartierDuality R).functor_unit_comp (op G)

end FiniteLocallyFreeCommAffineGroupSchemeCat

end TauCeti
