/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
public import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
public import TauCeti.CategoryTheory.Preadditive.Projective.Internal
public import TauCeti.Condensed.Light.NullSequence.Projective
public import TauCeti.Condensed.Light.Solid.Abelian

/-!
# Light solid objects of the derived category

Let `R` be a commutative ring. The null-sequence module `nullSeq R` is internally projective, so
internal Hom out of it is an exact functor on light condensed `R`-modules. Mathlib's
`CategoryTheory.Functor.mapDerivedCategory` extends it to the unbounded derived category, where it
is computed by applying internal Hom to each term of a complex. The null-sequence difference, the
identity minus precomposition by the null shift, extends to an endomorphism of this functor.

An object of the derived category is *derived light solid* if the extended difference is invertible
on it. This is the case exactly when each of its cohomology modules is light solid. The derived
light solid objects form a thick subcategory: a triangulated subcategory which is stable under
retracts. A module placed in one degree is derived light solid exactly when it is light solid.

## Main results

* `TauCeti.IsDerivedLightSolid`: the null-sequence test on the derived category.
* `TauCeti.isDerivedLightSolid_iff_isLightSolid_homology`: a complex is derived light solid if and
  only if each of its cohomology modules is light solid.
* `TauCeti.isDerivedLightSolid_eq_homologyIn`: the same criterion as an equality with
  `DerivedCategory.homologyIn IsLightSolid`.
* `TauCeti.isDerivedLightSolid_Q_obj_iff`: the test on a representing complex.
* `TauCeti.isDerivedLightSolid_singleFunctor_obj_iff`: the test on a module in one degree.
* `TauCeti.IsDerivedLightSolid` is triangulated and stable under retracts (instances).

## References

* J. E. Rodríguez Camargo, *Notes on Solid Geometry*, arXiv:2603.03012v1 (2026), Definition 3.2.1
  and Theorem 3.2.4.
-/

public section

universe w u

open CategoryTheory Limits LightCondensed LightCondMod DerivedCategory

namespace TauCeti

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (LightCondMod.{u} R)]

/-- An object of the derived category of light condensed modules is derived light solid if the
null-sequence difference is invertible on its derived internal Hom out of `nullSeq R`. Since
internal Hom out of `nullSeq R` is exact, its derived functor is
`CategoryTheory.Functor.mapDerivedCategory`, and the difference on it is the transformation induced
by `LightCondMod.lightSolidDifferenceNatTrans`. -/
def IsDerivedLightSolid : ObjectProperty (DerivedCategory (LightCondMod.{u} R)) := fun K ↦
  IsIso ((NatTrans.mapDerivedCategory (lightSolidDifferenceNatTrans R)).app K)

/-- The defining invertibility criterion for derived solidity. -/
lemma isDerivedLightSolid_iff (K : DerivedCategory (LightCondMod.{u} R)) :
    IsDerivedLightSolid K ↔
      IsIso ((NatTrans.mapDerivedCategory (lightSolidDifferenceNatTrans R)).app K) := by rfl

/-- **Derived solidity is detected on cohomology**: an object of the unbounded derived category is
derived light solid if and only if each of its cohomology modules is light solid. -/
theorem isDerivedLightSolid_iff_isLightSolid_homology
    (K : DerivedCategory (LightCondMod.{u} R)) :
    IsDerivedLightSolid K ↔
      ∀ n : ℤ, IsLightSolid ((homologyFunctor (LightCondMod.{u} R) n).obj K) := by
  simp only [isDerivedLightSolid_iff, NatTrans.isIso_mapDerivedCategory_app_iff,
    lightSolidDifferenceNatTrans_app, isLightSolid_iff]

/-- The derived light solid objects are the objects whose cohomology modules are light solid. -/
theorem isDerivedLightSolid_eq_homologyIn :
    IsDerivedLightSolid (R := R) = homologyIn IsLightSolid := by
  ext K
  rw [isDerivedLightSolid_iff_isLightSolid_homology, homologyIn_iff]

/-- The object represented by a complex `L` is derived light solid if and only if the
null-sequence difference, applied in each degree of `L`, is a quasi-isomorphism. -/
theorem isDerivedLightSolid_Q_obj_iff (L : CochainComplex (LightCondMod.{u} R) ℤ) :
    IsDerivedLightSolid (Q.obj L) ↔
      QuasiIso ((NatTrans.mapHomologicalComplex (lightSolidDifferenceNatTrans R) (.up ℤ)).app L) :=
  (isDerivedLightSolid_iff _).trans (NatTrans.isIso_mapDerivedCategory_app_Q_obj_iff _ _)

/-- A module placed in one degree is derived light solid if and only if it is light solid. -/
@[simp]
theorem isDerivedLightSolid_singleFunctor_obj_iff (M : LightCondMod.{u} R) (n : ℤ) :
    IsDerivedLightSolid ((singleFunctor (LightCondMod.{u} R) n).obj M) ↔ IsLightSolid M := by
  rw [isDerivedLightSolid_eq_homologyIn, homologyIn_singleFunctor_obj_iff]

/-- The derived light solid objects form a triangulated subcategory. -/
instance : (IsDerivedLightSolid (R := R)).IsTriangulated := by
  rw [isDerivedLightSolid_eq_homologyIn]
  infer_instance

/-- The derived light solid objects are stable under retracts. With
`CategoryTheory.ObjectProperty.IsTriangulated`, this says that they form a thick subcategory. -/
instance : (IsDerivedLightSolid (R := R)).IsStableUnderRetracts := by
  rw [isDerivedLightSolid_eq_homologyIn]
  infer_instance

end TauCeti
