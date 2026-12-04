/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Absolute

/-!
# Absolute FOP schemes

Transporting the relative FOP schemes over `ULift ℤ` along the absolute Zariski site
(`TauCeti.CommAlgCat.zariskiTopologyAbsolute`, `TauCeti.CommAlgCat.sheafEquivalenceAbsolute`)
gives the absolute FOP schemes. No locally ringed space or terminal scheme is involved.

## Main definitions

* `TauCeti.FunctorOfPoints.IsLocallyRepresentableAbsolute`: a Zariski sheaf on
  `CommRingCat.{u}ᵒᵖ` whose transport to `ULift ℤ`-algebras is a FOP scheme.
* `TauCeti.FunctorOfPoints.LocallyRepresentableAbsolute`: the category of absolute FOP schemes.
* `TauCeti.FunctorOfPoints.locallyRepresentableEquivalenceAbsolute`: FOP schemes over `ULift ℤ`
  are equivalent to absolute FOP schemes.
-/

public section

open CategoryTheory Opposite

universe u


namespace TauCeti.FunctorOfPoints

open TauCeti.CommAlgCat

/-- A Zariski sheaf on `CommRingCat.{u}ᵒᵖ` is an absolute FOP scheme when its transport to
`ULift ℤ`-algebras is a FOP scheme. -/
def IsLocallyRepresentableAbsolute : ObjectProperty (Sheaf zariskiTopologyAbsolute.{u} (Type u)) :=
  ObjectProperty.inverseImage
    (fun F : Sheaf (zariskiTopology (ULift.{u} ℤ)) (Type u) ↦ IsLocallyRepresentable F.obj)
    sheafEquivalenceAbsolute.inverse

/-- An absolute Zariski sheaf is a FOP scheme when its precomposition with
`CommAlgCat (ULift ℤ) ≌ CommRingCat` is a FOP scheme over `ULift ℤ`. -/
lemma isLocallyRepresentableAbsolute_iff (F : Sheaf zariskiTopologyAbsolute.{u} (Type u)) :
    IsLocallyRepresentableAbsolute F ↔
      IsLocallyRepresentable (intEquivalence.op.functor.op ⋙ F.obj) := by
  rw [← sheafEquivalenceAbsolute_inverse_obj_obj]
  rfl

/-- The category of absolute FOP schemes. -/
abbrev LocallyRepresentableAbsolute :=
  ObjectProperty.FullSubcategory IsLocallyRepresentableAbsolute.{u}

instance : IsLocallyRepresentableAbsolute.{u}.IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.inverseImage _ _).IsClosedUnderIsomorphisms

/-- FOP schemes over `ULift ℤ` are equivalent to absolute FOP schemes. -/
noncomputable def locallyRepresentableEquivalenceAbsolute :
    LocallyRepresentable (ULift.{u} ℤ) ≌ LocallyRepresentableAbsolute.{u} :=
  sheafEquivalenceAbsolute.congrFullSubcategory <| by
    ext F
    exact (ObjectProperty.prop_iff_of_iso
      (fun F : Sheaf (zariskiTopology (ULift.{u} ℤ)) (Type u) ↦ IsLocallyRepresentable F.obj)
      (sheafEquivalenceAbsolute.unitIso.app F)).symm

/-- The transport of a FOP scheme over `ULift ℤ` has the transported underlying sheaf. -/
@[simp]
lemma locallyRepresentableEquivalenceAbsolute_functor_obj_obj
    (X : LocallyRepresentable (ULift.{u} ℤ)) :
    (locallyRepresentableEquivalenceAbsolute.functor.obj X).obj =
      sheafEquivalenceAbsolute.functor.obj X.obj :=
  (rfl)

/-- The transport of an absolute FOP scheme to `ULift ℤ` has the transported underlying sheaf. -/
@[simp]
lemma locallyRepresentableEquivalenceAbsolute_inverse_obj_obj
    (X : LocallyRepresentableAbsolute.{u}) :
    (locallyRepresentableEquivalenceAbsolute.inverse.obj X).obj =
      sheafEquivalenceAbsolute.inverse.obj X.obj :=
  (rfl)

end TauCeti.FunctorOfPoints
