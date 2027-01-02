/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Finite
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.EvenDescent

/-!
# Quaternionic structures on pure actions of odd weight

For odd `n`, the generator `j` of the real Weil group acts on a representation of weight `n`
by a conjugate-linear operator whose square is minus the identity, that is, by a quaternionic
structure. Conversely, by `weightActionEquiv`, every quaternionic structure extends to a unique
action of weight `n`.

`WeightRep.quaternionicSpaceEquivalence` packages both constructions as an equivalence between
`WeightRep n` and `TauCeti.QuaternionicSpace`. Its functors `WeightRep.toQuaternionicSpaceFunctor`
and `WeightRep.ofQuaternionicSpaceFunctor` keep the complex space and the underlying linear maps.
Composing with
`TauCeti.QuaternionicSpace.moduleEquivalence` gives `WeightRep.hamiltonModuleEquivalence`:
in odd weight a representation is the same as a left module over the Hamilton quaternions,
on which `j` acts by the second quaternion generator. On finite-dimensional objects,
`WeightRep.fgHamiltonModuleEquivalence` identifies them with finite Hamilton modules. This is the
odd counterpart of the real descent `WeightRep.evenDescent` in even weight.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §10.5, for the real place.
* S. Iakovenko, *Representations of the Kottwitz gerbes*, arXiv:2205.06510.
* The Hamilton module correspondence is `TauCeti.QuaternionicSpace.moduleEquivalence` and its
  finite form `TauCeti.QuaternionicSpace.fgModuleEquivalence`.
-/

public noncomputable section

open CategoryTheory Quaternion

universe u

namespace TauCeti.ClassFieldTheory.WeilGroupReal

namespace WeightRep

variable {n : ℤ}

/-- For odd weight, the action of `j` is a quaternionic structure on the original space. -/
-- The carrier and operator must reduce to those of X for the equivariance criterion.
abbrev toQuaternionicSpace (X : WeightRep.{u} n) (hn : Odd n) : QuaternionicSpace.{u} where
  space := X.space
  j :=
    { toFun := X.action.val j
      map_add' := map_add _
      map_smul' := fun c x ↦ by
        have h := X.action.property.2 j c x
        rw [toGalois_j] at h
        exact h }
  j_sq x := by
    have h := (weightActionEquiv X.space n X.action).property x
    rw [weightActionEquiv_apply, weightActionEquiv_apply, hn.neg_one_zpow] at h
    rw [LinearMap.coe_mk, AddHom.coe_mk, h, Complex.ofReal_neg, Complex.ofReal_one]

/-- The quaternionic structure of an odd weight action keeps the complex space. -/
@[simp] theorem toQuaternionicSpace_space (X : WeightRep.{u} n) (hn : Odd n) :
    (X.toQuaternionicSpace hn).space = X.space := (rfl)

/-- The quaternionic operator of an odd weight action is the action of `j`. -/
@[simp] theorem toQuaternionicSpace_j (X : WeightRep.{u} n) (hn : Odd n) (x : X.space) :
    (X.toQuaternionicSpace hn).j x = X.action.val j x := (rfl)

/-- The action of odd weight `n` extending a quaternionic structure: by `weightActionEquiv` it is
the unique one acting at `j` by the operator. -/
-- The carrier must reduce to Y.space in the formula for the action.
abbrev ofQuaternionicSpace (Y : QuaternionicSpace.{u}) (hn : Odd n) : WeightRep.{u} n where
  space := Y.space
  action := (weightActionEquiv Y.space n).symm
    ⟨Y.j, fun x ↦ by rw [Y.j_sq, hn.neg_one_zpow, Complex.ofReal_neg, Complex.ofReal_one]⟩

/-- The action extending a quaternionic structure keeps the complex space. -/
@[simp] theorem ofQuaternionicSpace_space (Y : QuaternionicSpace.{u}) (hn : Odd n) :
    (ofQuaternionicSpace Y hn).space = Y.space := (rfl)

/-- In odd weight, evaluation at `j` keeps the complex space and the linear maps. -/
-- An abbreviation lets statements about its maps see the carriers of its objects.
abbrev toQuaternionicSpaceFunctor (hn : Odd n) : WeightRep.{u} n ⥤ QuaternionicSpace.{u} where
  obj X := X.toQuaternionicSpace hn
  map f := ConjLinearSpace.homMk (ModuleCat.ofHom f.hom.hom) (f.hom.comm j)

/-- In odd weight, extending a quaternionic structure keeps the complex space and the
linear maps. -/
-- An abbreviation lets statements about its maps see the carriers of its objects.
abbrev ofQuaternionicSpaceFunctor (hn : Odd n) : QuaternionicSpace.{u} ⥤ WeightRep.{u} n where
  obj Y := ofQuaternionicSpace Y hn
  map {Y Y'} f := InducedCategory.homMk (EquivariantModuleCat.homMk (ConjLinearSpace.hom f).hom
    (((ofQuaternionicSpace Y hn).action.equivariant_iff_map_j
      (ofQuaternionicSpace Y' hn).action _).mpr fun x ↦ by
        rw [weightActionEquiv_symm_j, weightActionEquiv_symm_j]
        exact ConjLinearSpace.comm f x))

/-- In odd weight, the identity of the space intertwines an action with the extension of its
quaternionic structure. -/
private def unitIsoApp (hn : Odd n) (X : WeightRep.{u} n) :
    X ≅ ofQuaternionicSpace (X.toQuaternionicSpace hn) hn :=
  have h := (X.action.equivariant_iff_map_j
    (ofQuaternionicSpace (X.toQuaternionicSpace hn) hn).action LinearMap.id).mpr
      fun x ↦ (weightActionEquiv_symm_j (n := n) ⟨(X.toQuaternionicSpace hn).j, _⟩ x).symm
  { hom := InducedCategory.homMk (EquivariantModuleCat.homMk LinearMap.id fun g x ↦ h g x)
    inv := InducedCategory.homMk
      (EquivariantModuleCat.homMk LinearMap.id fun g x ↦ (h g x).symm)
    hom_inv_id := InducedCategory.hom_ext (EquivariantModuleCat.hom_ext rfl)
    inv_hom_id := InducedCategory.hom_ext (EquivariantModuleCat.hom_ext rfl) }

/-- The identity of the space compares the quaternionic structure of an extended action with
the original one. -/
private def counitIsoApp (hn : Odd n) (Y : QuaternionicSpace.{u}) :
    (ofQuaternionicSpace Y hn).toQuaternionicSpace hn ≅ Y :=
  ConjLinearSpace.isoMk (Iso.refl Y.space) fun x ↦ weightActionEquiv_symm_j _ x

/-- In odd weight, evaluation at `j` is an equivalence between pure actions and complex spaces
with a quaternionic structure. Both functors keep the complex space and the underlying linear
maps. -/
def quaternionicSpaceEquivalence (hn : Odd n) : WeightRep.{u} n ≌ QuaternionicSpace.{u} where
  functor := toQuaternionicSpaceFunctor hn
  inverse := ofQuaternionicSpaceFunctor hn
  unitIso := NatIso.ofComponents (unitIsoApp hn) fun _ ↦
    InducedCategory.hom_ext (EquivariantModuleCat.hom_ext (LinearMap.ext fun _ ↦ by
      simp [unitIsoApp]))
  counitIso := NatIso.ofComponents (counitIsoApp hn) fun _ ↦ by
    ext x
    simp [counitIsoApp]
  functor_unitIso_comp _ := by
    ext x
    simp [unitIsoApp, counitIsoApp]

variable (hn : Odd n)

/-- The forward functor is evaluation at `j`. -/
@[simp] theorem quaternionicSpaceEquivalence_functor :
    (quaternionicSpaceEquivalence.{u} hn).functor = toQuaternionicSpaceFunctor hn := (rfl)

/-- The inverse functor extends a quaternionic structure to an action of weight `n`. -/
@[simp] theorem quaternionicSpaceEquivalence_inverse :
    (quaternionicSpaceEquivalence.{u} hn).inverse = ofQuaternionicSpaceFunctor hn := (rfl)

/-- In odd weight, left modules over the Hamilton quaternions are equivalent to pure actions
of the real Weil group: restrict the scalars to `ℂ` and let `j` act by the second quaternion
generator. -/
def hamiltonModuleEquivalence : ModuleCat.{u} ℍ ≌ WeightRep.{u} n :=
  QuaternionicSpace.moduleEquivalence.trans (quaternionicSpaceEquivalence hn).symm

/-- The full equivalence, including unit and counit, is the Hamilton module correspondence
followed by the inverse of evaluation at `j`. -/
-- Use this expansion explicitly. The forward functor has its own simplification rule.
theorem hamiltonModuleEquivalence_def :
    hamiltonModuleEquivalence.{u} hn =
      QuaternionicSpace.moduleEquivalence.trans (quaternionicSpaceEquivalence hn).symm := (rfl)

/-- The forward functor restricts scalars to `ℂ` and extends the action of the second
quaternion generator to an action of weight `n`. -/
@[simp] theorem hamiltonModuleEquivalence_functor :
    (hamiltonModuleEquivalence.{u} hn).functor =
      restrictHamilton ⋙ ofQuaternionicSpaceFunctor hn := by
  rw [hamiltonModuleEquivalence_def, Equivalence.trans_functor, Equivalence.symm_functor,
    QuaternionicSpace.moduleEquivalence_functor, quaternionicSpaceEquivalence_inverse]

/-- The finite quaternionic spaces are those whose extended action is finite-dimensional. -/
theorem isFG_inverseImage_quaternionicSpaceEquivalence_inverse :
    (isFG.{u} n).inverseImage (quaternionicSpaceEquivalence hn).inverse =
      ConjLinearSpace.isFG.{u} (-1) := by
  funext Y
  rw [quaternionicSpaceEquivalence_inverse]
  rw [ObjectProperty.prop_inverseImage_iff, isFG_iff, ConjLinearSpace.isFG_iff]

/-- In odd weight, finite left Hamilton modules are equivalent to pure actions of the real Weil
group on finite-dimensional complex vector spaces. -/
def fgHamiltonModuleEquivalence :
    FGModuleCat.{u} ℍ ≌ (isFG.{u} n).FullSubcategory :=
  QuaternionicSpace.fgModuleEquivalence.trans
    ((quaternionicSpaceEquivalence hn).symm.congrFullSubcategory
      (isFG_inverseImage_quaternionicSpaceEquivalence_inverse hn))

/-- The finite equivalence, including unit and counit, restricts the finite Hamilton module
correspondence and the inverse of evaluation at `j`. -/
-- Use this expansion explicitly. The forward functor has its own simplification rule.
theorem fgHamiltonModuleEquivalence_def :
    fgHamiltonModuleEquivalence.{u} hn =
      QuaternionicSpace.fgModuleEquivalence.trans
        ((quaternionicSpaceEquivalence hn).symm.congrFullSubcategory
          (isFG_inverseImage_quaternionicSpaceEquivalence_inverse hn)) := (rfl)

/-- Forgetting finiteness after the finite equivalence gives the unrestricted equivalence,
on objects and on maps. -/
@[simp] theorem fgHamiltonModuleEquivalence_functor_comp_ι :
    (fgHamiltonModuleEquivalence.{u} hn).functor ⋙ (isFG n).ι =
      (ModuleCat.isFG ℍ).ι ⋙ (hamiltonModuleEquivalence hn).functor := by
  rw [hamiltonModuleEquivalence_functor, ← Functor.assoc,
    ← QuaternionicSpace.fgModuleEquivalence_functor_comp_ι, Functor.assoc]
  -- The inclusion after the lift in congrFullSubcategory is the defining composite.
  rfl

end WeightRep

end TauCeti.ClassFieldTheory.WeilGroupReal
