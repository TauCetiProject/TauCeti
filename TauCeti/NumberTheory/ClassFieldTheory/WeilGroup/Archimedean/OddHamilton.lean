/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Finite
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.EvenDescent

/-!
# Hamilton modules from odd actions of the real Weil group

For odd `n`, the generator `j` acts on a semilinear representation of weight `n` by a
conjugate-linear map with square minus the identity. Together with the complex scalars it
makes the space a left module over the Hamilton quaternions.

* `WeightRep.toQuaternionicSpaceFunctor` evaluates an action at `j`. It is an equivalence
  with quaternionic spaces of any dimension.
* `WeightRep.oddHamiltonEquivalence` is the equivalence with left Hamilton modules. The
  identification `WeightRep.toHamilton` of vectors describes it on objects, by
  `WeightRep.smul_toHamilton`, and on maps, by `WeightRep.oddHamiltonFunctor_map_toHamilton`.
* `WeightRep.fgOddHamiltonEquivalence` restricts it to finite-dimensional spaces and
  finitely generated modules.

The case of even weight is `WeightRep.evenDescent`.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, arXiv:2205.06510.
* R. Kottwitz, *B(G) for all local and global fields*, §10.5, for the real place.
* The Hamilton action is `TauCeti.QuaternionicSpace.toHamiltonFunctor`.
-/

public noncomputable section

open CategoryTheory Quaternion

universe u

namespace TauCeti.ClassFieldTheory.WeilGroupReal.WeightRep

variable {n : ℤ} (hn : Odd n)

/-- For odd weight, the action of `j` is a quaternionic structure on the original space. -/
-- The carrier must reduce to X.space in the formula for the operator.
abbrev toQuaternionicSpace (X : WeightRep.{u} n) (h : Odd n) : QuaternionicSpace.{u} where
  space := X.space
  j := (weightActionEquiv X.space n X.action).val
  j_sq x := by
    simpa only [h.neg_one_zpow, Complex.ofReal_neg, Complex.ofReal_one] using
      (weightActionEquiv X.space n X.action).property x

/-- The quaternionic structure on the associated space is the action of the generator. -/
-- Not a simp lemma, because simp proves it from weightActionEquiv_apply.
theorem toQuaternionicSpace_j (X : WeightRep.{u} n) (x : X.space) :
    (X.toQuaternionicSpace hn).j x = X.action.val j x :=
  weightActionEquiv_apply X.action x

/-- Evaluation at `j` in odd weight preserves the complex space and the linear maps. -/
-- The value formulas need the chosen underlying space.
abbrev toQuaternionicSpaceFunctor (hn : Odd n) : WeightRep.{u} n ⥤ QuaternionicSpace.{u} where
  obj X := X.toQuaternionicSpace hn
  map {X Y} f := ConjLinearSpace.homMk (X := X.toQuaternionicSpace hn)
    (Y := Y.toQuaternionicSpace hn) (ModuleCat.ofHom f.hom.hom) fun x ↦ by
      simpa only [weightActionEquiv_apply] using! f.hom.comm j x
  map_id X := ConjLinearSpace.hom_ext (by
    rw [ConjLinearSpace.hom_homMk, ConjLinearSpace.hom_id, id_hom_hom]
    exact ModuleCat.ofHom_id)
  map_comp f g := ConjLinearSpace.hom_ext (by
    rw [ConjLinearSpace.hom_comp, ConjLinearSpace.hom_homMk, ConjLinearSpace.hom_homMk,
      ConjLinearSpace.hom_homMk, comp_hom_hom]
    exact ModuleCat.ofHom_comp f.hom.hom g.hom.hom)

/-- The functor for odd weight preserves the underlying linear map. -/
-- Not a simp lemma, because simp proves it from ConjLinearSpace.hom_homMk.
theorem hom_toQuaternionicSpaceFunctor_map {X Y : WeightRep.{u} n} (f : X ⟶ Y) :
    ConjLinearSpace.hom ((toQuaternionicSpaceFunctor hn).map f) = ModuleCat.ofHom f.hom.hom :=
  ConjLinearSpace.hom_homMk _ _

/-- In odd weight every quaternionic structure extends, and its intertwiners are equivariant. -/
instance : (toQuaternionicSpaceFunctor.{u} hn).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h ↦ InducedCategory.hom_ext (EquivariantModuleCat.hom_ext (by
    have h' := congrArg ConjLinearSpace.hom h
    rw [hom_toQuaternionicSpaceFunctor_map, hom_toQuaternionicSpaceFunctor_map] at h'
    exact congrArg ModuleCat.Hom.hom h'))⟩
  full := ⟨fun {X Y} f ↦ ⟨InducedCategory.homMk (F := toEquivariant (n := n))
    (EquivariantModuleCat.homMk (ConjLinearSpace.hom f).hom
      ((X.action.equivariant_iff_map_j Y.action _).mpr fun x ↦ by
        simpa only [weightActionEquiv_apply] using! ConjLinearSpace.comm f x)),
    ConjLinearSpace.hom_ext (hom_toQuaternionicSpaceFunctor_map hn _)⟩⟩
  essSurj := ⟨fun V ↦ by
    let J : { J : V.space →ₗ⋆[ℂ] V.space // ∀ x, J (J x) = (-1 : ℂ) ^ n • x } :=
      ⟨V.j, fun x ↦ by simp [hn.neg_one_zpow]⟩
    let X : WeightRep n := ⟨V.space, (weightActionEquiv V.space n).symm J⟩
    refine ⟨X, ⟨ConjLinearSpace.isoMk (X := X.toQuaternionicSpace hn) (Iso.refl V.space) ?_⟩⟩
    intro x
    exact (toQuaternionicSpace_j hn X x).trans (weightActionEquiv_symm_j J x)⟩

/-- The left Hamilton module of a semilinear representation of odd weight. Complex scalars
act as before and the second quaternion generator acts as `j`. -/
def oddHamiltonFunctor (hn : Odd n) : WeightRep.{u} n ⥤ ModuleCat.{u} ℍ :=
  toQuaternionicSpaceFunctor hn ⋙ QuaternionicSpace.toHamiltonFunctor

/-- The functor evaluates at `j` and then extends the operator to a Hamilton action. -/
theorem oddHamiltonFunctor_def :
    oddHamiltonFunctor.{u} hn =
      toQuaternionicSpaceFunctor hn ⋙ QuaternionicSpace.toHamiltonFunctor := (rfl)

/-- Identify the vectors of an odd representation with those of its Hamilton module. -/
def toHamilton (X : WeightRep.{u} n) (hn : Odd n) :
    X.space ≃+ (oddHamiltonFunctor hn).obj X :=
  (X.toQuaternionicSpace hn).toHamilton

/-- A quaternion `a + b * j` with complex `a` and `b` acts by `x ↦ a • x + b • (j x)`. -/
theorem smul_toHamilton (X : WeightRep.{u} n) (q : ℍ) (x : X.space) :
    q • X.toHamilton hn x =
      X.toHamilton hn ((⟨q.re, q.imI⟩ : ℂ) • x + (⟨q.imJ, q.imK⟩ : ℂ) • X.action.val j x) := by
  have h := (X.toQuaternionicSpace hn).smul_toHamilton q x
  rw [toQuaternionicSpace_j] at h
  exact h

/-- An equivariant map and the associated Hamilton-linear map have the same values. -/
@[simp] theorem oddHamiltonFunctor_map_toHamilton {X Y : WeightRep.{u} n} (f : X ⟶ Y)
    (x : X.space) :
    (oddHamiltonFunctor hn).map f (X.toHamilton hn x) = Y.toHamilton hn (f.hom.hom x) := by
  have h := QuaternionicSpace.toHamiltonFunctor_map_toHamilton
    ((toQuaternionicSpaceFunctor hn).map f) x
  rw [hom_toQuaternionicSpaceFunctor_map] at h
  exact h

/-- The Hamilton module of a representation of odd weight determines the representation. -/
instance : (oddHamiltonFunctor.{u} hn).IsEquivalence :=
  inferInstanceAs
    (toQuaternionicSpaceFunctor hn ⋙ QuaternionicSpace.toHamiltonFunctor).IsEquivalence

/-- In odd weight, semilinear representations of any dimension are left Hamilton modules. -/
def oddHamiltonEquivalence (hn : Odd n) : WeightRep.{u} n ≌ ModuleCat.{u} ℍ :=
  (oddHamiltonFunctor hn).asEquivalence

/-- The forward functor of the equivalence is the Hamilton module of the action. -/
@[simp] theorem oddHamiltonEquivalence_functor :
    (oddHamiltonEquivalence.{u} hn).functor = oddHamiltonFunctor hn := (rfl)

/-- The Hamilton module is finitely generated exactly when the space is finite-dimensional. -/
@[simp] theorem finite_oddHamiltonFunctor_obj_iff (X : WeightRep.{u} n) :
    Module.Finite ℍ ((oddHamiltonFunctor hn).obj X) ↔ Module.Finite ℂ X.space :=
  (X.toQuaternionicSpace hn).finite_toHamiltonModule_iff

/-- The finitely generated Hamilton modules pull back to the finite-dimensional actions. -/
-- Keep this for explicit restriction. Simp already rewrites oddHamiltonEquivalence.functor.
theorem isFG_inverseImage_oddHamiltonEquivalence :
    (ModuleCat.isFG ℍ).inverseImage (oddHamiltonEquivalence.{u} hn).functor = isFG n := by
  ext X
  rw [ObjectProperty.prop_inverseImage_iff, oddHamiltonEquivalence_functor,
    ModuleCat.isFG_iff, isFG_iff, finite_oddHamiltonFunctor_obj_iff]

/-- In odd weight, semilinear representations on finite-dimensional complex spaces are
finitely generated left Hamilton modules. -/
def fgOddHamiltonEquivalence (hn : Odd n) :
    (isFG.{u} n).FullSubcategory ≌ FGModuleCat.{u} ℍ :=
  (oddHamiltonEquivalence hn).congrFullSubcategory (isFG_inverseImage_oddHamiltonEquivalence hn)

/-- The equivalence, including its unit and counit, is the full subcategory restriction. -/
theorem fgOddHamiltonEquivalence_def :
    fgOddHamiltonEquivalence.{u} hn =
      (oddHamiltonEquivalence hn).congrFullSubcategory
        (isFG_inverseImage_oddHamiltonEquivalence hn) := (rfl)

/-- Forgetting finiteness after the forward functor gives the Hamilton module of the action,
on objects and on maps. -/
@[simp] theorem fgOddHamiltonEquivalence_functor_comp_ι :
    (fgOddHamiltonEquivalence.{u} hn).functor ⋙ (ModuleCat.isFG ℍ).ι =
      (isFG n).ι ⋙ oddHamiltonFunctor hn := (rfl)

/-- Forgetting finiteness after the inverse functor gives the unrestricted inverse,
on objects and on maps. -/
@[simp] theorem fgOddHamiltonEquivalence_inverse_comp_ι :
    (fgOddHamiltonEquivalence.{u} hn).inverse ⋙ (isFG n).ι =
      (ModuleCat.isFG ℍ).ι ⋙ (oddHamiltonEquivalence hn).inverse := (rfl)

end TauCeti.ClassFieldTheory.WeilGroupReal.WeightRep
