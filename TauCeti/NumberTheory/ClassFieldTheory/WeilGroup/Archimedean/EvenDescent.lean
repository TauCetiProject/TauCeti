/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.StarModuleCat.FiniteDescent
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Semilinear

/-!
# Real descent for pure actions of the real Weil group

`WeightRep n` bundles weight `n` actions on finite-dimensional complex vector spaces.
For even `n`, `WeightRep.toStarModuleFunctor` takes the action of `j` as conjugation.
The equivalence `WeightRep.evenDescent` takes its fixed vectors and restricts each
equivariant map to them.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, arXiv:2205.06510.
* The real form construction is `TauCeti.finiteComplexDescent`.
-/

public noncomputable section

open CategoryTheory

universe u

namespace TauCeti.ClassFieldTheory.WeilGroupReal

/-- Finite-dimensional semilinear representations of the real Weil group of weight `n`. -/
structure WeightRep (n : ℤ) where
  /-- The underlying complex vector space. -/
  space : FGModuleCat.{u} ℂ
  /-- The action restricts on complex units to the power character of exponent `n`. -/
  action : WeightAction space n

namespace WeightRep

variable {n : ℤ}

/-- Morphisms of pure actions are equivariant complex-linear maps. -/
instance : Category.{u} (WeightRep.{u} n) where
  Hom X Y := { f : X.space →ₗ[ℂ] Y.space //
    ∀ (w : WeilGroupReal) (x : X.space), f (X.action.val w x) = Y.action.val w (f x) }
  id _ := ⟨LinearMap.id, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.val.comp f.val, fun w x ↦ by
    simp only [LinearMap.comp_apply, f.property, g.property]⟩
  id_comp _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  comp_id _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  assoc _ _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

variable (hn : Even n)

/-- For even weight, the action of `j` is a conjugation on the original space. -/
-- The carrier must reduce to X.space in the formula for the action of star.
abbrev toStarModule (X : WeightRep.{u} n) (h : Even n) : StarModuleCat.{u} ℂ :=
  let s : StarAddMonoid X.space := {
    star := X.action.val j
    star_involutive := fun x ↦ by
      simpa only [weightActionEquiv_apply, h.neg_one_zpow, one_smul] using
        (weightActionEquiv X.space n X.action).property x
    star_add := map_add _ }
  { toModuleCat := X.space.obj
    starAddMonoid := s
    starModule := @StarModule.mk ℂ X.space _ s.toStar _ (fun z x ↦ by
      have hsm := X.action.property.2 j z x
      rw [toGalois_j] at hsm
      exact hsm) }

/-- Conjugation on the associated star module is the action of the generator. -/
@[simp] theorem star_toStarModule (X : WeightRep.{u} n) (x : X.space) :
    @star (X.toStarModule hn) (X.toStarModule hn).starAddMonoid.toStar x = X.action.val j x :=
  (rfl)

/-- Evaluation at `j` in even weight preserves the complex space and the linear maps. -/
-- The formula on fixed vectors needs the chosen underlying space.
abbrev toStarModuleFunctor (hn : Even n) :
    WeightRep.{u} n ⥤ ((ModuleCat.isFG ℂ).inverseImage
      (forget₂ (StarModuleCat.{u} ℂ) (ModuleCat ℂ))).FullSubcategory where
  obj X := ⟨X.toStarModule hn, X.space.property⟩
  map f := ⟨⟨f.val, f.property j⟩⟩

/-- The functor to conjugations keeps the underlying linear map. -/
@[simp] theorem toStarModuleFunctor_map_hom {X Y : WeightRep.{u} n} (f : X ⟶ Y) :
    ((toStarModuleFunctor hn).map f).hom.hom = f.val := (rfl)

/-- Every finite conjugation extends in even weight, and its intertwiners are equivariant. -/
instance : (toStarModuleFunctor.{u} hn).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h ↦ Subtype.ext (congrArg (fun f ↦ f.hom.hom) h)⟩
  full := ⟨fun {X Y} f ↦ ⟨⟨f.hom.hom,
    (X.action.equivariant_iff_map_j Y.action _).mpr f.hom.map_star'⟩,
    ObjectProperty.hom_ext _ (StarModuleCat.hom_ext (toStarModuleFunctor_map_hom hn _))⟩⟩
  essSurj := ⟨fun V ↦ by
    let J : { J : V.obj →ₗ⋆[ℂ] V.obj // ∀ x, J (J x) = (-1 : ℂ) ^ n • x } :=
      ⟨(starLinearEquiv ℂ (A := V.obj)).toLinearMap, fun x ↦ by
        simp [hn.neg_one_zpow]⟩
    let X : WeightRep n := ⟨⟨V.obj.toModuleCat, V.property⟩, (weightActionEquiv V.obj n).symm J⟩
    refine ⟨X, ⟨ObjectProperty.isoMk _
      (StarModuleCat.isoMk (LinearEquiv.refl ℂ V.obj) ?_)⟩⟩
    intro x
    exact weightActionEquiv_symm_j J x⟩

/-- In even weight, taking `j`-fixed vectors is an equivalence with finite real spaces. -/
def evenDescent (hn : Even n) : WeightRep.{u} n ≌ FGModuleCat.{u} ℝ :=
  (toStarModuleFunctor hn).asEquivalence.trans finiteComplexDescent

/-- The forward functor takes real points of the associated conjugation. -/
@[simp] theorem evenDescent_functor :
    (evenDescent.{u} hn).functor = toStarModuleFunctor hn ⋙ finiteComplexDescent.functor := (rfl)

end WeightRep

end TauCeti.ClassFieldTheory.WeilGroupReal
