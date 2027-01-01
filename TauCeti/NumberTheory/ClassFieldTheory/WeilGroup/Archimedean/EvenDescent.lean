/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
public import TauCeti.Algebra.Category.StarModuleCat.FiniteDescent
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Semilinear

/-!
# Real descent for pure actions of the real Weil group

`WeightRep n` bundles weight `n` actions on complex vector spaces of any dimension.
`WeightRep.toEquivariant` induces the category of equivariant maps for either parity.
Open `WeightRep` for the scalar action through the Galois quotient.
For even `n`, `WeightRep.toStarModuleFunctor` is an equivalence with complex spaces
with conjugation. It sends an action to `WeightRep.toStarModule` by evaluating at `j`.
On the finite-dimensional objects selected by `WeightRep.isFG`, the equivalence
`WeightRep.evenDescent` takes fixed vectors and restricts equivariant maps to them.
By `WeightRep.nonempty_iso_iff_rank_eq_of_even`, two actions of the same even weight are isomorphic
exactly when their complex dimensions agree.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, arXiv:2205.06510.
* The category uses `CategoryTheory.InducedCategory` and `TauCeti.EquivariantModuleCat`.
* The real form construction is `TauCeti.finiteComplexDescent`.
-/

public noncomputable section

open CategoryTheory

universe u

namespace TauCeti.ClassFieldTheory.WeilGroupReal

/-- Semilinear representations of the real Weil group of weight `n`. -/
structure WeightRep (n : ℤ) where
  /-- The underlying complex vector space. -/
  space : ModuleCat.{u} ℂ
  /-- The action restricts on complex units to the power character of exponent `n`. -/
  action : WeightAction space n

namespace WeightRep

variable {n : ℤ}

/-- The scalar action for the induced category factors through the Galois group. -/
scoped instance : MulSemiringAction WeilGroupReal ℂ :=
  MulSemiringAction.compHom ℂ toGalois.toMonoidHom

/-- The scoped action on a complex scalar is its image under the Galois automorphism. -/
@[simp] theorem smul_complex (w : WeilGroupReal) (z : ℂ) : w • z = toGalois w z := (rfl)

/-- The scoped action on the complex scalars is by real-linear maps. -/
scoped instance : SMulCommClass WeilGroupReal ℝ ℂ :=
  SMul.comp.smulCommClass toGalois.toMonoidHom

/-- View the given action as an equivariant module with its original carrier. -/
-- The carrier and action must reduce to those of X for the equivariance criterion.
abbrev toEquivariant (X : WeightRep.{u} n) : EquivariantModuleCat.{u} ℂ WeilGroupReal :=
  letI := DistribMulAction.compHom X.space X.action.val
  letI : SMulDistribClass WeilGroupReal ℂ X.space := ⟨X.action.property.2⟩
  EquivariantModuleCat.of ℂ WeilGroupReal X.space

/-- The induced action is the supplied weight action. -/
@[simp] theorem toEquivariant_smul (X : WeightRep.{u} n) (w : WeilGroupReal)
    (x : X.toEquivariant) :
    letI := X.toEquivariant.isDistribMulAction
    w • x = X.action.val w x := (rfl)

/-- Morphisms of pure actions are equivariant complex-linear maps. -/
instance : Category.{u} (WeightRep.{u} n) :=
  inferInstanceAs (Category (InducedCategory _ (toEquivariant (n := n))))

/-- The underlying map of the identity is the identity linear map. -/
@[simp] theorem id_hom_hom (X : WeightRep.{u} n) :
    (𝟙 X : X ⟶ X).hom.hom = LinearMap.id :=
  EquivariantModuleCat.id_hom X.toEquivariant

/-- The underlying linear map of a composite is the composite of the underlying maps. -/
@[simp] theorem comp_hom_hom {X Y Z : WeightRep.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.hom = g.hom.hom ∘ₗ f.hom.hom :=
  EquivariantModuleCat.comp_hom f.hom g.hom

/-- Pure actions on finite-dimensional complex vector spaces, for either parity. -/
def isFG (n : ℤ) : ObjectProperty (WeightRep.{u} n) :=
  (ModuleCat.isFG ℂ).inverseImage
    (inducedFunctor (toEquivariant (n := n)) ⋙ EquivariantModuleCat.forget ℂ WeilGroupReal)

/-- Finiteness concerns the underlying complex vector space. -/
@[simp] theorem isFG_iff (X : WeightRep.{u} n) :
    isFG n X ↔ Module.Finite ℂ X.space := ModuleCat.isFG_iff X.space

/-- Isomorphisms preserve finite dimension in any weight. -/
instance (n : ℤ) : (isFG.{u} n).IsClosedUnderIsomorphisms := by
  unfold isFG
  infer_instance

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
  { toModuleCat := X.space
    starAddMonoid := s
    starModule := @StarModule.mk ℂ X.space _ s.toStar _ (fun z x ↦ by
      have hsm := X.action.property.2 j z x
      rw [toGalois_j] at hsm
      exact hsm) }

/-- Conjugation on the associated star module is the action of the generator. -/
@[simp] theorem star_toStarModule (X : WeightRep.{u} n) (x : X.space) :
    @star (X.toStarModule hn) (X.toStarModule hn).starAddMonoid.toStar x = X.action.val j x :=
  (rfl)

/-- The conjugation for even weight preserves the original complex space. -/
@[simp] theorem toStarModule_toModuleCat (X : WeightRep.{u} n) :
    (X.toStarModule hn).toModuleCat = X.space := (rfl)

/-- Evaluation at `j` in even weight preserves the complex space and the linear maps. -/
-- The fixed-vector formula needs the chosen underlying space.
abbrev toStarModuleFunctor (hn : Even n) : WeightRep.{u} n ⥤ StarModuleCat.{u} ℂ where
  obj X := X.toStarModule hn
  map f := StarModuleCat.ofHom f.hom.hom (f.hom.comm j)

/-- In even weight the functor equips each space with the action of `j` as conjugation. -/
@[simp] theorem toStarModuleFunctor_obj (X : WeightRep.{u} n) :
    (toStarModuleFunctor hn).obj X = X.toStarModule hn := (rfl)

/-- The functor for even weight preserves the underlying linear map. -/
@[simp] theorem toStarModuleFunctor_map_hom {X Y : WeightRep.{u} n} (f : X ⟶ Y) :
    ((toStarModuleFunctor hn).map f).hom = f.hom.hom := (rfl)

/-- In even weight every conjugation extends, and its intertwiners are equivariant. -/
instance : (toStarModuleFunctor.{u} hn).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h ↦
    InducedCategory.hom_ext (EquivariantModuleCat.hom_ext (congrArg (fun f ↦ f.hom) h))⟩
  full := ⟨fun {X Y} f ↦ ⟨InducedCategory.homMk (F := toEquivariant (n := n))
    (EquivariantModuleCat.homMk f.hom
      ((X.action.equivariant_iff_map_j Y.action _).mpr f.map_star')),
    StarModuleCat.hom_ext (toStarModuleFunctor_map_hom hn _)⟩⟩
  essSurj := ⟨fun V ↦ by
    let J : { J : V →ₗ⋆[ℂ] V // ∀ x, J (J x) = (-1 : ℂ) ^ n • x } :=
      ⟨(starLinearEquiv ℂ (A := V)).toLinearMap, fun x ↦ by simp [hn.neg_one_zpow]⟩
    let X : WeightRep n := ⟨V.toModuleCat, (weightActionEquiv V n).symm J⟩
    refine ⟨X, ⟨StarModuleCat.isoMk (LinearEquiv.refl ℂ V) ?_⟩⟩
    intro x
    exact weightActionEquiv_symm_j J x⟩

/-- Two actions of the same even weight are isomorphic exactly when their underlying complex
spaces have the same dimension, which can be infinite. -/
theorem nonempty_iso_iff_rank_eq_of_even (hn : Even n) (X Y : WeightRep.{u} n) :
    Nonempty (X ≅ Y) ↔ Module.rank ℂ X.space = Module.rank ℂ Y.space := by
  let F := toStarModuleFunctor.{u} hn ⋙ realPointsFunctor
  rw [← rank_realPointsFunctor_obj (X.toStarModule hn),
    ← rank_realPointsFunctor_obj (Y.toStarModule hn), ← Module.nonempty_linearEquiv_iff_rank_eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨(F.mapIso e).toLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨F.preimageIso e.toModuleIso⟩⟩

/-- For even weight, evaluation at `j` preserves and reflects finite dimension. -/
@[simp] theorem isFG_inverseImage_toStarModuleFunctor :
    ((ModuleCat.isFG ℂ).inverseImage (forget₂ (StarModuleCat ℂ) (ModuleCat ℂ))).inverseImage
      (toStarModuleFunctor.{u} hn) = isFG n := (rfl)

/-- In even weight, taking `j`-fixed vectors is an equivalence on finite-dimensional spaces. -/
def evenDescent (hn : Even n) : (isFG.{u} n).FullSubcategory ≌ FGModuleCat.{u} ℝ :=
  ((toStarModuleFunctor hn).asEquivalence.congrFullSubcategory
    (isFG_inverseImage_toStarModuleFunctor hn)).trans finiteComplexDescent

/-- The full equivalence, including unit and counit, comes from restriction and descent. -/
-- Use this expansion explicitly. The forward functor has its own simplification rule.
theorem evenDescent_def :
    evenDescent.{u} hn =
      ((toStarModuleFunctor hn).asEquivalence.congrFullSubcategory
        (isFG_inverseImage_toStarModuleFunctor hn)).trans finiteComplexDescent := (rfl)

/-- Forgetting finiteness after descent gives the real points of the conjugation. -/
@[simp] theorem evenDescent_functor :
    (evenDescent.{u} hn).functor ⋙ (ModuleCat.isFG ℝ).ι =
      (isFG n).ι ⋙ toStarModuleFunctor hn ⋙ realPointsFunctor := (rfl)

end WeightRep

end TauCeti.ClassFieldTheory.WeilGroupReal
