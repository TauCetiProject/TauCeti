/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.Cat.Terminal
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.MorphismProperty.Concrete
public import TauCeti.CategoryTheory.Functor.Retract
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration

/-!
# The canonical model structure on categories

This file constructs Rezk's canonical model structure on the category of small categories.
Weak equivalences are equivalences of categories, cofibrations are functors injective on
objects, and fibrations are isofibrations. The two factorizations are explicit induced-category
versions of Rezk's cylinder and path constructions.

## References

* Charles Rezk, *A model category for categories*, Proposition 2.1, Theorem 3.1 and Remark 3.2.
-/

public section

universe v v₁ v₂ u₁ u₂

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra

namespace CategoryTheory.Cat.CanonicalModel

/-- Equivalences of categories, regarded as a morphism property on `Cat`. -/
def equivalences : MorphismProperty Cat.{v, v} :=
  fun _ _ f ↦ f.toFunctor.IsEquivalence

/-- Functors injective on objects, regarded as a morphism property on `Cat`. -/
def injectiveOnObjects : MorphismProperty Cat.{v, v} :=
  (MorphismProperty.injective (Type v)).inverseImage Cat.objects

/-- Isofibrations, regarded as a morphism property on `Cat`. -/
def isofibrations : MorphismProperty Cat.{v, v} :=
  fun _ _ f ↦ f.toFunctor.IsIsofibration

/-- Membership in `equivalences` is precisely `Functor.IsEquivalence`. -/
theorem mem_equivalences_iff {C D : Cat.{v, v}} (f : C ⟶ D) :
    equivalences f ↔ f.toFunctor.IsEquivalence := Iff.rfl

/-- Membership in `injectiveOnObjects` is precisely injectivity of the object map. -/
theorem mem_injectiveOnObjects_iff {C D : Cat.{v, v}} (f : C ⟶ D) :
    injectiveOnObjects f ↔ Function.Injective f.toFunctor.obj := Iff.rfl

/-- Membership in `isofibrations` is precisely `Functor.IsIsofibration`. -/
theorem mem_isofibrations_iff {C D : Cat.{v, v}} (f : C ⟶ D) :
    isofibrations f ↔ f.toFunctor.IsIsofibration := Iff.rfl

/-- Equivalences of categories have the two-out-of-three property. -/
instance : equivalences.{v}.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    rw [mem_equivalences_iff, Cat.Hom.comp_toFunctor]
    rw [mem_equivalences_iff] at hf hg
    let _ : f.toFunctor.IsEquivalence := hf
    let _ : g.toFunctor.IsEquivalence := hg
    infer_instance
  of_postcomp f g hg hfg := by
    rw [mem_equivalences_iff] at hg ⊢
    rw [mem_equivalences_iff, Cat.Hom.comp_toFunctor] at hfg
    let _ : g.toFunctor.IsEquivalence := hg
    let _ : (f.toFunctor ⋙ g.toFunctor).IsEquivalence := hfg
    exact Functor.isEquivalence_of_comp_right f.toFunctor g.toFunctor
  of_precomp f g hf hfg := by
    rw [mem_equivalences_iff] at hf ⊢
    rw [mem_equivalences_iff, Cat.Hom.comp_toFunctor] at hfg
    let _ : f.toFunctor.IsEquivalence := hf
    let _ : (f.toFunctor ⋙ g.toFunctor).IsEquivalence := hfg
    exact Functor.isEquivalence_of_comp_left f.toFunctor g.toFunctor

/-- The object type of Rezk's cylinder category. -/
abbrev CylinderObjects {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (_F : C ⥤ D) := C ⊕ D

/-- The object map from the cylinder to its target. -/
def cylinderObjectMap {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) : CylinderObjects F → D
  | .inl c => F.obj c
  | .inr d => d

@[simp] private theorem cylinderObjectMap_inl {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) (c : C) :
    cylinderObjectMap F (.inl c) = F.obj c := (rfl)

@[simp] private theorem cylinderObjectMap_inr {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) (d : D) :
    cylinderObjectMap F (.inr d) = d := (rfl)

/-- Rezk's cylinder category, with homs induced from the target category. -/
abbrev Cylinder {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) :=
  InducedCategory D (cylinderObjectMap F)

/-- The fully faithful projection from the cylinder to the target. -/
def cylinderProjection {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) : Cylinder F ⥤ D :=
  inducedFunctor (cylinderObjectMap F)

/-- The inclusion of the source into Rezk's cylinder. -/
def cylinderInclusion {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) : C ⥤ Cylinder F where
  obj c := .inl c
  map f := InducedCategory.homMk (by simpa only [cylinderObjectMap] using F.map f)
  map_id X := by
    apply InducedCategory.hom_ext
    -- Expose the underlying hom of the induced category.
    change F.map (𝟙 X) = 𝟙 (F.obj X)
    exact F.map_id X
  map_comp f g := by
    apply InducedCategory.hom_ext
    -- Expose the underlying homs of the induced category.
    change F.map (f ≫ g) = F.map f ≫ F.map g
    exact F.map_comp f g

@[simp] theorem cylinderInclusion_obj {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) (c : C) :
    (cylinderInclusion F).obj c = .inl c := (rfl)

@[simp] private theorem cylinderInclusion_map {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    (cylinderInclusion F).map f = InducedCategory.homMk
      (show cylinderObjectMap F (.inl X) ⟶ cylinderObjectMap F (.inl Y) from F.map f) := by
  apply InducedCategory.hom_ext
  rfl

@[simp] theorem cylinderProjection_obj_inl {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) (c : C) :
    (cylinderProjection F).obj (.inl c) = F.obj c := (rfl)

@[simp] theorem cylinderProjection_obj_inr {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) (d : D) :
    (cylinderProjection F).obj (.inr d) = d := (rfl)

@[simp] private theorem cylinderProjection_map_hom {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) {X Y : Cylinder F} (f : X ⟶ Y) :
    (cylinderProjection F).map f = f.hom := rfl

/-- The cylinder inclusion followed by projection is the original functor. -/
theorem cylinderInclusion_comp_projection {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    cylinderInclusion F ⋙ cylinderProjection F = F := by
  unfold cylinderInclusion cylinderProjection inducedFunctor cylinderObjectMap
  rfl

/-- The cylinder inclusion is injective on objects. -/
theorem cylinderInclusion_obj_injective {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    Function.Injective (cylinderInclusion F).obj :=
  fun _ _ h ↦ Sum.inl.inj h

/-- The cylinder projection is surjective on objects. -/
theorem cylinderProjection_obj_surjective {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    Function.Surjective (cylinderProjection F).obj :=
  fun d ↦ ⟨.inr d, cylinderProjection_obj_inr F d⟩

/-- The cylinder projection is essentially surjective. -/
instance cylinderProjection_essSurj {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    (cylinderProjection F).EssSurj where
  mem_essImage d := ⟨.inr d, ⟨by
    simpa [cylinderProjection, cylinderObjectMap, inducedFunctor] using Iso.refl d⟩⟩

/-- The cylinder projection is full. -/
instance cylinderProjection_full {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    (cylinderProjection F).Full := by
  unfold cylinderProjection
  infer_instance

/-- The cylinder projection is faithful. -/
instance cylinderProjection_faithful {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    (cylinderProjection F).Faithful := by
  unfold cylinderProjection
  infer_instance

/-- The cylinder projection is an equivalence of categories. -/
instance cylinderProjection_isEquivalence {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    (cylinderProjection F).IsEquivalence where

/-- The cylinder projection is an isofibration. -/
instance cylinderProjection_isIsofibration {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    (cylinderProjection F).IsIsofibration :=
  Functor.IsIsofibration.of_obj_surjective _ (cylinderProjection_obj_surjective F)

/-- Rezk's factorization into an injective-on-objects functor and a surjective fully faithful
functor. -/
def cylinderFactorization {C D : Cat.{v, v}} (f : C ⟶ D) :
    MapFactorizationData injectiveOnObjects (isofibrations ⊓ equivalences) f where
  Z := Cat.of (Cylinder f.toFunctor)
  i := (cylinderInclusion f.toFunctor).toCatHom
  p := (cylinderProjection f.toFunctor).toCatHom
  fac := Cat.Hom.ext (by
    simpa only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor] using
      cylinderInclusion_comp_projection f.toFunctor)
  hi := (mem_injectiveOnObjects_iff _).2 (cylinderInclusion_obj_injective f.toFunctor)
  hp := ⟨(mem_isofibrations_iff _).2 (by
      simpa only [Functor.toCatHom_toFunctor] using
        (cylinderProjection_isIsofibration f.toFunctor)),
    (mem_equivalences_iff _).2 (by
      simpa only [Functor.toCatHom_toFunctor] using
        (cylinderProjection_isEquivalence f.toFunctor))⟩

/-- An object of Rezk's path category: an object of the source, an object of the target,
and an isomorphism between their images. -/
structure PathObject {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) where
  /-- The object of the source category. -/
  source : C
  /-- The object of the target category. -/
  target : D
  /-- The isomorphism from the image of `source` to `target`. -/
  iso : F.obj source ≅ target

/-- Rezk's path category, with homs induced from the source category. -/
abbrev Path {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) :=
  InducedCategory C (fun X : PathObject F ↦ X.source)

/-- The projection from Rezk's path category to the target. -/
def pathProjection {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) : Path F ⥤ D where
  obj X := X.target
  map {X Y} f := X.iso.inv ≫ F.map f.hom ≫ Y.iso.hom
  map_id X := by
    simp
  map_comp {X Y Z} f g := by
    simp [Category.assoc]

@[simp] theorem pathProjection_obj {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) (X : Path F) :
    (pathProjection F).obj X = X.target := (rfl)

@[simp] private theorem pathProjection_map {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) {X Y : Path F} (f : X ⟶ Y) :
    (pathProjection F).map f = X.iso.inv ≫ F.map f.hom ≫ Y.iso.hom := rfl

/-- The inclusion of the source into Rezk's path category. -/
def pathInclusion {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) : C ⥤ Path F where
  obj c := ⟨c, F.obj c, Iso.refl _⟩
  map f := InducedCategory.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem pathInclusion_obj {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) (c : C) :
    (pathInclusion F).obj c = ⟨c, F.obj c, Iso.refl _⟩ := (rfl)

@[simp] private theorem pathInclusion_map {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    (pathInclusion F).map f = InducedCategory.homMk f := rfl

/-- The path inclusion followed by projection is the original functor. -/
theorem pathInclusion_comp_projection {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    pathInclusion F ⋙ pathProjection F = F := by
  refine Functor.hext (F := pathInclusion F ⋙ pathProjection F) (G := F)
    (fun X ↦ rfl) ?_
  intro X Y f
  apply heq_of_eq
  -- Expose the underlying hom mapped by the path inclusion.
  change (Iso.refl (F.obj X)).inv ≫ F.map f ≫ (Iso.refl (F.obj Y)).hom = F.map f
  simp

/-- The path inclusion is injective on objects. -/
theorem pathInclusion_obj_injective {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    Function.Injective (pathInclusion F).obj :=
  fun _ _ h ↦ congrArg PathObject.source h

/-- The path inclusion is full. -/
instance pathInclusion_full {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    (pathInclusion F).Full where
  map_surjective f := ⟨f.hom, by apply InducedCategory.hom_ext; rfl⟩

/-- The path inclusion is faithful. -/
instance pathInclusion_faithful {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    (pathInclusion F).Faithful where
  map_injective h := congrArg InducedCategory.Hom.hom h

/-- The path inclusion is essentially surjective. -/
instance pathInclusion_essSurj {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    (pathInclusion F).EssSurj where
  mem_essImage X := ⟨X.source, ⟨InducedCategory.isoMk (Iso.refl X.source)⟩⟩

/-- The path inclusion is an equivalence of categories. -/
instance pathInclusion_isEquivalence {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    (pathInclusion F).IsEquivalence where

/-- The path projection is an isofibration. -/
instance pathProjection_isIsofibration {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) :
    (pathProjection F).IsIsofibration := by
  apply Functor.IsIsofibration.of_exists_iso_lift_dom
  intro X S e
  -- Expose the target object before composing the isomorphisms.
  change X.target ≅ S at e
  let Y : PathObject F := ⟨X.source, S, X.iso ≪≫ e⟩
  let φ : X ≅ Y := InducedCategory.isoMk (Iso.refl X.source)
  refine ⟨Y, φ, Functor.isHomLift_iff_map_eq.mpr ?_⟩
  -- Expose the underlying identity hom in the induced category.
  change X.iso.inv ≫ F.map (𝟙 X.source) ≫ (X.iso ≪≫ e).hom = e.hom
  rw [F.map_id, Iso.trans_hom]
  simp

/-- Rezk's factorization into a trivial cofibration and an isofibration. -/
def pathFactorization {C D : Cat.{v, v}} (f : C ⟶ D) :
    MapFactorizationData (injectiveOnObjects ⊓ equivalences) isofibrations f where
  Z := Cat.of (Path f.toFunctor)
  i := (pathInclusion f.toFunctor).toCatHom
  p := (pathProjection f.toFunctor).toCatHom
  fac := Cat.Hom.ext (by
    simpa only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor] using
      pathInclusion_comp_projection f.toFunctor)
  hi := ⟨(mem_injectiveOnObjects_iff _).2 (pathInclusion_obj_injective f.toFunctor),
    (mem_equivalences_iff _).2 (by
      simpa only [Functor.toCatHom_toFunctor] using
        (pathInclusion_isEquivalence f.toFunctor))⟩
  hp := (mem_isofibrations_iff _).2 (by
    simpa only [Functor.toCatHom_toFunctor] using
      (pathProjection_isIsofibration f.toFunctor))

/-- Rezk's cylinder factorization is functional as a factorization axiom witness. -/
instance : HasFactorization (injectiveOnObjects.{v}) (isofibrations ⊓ equivalences) where
  nonempty_mapFactorizationData f := ⟨cylinderFactorization f⟩

/-- Rezk's path factorization is functional as a factorization axiom witness. -/
instance : HasFactorization (injectiveOnObjects.{v} ⊓ equivalences) isofibrations where
  nonempty_mapFactorizationData f := ⟨pathFactorization f⟩

/-- Injectivity on objects is stable under retracts, by pullback along `Cat.objects`. -/
instance : injectiveOnObjects.{v}.IsStableUnderRetracts := by
  unfold injectiveOnObjects
  infer_instance

section TrivialFibrationLifting

noncomputable section

variable {A B X Y : Cat.{v, v}} (i : A ⟶ B) (p : X ⟶ Y) (U : A ⟶ X) (V : B ⟶ Y)

/-- A strict object lift, normalized on the image of `i`. -/
private noncomputable def liftObj (hpSurj : Function.Surjective p.toFunctor.obj) (b : B) : X := by
  classical
  exact if h : ∃ a, i.toFunctor.obj a = b then U.toFunctor.obj h.choose
    else (hpSurj (V.toFunctor.obj b)).choose

/-- The normalized object lift lies over the bottom functor. -/
private theorem liftObj_eq (hpSurj : Function.Surjective p.toFunctor.obj)
    (sq : CommSq U i p V) (b : B) :
    p.toFunctor.obj (liftObj i p U V hpSurj b) = V.toFunctor.obj b := by
  unfold liftObj
  split_ifs with h
  · have hw := congrArg (fun k : A ⟶ Y ↦ k.toFunctor.obj h.choose) sq.w
    simpa only [Cat.Hom.comp_obj, h.choose_spec] using hw
  · exact (hpSurj (V.toFunctor.obj b)).choose_spec

/-- On the image of an injective-on-objects functor, the normalized object lift agrees with
the top functor. -/
private theorem liftObj_inclusion (hpSurj : Function.Surjective p.toFunctor.obj)
    (hi : Function.Injective i.toFunctor.obj) (a : A) :
    liftObj i p U V hpSurj (i.toFunctor.obj a) = U.toFunctor.obj a := by
  unfold liftObj
  split_ifs with h
  · rw [hi h.choose_spec]
  · exact (h ⟨a, rfl⟩).elim

/-- Lift a bottom functor through a fully faithful functor along a strict object lift. -/
private noncomputable def trivialFibrationLift
    (hpSurj : Function.Surjective p.toFunctor.obj) (sq : CommSq U i p V)
    [p.toFunctor.Full] [p.toFunctor.Faithful] : B ⥤ X :=
  Functor.Faithful.div V.toFunctor p.toFunctor (liftObj i p U V hpSurj)
    (liftObj_eq i p U V hpSurj sq)
    (fun {b b'} f ↦ p.toFunctor.preimage
      (eqToHom (liftObj_eq i p U V hpSurj sq b) ≫ V.toFunctor.map f ≫
        eqToHom (liftObj_eq i p U V hpSurj sq b').symm))
    (by
      intro b b' f
      apply (conj_eqToHom_iff_heq _ _ (liftObj_eq i p U V hpSurj sq b)
        (liftObj_eq i p U V hpSurj sq b')).1
      exact p.toFunctor.map_preimage _)

/-- The lower triangle of the fully faithful lift commutes strictly. -/
private theorem trivialFibrationLift_comp
    (hpSurj : Function.Surjective p.toFunctor.obj) (sq : CommSq U i p V)
    [p.toFunctor.Full] [p.toFunctor.Faithful] :
    trivialFibrationLift i p U V hpSurj sq ⋙ p.toFunctor = V.toFunctor := by
  unfold trivialFibrationLift
  apply Functor.Faithful.div_comp

/-- A faithful functor reflects heterogeneous equality of morphisms when their endpoints are
known to be equal. -/
private theorem heq_of_map_heq_of_faithful {C D : Type v} [Category.{v} C] [Category.{v} D]
    (p : C ⥤ D) [p.Faithful] {a b a' b' : C} {f : a ⟶ b} {g : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (h : p.map f ≍ p.map g) : f ≍ g := by
  subst a'
  subst b'
  rw [heq_eq_eq] at h ⊢
  exact p.map_injective h

/-- The upper triangle of the normalized fully faithful lift commutes strictly. -/
private theorem trivialFibrationLift_inclusion_comp
    (hpSurj : Function.Surjective p.toFunctor.obj) (sq : CommSq U i p V)
    [p.toFunctor.Full] [p.toFunctor.Faithful]
    (hi : Function.Injective i.toFunctor.obj) :
    i.toFunctor ⋙ trivialFibrationLift i p U V hpSurj sq = U.toFunctor := by
  apply Functor.hext (fun a ↦ liftObj_inclusion i p U V hpSurj hi a)
  intro a a' f
  apply heq_of_map_heq_of_faithful p.toFunctor
    (liftObj_inclusion i p U V hpSurj hi a) (liftObj_inclusion i p U V hpSurj hi a')
  have hpEq : (i.toFunctor ⋙ trivialFibrationLift i p U V hpSurj sq) ⋙ p.toFunctor =
      U.toFunctor ⋙ p.toFunctor := by
    calc
      _ = i.toFunctor ⋙ (trivialFibrationLift i p U V hpSurj sq ⋙ p.toFunctor) := rfl
      _ = i.toFunctor ⋙ V.toFunctor := by rw [trivialFibrationLift_comp]
      _ = U.toFunctor ⋙ p.toFunctor := congrArg Cat.Hom.toFunctor sq.w.symm
  exact Functor.hcongr_hom hpEq f

end

end TrivialFibrationLifting

/-- An injective-on-objects functor has the left lifting property against an isofibration that
is also an equivalence. -/
theorem hasLiftingProperty_of_injectiveOnObjects_of_trivialFibration
    {A B X Y : Cat.{v, v}} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : injectiveOnObjects i) (hp : isofibrations ⊓ equivalences <| p) :
    HasLiftingProperty i p := by
  let hi' := (mem_injectiveOnObjects_iff i).1 hi
  let _ : p.toFunctor.IsIsofibration := (mem_isofibrations_iff p).1 hp.1
  let _ : p.toFunctor.IsEquivalence := (mem_equivalences_iff p).1 hp.2
  have hpSurj := Functor.IsIsofibration.obj_surjective p.toFunctor
  constructor
  intro U V sq
  exact CommSq.HasLift.mk'
    { l := (trivialFibrationLift i p U V hpSurj sq).toCatHom
      fac_left := Cat.Hom.ext (by
        simpa only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor] using
          trivialFibrationLift_inclusion_comp i p U V hpSurj sq hi')
      fac_right := Cat.Hom.ext (by
        simpa only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor] using
          trivialFibrationLift_comp i p U V hpSurj sq) }

/-- Equivalences of categories are stable under retracts. -/
instance : equivalences.{v}.IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg := by
    rw [mem_equivalences_iff] at hg ⊢
    let _ : g.toFunctor.IsEquivalence := hg
    exact
      { faithful := Functor.faithful_of_retract h
        full := Functor.full_of_retract h
        essSurj := Functor.essSurj_of_retract h }

/-- Isofibrations are stable under retracts. -/
instance : isofibrations.{v}.IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg := by
    rw [mem_isofibrations_iff] at hg ⊢
    let _ : g.toFunctor.IsIsofibration := hg
    exact Functor.IsIsofibration.of_retract h

section TrivialCofibrationLifting

noncomputable section

variable {A B : Cat.{v, v}} (i : A ⟶ B) [i.toFunctor.IsEquivalence]

/-- A quasi-inverse object, strictly normalized on the image of `i`. -/
private noncomputable def inverseObj (b : B) : A := by
  classical
  exact if h : ∃ a, i.toFunctor.obj a = b then h.choose else i.toFunctor.objPreimage b

/-- The counit isomorphism of the normalized quasi-inverse. -/
private noncomputable def inverseObjIso (b : B) : i.toFunctor.obj (inverseObj i b) ≅ b := by
  classical
  exact if h : ∃ a, i.toFunctor.obj a = b then eqToIso (by
      unfold inverseObj
      rw [dite_eq_left h]
      exact h.choose_spec)
    else (by
      unfold inverseObj
      rw [dite_eq_right h]
      exact i.toFunctor.objObjPreimageIso b)

/-- The normalized quasi-inverse is strict on the image. -/
private theorem inverseObj_inclusion (hi : Function.Injective i.toFunctor.obj) (a : A) :
    inverseObj i (i.toFunctor.obj a) = a := by
  unfold inverseObj
  split_ifs with h
  · exact hi h.choose_spec
  · exact (h ⟨a, rfl⟩).elim

/-- The normalized counit is the identity on the image. -/
private theorem inverseObjIso_inclusion (hi : Function.Injective i.toFunctor.obj) (a : A) :
    inverseObjIso i (i.toFunctor.obj a) =
      eqToIso (congrArg i.toFunctor.obj (inverseObj_inclusion i hi a)) := by
  unfold inverseObjIso
  split_ifs with h
  · apply Iso.ext
    simp_all
  · exact (h ⟨a, rfl⟩).elim

/-- The normalized quasi-inverse functor. -/
@[implicit_reducible]
private noncomputable def inverse : B ⥤ A where
  obj := inverseObj i
  map {b b'} f := i.toFunctor.preimage
    ((inverseObjIso i b).hom ≫ f ≫ (inverseObjIso i b').inv)
  map_id _ := i.toFunctor.map_injective (by simp)
  map_comp _ _ := i.toFunctor.map_injective (by simp)

/-- The normalized inverse's object map is the chosen object. -/
@[simp] private theorem inverse_obj_apply (b : B) : (inverse i).obj b = inverseObj i b := rfl

/-- The counit of the normalized quasi-inverse. -/
private noncomputable def inverseCounit : inverse i ⋙ i.toFunctor ≅ 𝟭 B :=
  NatIso.ofComponents (inverseObjIso i) (by
    intro b b' f
    simp [inverse])

/-- The normalized quasi-inverse preserves morphisms in the image, up to their strict
endpoint identifications. -/
private theorem inverse_map_inclusion (hi : Function.Injective i.toFunctor.obj)
    {a a' : A} (f : a ⟶ a') : (i.toFunctor ⋙ inverse i).map f ≍ f := by
  apply heq_of_map_heq_of_faithful i.toFunctor
    (inverseObj_inclusion i hi a) (inverseObj_inclusion i hi a')
  apply (conj_eqToHom_iff_heq _ _
    (congrArg i.toFunctor.obj (inverseObj_inclusion i hi a))
    (congrArg i.toFunctor.obj (inverseObj_inclusion i hi a'))).1
  rw [← Category.assoc]
  refine (comp_eqToHom_iff (congrArg i.toFunctor.obj (inverseObj_inclusion i hi a'))
    (i.toFunctor.map ((i.toFunctor ⋙ inverse i).map f))
    (eqToHom (congrArg i.toFunctor.obj (inverseObj_inclusion i hi a)) ≫
      i.toFunctor.map f)).1 ?_
  have hn := (inverseCounit i).hom.naturality (i.toFunctor.map f)
  -- Expose the components of the natural isomorphism.
  change i.toFunctor.map ((i.toFunctor ⋙ inverse i).map f) ≫
    (inverseObjIso i (i.toFunctor.obj a')).hom =
      (inverseObjIso i (i.toFunctor.obj a)).hom ≫ i.toFunctor.map f at hn
  rw [inverseObjIso_inclusion i hi a, inverseObjIso_inclusion i hi a'] at hn
  exact hn

/-- The normalized quasi-inverse is strictly a section of `i`. -/
private theorem inverse_comp_inclusion (hi : Function.Injective i.toFunctor.obj) :
    i.toFunctor ⋙ inverse i = 𝟭 A := by
  apply Functor.hext (fun a ↦ inverseObj_inclusion i hi a)
  intro a a' f
  exact inverse_map_inclusion i hi f

variable {X Y : Cat.{v, v}} (p : X ⟶ Y) (U : A ⟶ X) (V : B ⟶ Y)

/-- The base isomorphism that Rezk lifts through an isofibration. -/
private noncomputable def rezkBaseIso (sq : CommSq U i p V) (b : B) :
    p.toFunctor.obj (U.toFunctor.obj (inverseObj i b)) ≅ V.toFunctor.obj b :=
  eqToIso (Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.w) (inverseObj i b)) ≪≫
    V.toFunctor.mapIso (inverseObjIso i b)

/-- The object chosen for an isofibration lift. -/
private noncomputable def chooseIsoLiftObj [p.toFunctor.IsIsofibration]
    {a : X} {S : Y} (e : p.toFunctor.obj a ≅ S) : X :=
  (Functor.IsIsofibration.exists_iso_lift_dom p.toFunctor rfl e).choose

/-- The isomorphism chosen for an isofibration lift. -/
private noncomputable def chooseIsoLift [p.toFunctor.IsIsofibration]
    {a : X} {S : Y} (e : p.toFunctor.obj a ≅ S) : a ≅ chooseIsoLiftObj p e :=
  (Functor.IsIsofibration.exists_iso_lift_dom p.toFunctor rfl e).choose_spec.choose

/-- The chosen isofibration lift lies over the given base isomorphism. -/
private theorem chooseIsoLift_hom [p.toFunctor.IsIsofibration]
    {a : X} {S : Y} (e : p.toFunctor.obj a ≅ S) :
    p.toFunctor.IsHomLift e.hom (chooseIsoLift p e).hom :=
  (Functor.IsIsofibration.exists_iso_lift_dom p.toFunctor rfl e).choose_spec.choose_spec

/-- Rezk's lifted object and isomorphism as a single dependent pair. -/
private noncomputable def rezkLift (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (b : B) : Σ x : X, U.toFunctor.obj (inverseObj i b) ≅ x := by
  classical
  exact if _h : ∃ a, i.toFunctor.obj a = b then
      ⟨U.toFunctor.obj (inverseObj i b), Iso.refl _⟩
    else ⟨chooseIsoLiftObj p (rezkBaseIso i p U V sq b),
      chooseIsoLift p (rezkBaseIso i p U V sq b)⟩

/-- Rezk's lifted object, normalized on the image of `i`. -/
private noncomputable abbrev rezkObj (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (b : B) : X :=
  (rezkLift i p U V sq b).1

/-- Rezk's lifted isomorphism, the identity on the image of `i`. -/
private noncomputable abbrev rezkIso (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (b : B) : U.toFunctor.obj (inverseObj i b) ≅ rezkObj i p U V sq b :=
  (rezkLift i p U V sq b).2

/-- Rezk's lifted object agrees with the top functor on the image. -/
private theorem rezkObj_inclusion (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (hi : Function.Injective i.toFunctor.obj) (a : A) :
    rezkObj i p U V sq (i.toFunctor.obj a) = U.toFunctor.obj a := by
  unfold rezkObj rezkLift
  rw [dite_eq_left ⟨a, rfl⟩]
  exact congrArg U.toFunctor.obj (inverseObj_inclusion i hi a)


/-- Rezk's lifted isomorphism lies over the base isomorphism. -/
private theorem rezkIso_hom (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (hi : Function.Injective i.toFunctor.obj) (b : B) :
    p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b).hom (rezkIso i p U V sq b).hom := by
  classical
  unfold rezkObj rezkIso rezkLift
  by_cases h : ∃ a, i.toFunctor.obj a = b
  · obtain ⟨a, rfl⟩ := h
    rw [dite_eq_left ⟨a, rfl⟩]
    let hb' : p.toFunctor.obj (U.toFunctor.obj (inverseObj i (i.toFunctor.obj a))) =
        V.toFunctor.obj (i.toFunctor.obj a) :=
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.w) (inverseObj i (i.toFunctor.obj a))).trans
        (congrArg V.toFunctor.obj (congrArg i.toFunctor.obj (inverseObj_inclusion i hi a)))
    have he : (rezkBaseIso i p U V sq (i.toFunctor.obj a)).hom = eqToHom hb' := by
      unfold rezkBaseIso
      rw [inverseObjIso_inclusion i hi a]
      simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, eqToHom_map, eqToHom_trans]
    rw [he]
    exact IsHomLift.id_lift_eqToHom_codomain (p := p.toFunctor) hb' hb'
  · rw [dite_eq_right h]
    exact chooseIsoLift_hom p (rezkBaseIso i p U V sq b)

/-- Rezk's lifted functor. -/
private noncomputable def rezkLiftFunctor (sq : CommSq U i p V) [p.toFunctor.IsIsofibration] :
    B ⥤ X where
  obj := rezkObj i p U V sq
  map {b b'} f := (rezkIso i p U V sq b).inv ≫
    U.toFunctor.map ((inverse i).map f) ≫ (rezkIso i p U V sq b').hom
  map_id b := by
    simp only [(inverse i).map_id]
    -- Expose the normalized inverse object for the functor map.
    change (rezkIso i p U V sq b).inv ≫ U.toFunctor.map (𝟙 (inverseObj i b)) ≫
      (rezkIso i p U V sq b).hom = 𝟙 (rezkObj i p U V sq b)
    simp
  map_comp {b b' b''} f g := by
    simp only [(inverse i).map_comp]
    -- Expose the underlying inverse maps for the composite functor map.
    change (rezkIso i p U V sq b).inv ≫
      U.toFunctor.map ((inverse i).map f ≫ (inverse i).map g) ≫
        (rezkIso i p U V sq b'').hom =
      ((rezkIso i p U V sq b).inv ≫ U.toFunctor.map ((inverse i).map f) ≫
        (rezkIso i p U V sq b').hom) ≫
        ((rezkIso i p U V sq b').inv ≫ U.toFunctor.map ((inverse i).map g) ≫
          (rezkIso i p U V sq b'').hom)
    with_unfolding_all simp [Category.assoc]

/-- Rezk's lifted object lies strictly over the bottom functor. -/
private theorem rezkObj_over (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (hi : Function.Injective i.toFunctor.obj) (b : B) :
    p.toFunctor.obj (rezkObj i p U V sq b) = V.toFunctor.obj b := by
  let _ : p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b).hom (rezkIso i p U V sq b).hom :=
    rezkIso_hom i p U V sq hi b
  exact IsHomLift.codomain_eq p.toFunctor (rezkBaseIso i p U V sq b).hom
    (rezkIso i p U V sq b).hom

/-- Rezk's lifted functor makes the lower triangle commute strictly. -/
private theorem rezkLiftFunctor_comp (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (hi : Function.Injective i.toFunctor.obj) :
    rezkLiftFunctor i p U V sq ⋙ p.toFunctor = V.toFunctor := by
  refine Functor.ext (fun b ↦ rezkObj_over i p U V sq hi b) ?_
  intro b b' f
  let _ : p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b).hom (rezkIso i p U V sq b).hom :=
    rezkIso_hom i p U V sq hi b
  let _ : p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b').hom (rezkIso i p U V sq b').hom :=
    rezkIso_hom i p U V sq hi b'
  let _ : p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b).symm.hom
      (rezkIso i p U V sq b).symm.hom :=
    IsHomLift.inv_lift_inv p.toFunctor (rezkBaseIso i p U V sq b) (rezkIso i p U V sq b)
  have hβ' := IsHomLift.fac' p.toFunctor (rezkBaseIso i p U V sq b').hom
    (rezkIso i p U V sq b').hom
  have hβinv := IsHomLift.fac' p.toFunctor (rezkBaseIso i p U V sq b).symm.hom
    (rezkIso i p U V sq b).symm.hom
  have hsq := Functor.congr_hom (congrArg Cat.Hom.toFunctor sq.w) ((inverse i).map f)
  have hc := (inverseCounit i).hom.naturality f
  -- Expose the counit components in the naturality equation.
  change i.toFunctor.map ((inverse i).map f) ≫ (inverseObjIso i b').hom =
    (inverseObjIso i b).hom ≫ f at hc
  have hc' : i.toFunctor.map ((inverse i).map f) =
      (inverseObjIso i b).hom ≫ f ≫ (inverseObjIso i b').inv :=
    by
      rw [← Category.assoc]
      exact (Iso.eq_comp_inv (inverseObjIso i b')).2 hc
  simp only [Cat.Hom.comp_map] at hsq
  rw [hc'] at hsq
  dsimp only [rezkLiftFunctor]
  -- Expose Rezk's formula for the lifted map through `p`.
  change p.toFunctor.map ((rezkIso i p U V sq b).inv ≫
    U.toFunctor.map ((inverse i).map f) ≫ (rezkIso i p U V sq b').hom) = _
  simp only [Iso.symm_hom] at hβinv
  simp only [Functor.map_comp]
  rw [hβinv]
  rw [hβ', hsq]
  simp [rezkBaseIso, Functor.map_comp]

/-- Rezk's lifted functor makes the upper triangle commute strictly. -/
private theorem rezkLiftFunctor_inclusion_comp (sq : CommSq U i p V)
    [p.toFunctor.IsIsofibration] (hi : Function.Injective i.toFunctor.obj) :
    i.toFunctor ⋙ rezkLiftFunctor i p U V sq = U.toFunctor := by
  apply Functor.hext (fun a ↦ rezkObj_inclusion i p U V sq hi a)
  intro a a' f
  dsimp only [rezkLiftFunctor]
  -- Expose Rezk's formula on the image of `i`.
  change (rezkIso i p U V sq (i.toFunctor.obj a)).inv ≫
    U.toFunctor.map ((inverse i).map (i.toFunctor.map f)) ≫
      (rezkIso i p U V sq (i.toFunctor.obj a')).hom ≍ U.toFunctor.map f
  unfold rezkIso rezkObj rezkLift
  rw [dite_eq_left ⟨a, rfl⟩, dite_eq_left ⟨a', rfl⟩]
  dsimp only
  simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp]
  have hKU : (i.toFunctor ⋙ inverse i) ⋙ U.toFunctor = 𝟭 A ⋙ U.toFunctor :=
    congrArg (fun k : A ⥤ A ↦ k ⋙ U.toFunctor) (inverse_comp_inclusion i hi)
  simpa using Functor.hcongr_hom hKU f

/-- A trivial cofibration has the left lifting property against every isofibration. -/
theorem hasLiftingProperty_of_trivialCofibration
    {A B X Y : Cat.{v, v}} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : injectiveOnObjects ⊓ equivalences <| i) (hp : isofibrations p) :
    HasLiftingProperty i p := by
  let hiInj := (mem_injectiveOnObjects_iff i).1 hi.1
  let _ : i.toFunctor.IsEquivalence := (mem_equivalences_iff i).1 hi.2
  let _ : p.toFunctor.IsIsofibration := (mem_isofibrations_iff p).1 hp
  constructor
  intro U V sq
  exact CommSq.HasLift.mk'
    { l := (rezkLiftFunctor i p U V sq).toCatHom
      fac_left := Cat.Hom.ext (by
        simpa only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor] using
          rezkLiftFunctor_inclusion_comp i p U V sq hiInj)
      fac_right := Cat.Hom.ext (by
        simpa only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor] using
          rezkLiftFunctor_comp i p U V sq hiInj) }

end

end TrivialCofibrationLifting

/-- The canonical weak-equivalence class structure on `Cat`. -/
scoped instance categoryWithWeakEquivalencesCat : CategoryWithWeakEquivalences Cat.{v, v} where
  weakEquivalences := equivalences

/-- The canonical cofibration class structure on `Cat`. -/
scoped instance categoryWithCofibrationsCat : CategoryWithCofibrations Cat.{v, v} where
  cofibrations := injectiveOnObjects

/-- The canonical fibration class structure on `Cat`. -/
scoped instance categoryWithFibrationsCat : CategoryWithFibrations Cat.{v, v} where
  fibrations := isofibrations

/-- Rezk's canonical model structure on small categories. -/
@[instance_reducible]
noncomputable def modelCategory : ModelCategory Cat.{v, v} where
  categoryWithFibrations := categoryWithFibrationsCat
  categoryWithCofibrations := categoryWithCofibrationsCat
  categoryWithWeakEquivalences := categoryWithWeakEquivalencesCat
  cm1a := inferInstance
  cm1b := inferInstance
  cm2 := (inferInstance : equivalences.HasTwoOutOfThreeProperty)
  cm3a := (inferInstance : equivalences.IsStableUnderRetracts)
  cm3b := (inferInstance : isofibrations.IsStableUnderRetracts)
  cm3c := (inferInstance : injectiveOnObjects.IsStableUnderRetracts)
  cm4a i p _ _ _ := hasLiftingProperty_of_trivialCofibration i p
    ⟨mem_cofibrations i, mem_weakEquivalences i⟩ (mem_fibrations p)
  cm4b i p _ _ _ := hasLiftingProperty_of_injectiveOnObjects_of_trivialFibration i p
    (mem_cofibrations i) ⟨mem_fibrations p, mem_weakEquivalences p⟩
  cm5a := (inferInstance : HasFactorization (injectiveOnObjects ⊓ equivalences) isofibrations)
  cm5b := (inferInstance : HasFactorization injectiveOnObjects (isofibrations ⊓ equivalences))

/-- The canonical model structure is available when its namespace is opened. -/
noncomputable scoped instance canonicalModelCategory : ModelCategory Cat.{v, v} := modelCategory

/-- The weak equivalences of `modelCategory` are the equivalences of categories. -/
theorem weakEquivalences_modelCategory :
    @weakEquivalences _ _ (modelCategory.{v}).categoryWithWeakEquivalences = equivalences := (rfl)

/-- The cofibrations of `modelCategory` are the injective-on-objects functors. -/
theorem cofibrations_modelCategory :
    @cofibrations _ _ (modelCategory.{v}).categoryWithCofibrations = injectiveOnObjects := (rfl)

/-- The fibrations of `modelCategory` are the isofibrations. -/
theorem fibrations_modelCategory :
    @fibrations _ _ (modelCategory.{v}).categoryWithFibrations = isofibrations := (rfl)

/-- The trivial cofibrations of `modelCategory` are injective-on-objects equivalences. -/
theorem trivialCofibrations_modelCategory :
    @trivialCofibrations _ _ (modelCategory.{v}).categoryWithCofibrations
      (modelCategory.{v}).categoryWithWeakEquivalences = injectiveOnObjects ⊓ equivalences := (rfl)

/-- The trivial fibrations of `modelCategory` are isofibrations that are equivalences. -/
theorem trivialFibrations_modelCategory :
    @trivialFibrations _ _ (modelCategory.{v}).categoryWithFibrations
      (modelCategory.{v}).categoryWithWeakEquivalences = isofibrations ⊓ equivalences := (rfl)

/-- The initial object of `Cat` has no objects. -/
private theorem isEmpty_initial : IsEmpty (⊥_ Cat.{v, v}) := by
  rw [isEmpty_iff]
  intro x
  let F : (⊥_ Cat.{v, v}) ⟶ Cat.of (Discrete (ULift.{v} Bool)) :=
    ((Functor.const _).obj (Discrete.mk (ULift.up false))).toCatHom
  let G : (⊥_ Cat.{v, v}) ⟶ Cat.of (Discrete (ULift.{v} Bool)) :=
    ((Functor.const _).obj (Discrete.mk (ULift.up true))).toCatHom
  have h := initialIsInitial.hom_ext F G
  have hx := congrArg (fun k : (⊥_ Cat.{v, v}) ⟶ Cat.of (Discrete (ULift.{v} Bool)) ↦
    k.toFunctor.obj x) h
  cases hx

/-- Every small category is cofibrant. -/
scoped instance isCofibrant (C : Cat.{v, v}) : IsCofibrant C := by
  rw [HomotopicalAlgebra.isCofibrant_iff, HomotopicalAlgebra.cofibration_iff]
  let _ := isEmpty_initial.{v}
  exact (mem_injectiveOnObjects_iff _).2 (fun x ↦ (IsEmpty.false x).elim)

/-- The functor from a small category to the discrete point. -/
private def toPoint (C : Cat.{v, v}) : C ⟶ Cat.of (Discrete PUnit) :=
  ((Functor.const C).obj (Discrete.mk PUnit.unit)).toCatHom

/-- Every functor to the discrete point is an isofibration. -/
private theorem isIsofibration_toPoint (C : Cat.{v, v}) :
    (toPoint C).toFunctor.IsIsofibration := by
  apply Functor.IsIsofibration.of_exists_iso_lift_dom
  intro x S e
  -- Expose the point's underlying discrete type.
  change Discrete PUnit at S
  cases S with | mk s =>
    cases s
    refine ⟨x, Iso.refl x, Functor.isHomLift_iff_map_eq.mpr ?_⟩
    unfold toPoint
    -- Expose the identity hom in the discrete point.
    change 𝟙 (Discrete.mk PUnit.unit) = e.hom
    apply Subsingleton.elim

/-- Every small category is fibrant. -/
scoped instance isFibrant (C : Cat.{v, v}) : IsFibrant C := by
  rw [isFibrant_iff_of_isTerminal (toPoint C) Cat.isTerminalDiscretePUnit,
    HomotopicalAlgebra.fibration_iff]
  exact (mem_isofibrations_iff _).2 (isIsofibration_toPoint C)

end CategoryTheory.Cat.CanonicalModel
