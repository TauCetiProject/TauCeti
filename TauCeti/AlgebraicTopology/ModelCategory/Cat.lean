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
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
public import TauCeti.CategoryTheory.MorphismProperty.Concrete
import TauCeti.CategoryTheory.Category.Cat.Retract
public import TauCeti.CategoryTheory.Functor.MappingCylinder

/-!
# The canonical model structure on categories

This file constructs Rezk's canonical model structure on the category of small categories.
Weak equivalences are equivalences of categories, cofibrations are functors injective on
objects, and fibrations are isofibrations. Every category is cofibrant and fibrant. The two
factorizations go through the mapping cylinder and the mapping path category of a functor. The
instances are scoped to the namespace `CategoryTheory.Cat.CanonicalModel`.

## References

* Charles Rezk, *A model category for categories*, Proposition 2.1, Theorem 3.1 and Remark 3.2.
-/

public section

universe v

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

/-- The factorization of a functor through its mapping cylinder, as a functor injective on objects
followed by an isofibration that is an equivalence. -/
def cylinderFactorization {C D : Cat.{v, v}} (f : C ⟶ D) :
    MapFactorizationData injectiveOnObjects (isofibrations ⊓ equivalences) f where
  Z := Cat.of f.toFunctor.MappingCylinder
  i := (Functor.MappingCylinder.inclusion f.toFunctor).toCatHom
  p := (Functor.MappingCylinder.projection f.toFunctor).toCatHom
  fac := Cat.Hom.ext (Functor.MappingCylinder.inclusion_comp_projection f.toFunctor)
  hi := (mem_injectiveOnObjects_iff _).2
    (Functor.MappingCylinder.inclusion_obj_injective f.toFunctor)
  hp := ⟨(mem_isofibrations_iff _).2
      (Functor.MappingCylinder.isIsofibration_projection f.toFunctor),
    (mem_equivalences_iff _).2 (Functor.MappingCylinder.isEquivalence_projection f.toFunctor)⟩

/-- The factorization of a functor through its mapping path category, as an equivalence injective
on objects followed by an isofibration. -/
def pathFactorization {C D : Cat.{v, v}} (f : C ⟶ D) :
    MapFactorizationData (injectiveOnObjects ⊓ equivalences) isofibrations f where
  Z := Cat.of f.toFunctor.MappingPath
  i := (Functor.MappingPath.inclusion f.toFunctor).toCatHom
  p := (Functor.MappingPath.projection f.toFunctor).toCatHom
  fac := Cat.Hom.ext (Functor.MappingPath.inclusion_comp_projection f.toFunctor)
  hi := ⟨(mem_injectiveOnObjects_iff _).2
      (Functor.MappingPath.inclusion_obj_injective f.toFunctor),
    (mem_equivalences_iff _).2 (Functor.MappingPath.isEquivalence_inclusion f.toFunctor)⟩
  hp := (mem_isofibrations_iff _).2 (Functor.MappingPath.isIsofibration_projection f.toFunctor)

/-- Every functor factors as one injective on objects followed by an isofibration that is an
equivalence. -/
instance : HasFactorization (injectiveOnObjects.{v}) (isofibrations ⊓ equivalences) where
  nonempty_mapFactorizationData f := ⟨cylinderFactorization f⟩

/-- Every functor factors as an equivalence injective on objects followed by an isofibration. -/
instance : HasFactorization (injectiveOnObjects.{v} ⊓ equivalences) isofibrations where
  nonempty_mapFactorizationData f := ⟨pathFactorization f⟩

/-- Functors injective on objects are stable under retracts. -/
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
    exact h.isEquivalence_toFunctor

/-- Isofibrations are stable under retracts. -/
instance : isofibrations.{v}.IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg := by
    rw [mem_isofibrations_iff] at hg ⊢
    exact h.isIsofibration_toFunctor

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

/-- The normalized counit is an identity at the objects in the image of `i`. -/
private theorem inverseObjIso_eq_eqToIso {b : B} (h : ∃ a, i.toFunctor.obj a = b) :
    ∃ e, inverseObjIso i b = eqToIso e := by
  unfold inverseObjIso
  rw [dite_eq_left h]
  exact ⟨_, rfl⟩

/-- The normalized counit at the image of an object is the identity. -/
private theorem inverseObjIso_inclusion (hi : Function.Injective i.toFunctor.obj) (a : A) :
    inverseObjIso i (i.toFunctor.obj a) =
      eqToIso (congrArg i.toFunctor.obj (inverseObj_inclusion i hi a)) :=
  (inverseObjIso_eq_eqToIso i ⟨a, rfl⟩).choose_spec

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
private theorem rezkIso_hom (sq : CommSq U i p V) [p.toFunctor.IsIsofibration] (b : B) :
    p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b).hom (rezkIso i p U V sq b).hom := by
  classical
  unfold rezkObj rezkIso rezkLift
  by_cases h : ∃ a, i.toFunctor.obj a = b
  · rw [dite_eq_left h]
    obtain ⟨e, he⟩ := inverseObjIso_eq_eqToIso i h
    have hb : p.toFunctor.obj (U.toFunctor.obj (inverseObj i b)) = V.toFunctor.obj b :=
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.w) (inverseObj i b)).trans
        (congrArg V.toFunctor.obj e)
    have h' : (rezkBaseIso i p U V sq b).hom = eqToHom hb := by
      unfold rezkBaseIso
      rw [he]
      simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, eqToHom_map, eqToHom_trans]
    rw [h']
    exact IsHomLift.id_lift_eqToHom_codomain (p := p.toFunctor) hb hb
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
    simp

/-- Rezk's lifted object lies strictly over the bottom functor. -/
private theorem rezkObj_over (sq : CommSq U i p V) [p.toFunctor.IsIsofibration] (b : B) :
    p.toFunctor.obj (rezkObj i p U V sq b) = V.toFunctor.obj b := by
  let _ : p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b).hom (rezkIso i p U V sq b).hom :=
    rezkIso_hom i p U V sq b
  exact IsHomLift.codomain_eq p.toFunctor (rezkBaseIso i p U V sq b).hom
    (rezkIso i p U V sq b).hom

/-- Rezk's lifted functor makes the lower triangle commute strictly. -/
private theorem rezkLiftFunctor_comp (sq : CommSq U i p V) [p.toFunctor.IsIsofibration] :
    rezkLiftFunctor i p U V sq ⋙ p.toFunctor = V.toFunctor := by
  refine Functor.ext (fun b ↦ rezkObj_over i p U V sq b) ?_
  intro b b' f
  let _ : p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b).hom (rezkIso i p U V sq b).hom :=
    rezkIso_hom i p U V sq b
  let _ : p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b').hom (rezkIso i p U V sq b').hom :=
    rezkIso_hom i p U V sq b'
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
          rezkLiftFunctor_comp i p U V sq) }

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

/-- Rezk's canonical model structure on small categories: the weak equivalences are the equivalences
of categories, the cofibrations are the functors injective on objects, and the fibrations are the
isofibrations. -/
noncomputable scoped instance modelCategory : ModelCategory Cat.{v, v} where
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

/-- The weak equivalences of the canonical model structure are the equivalences of categories. -/
theorem weakEquivalences_eq : weakEquivalences Cat.{v, v} = equivalences := (rfl)

/-- The cofibrations of the canonical model structure are the functors injective on objects. -/
theorem cofibrations_eq : cofibrations Cat.{v, v} = injectiveOnObjects := (rfl)

/-- The fibrations of the canonical model structure are the isofibrations. -/
theorem fibrations_eq : fibrations Cat.{v, v} = isofibrations := (rfl)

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
