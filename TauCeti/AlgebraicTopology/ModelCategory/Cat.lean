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
import TauCeti.CategoryTheory.Category.Cat.Initial
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.Equivalence.StrictRetraction
public import TauCeti.CategoryTheory.MorphismProperty.Concrete
import TauCeti.CategoryTheory.Category.Cat.Retract
import TauCeti.CategoryTheory.Types.WeakFactorizationSystem
public import TauCeti.CategoryTheory.Functor.MappingCylinder

/-!
# The canonical model structure on categories

This file constructs Rezk's canonical model structure on the category of small categories.
Weak equivalences are equivalences of categories, cofibrations are functors injective on
objects, and fibrations are isofibrations. Every category is cofibrant and fibrant. The two
factorizations go through the mapping cylinder and the mapping path category of a functor. The
model structure, its three classes and the (co)fibrancy instances are scoped to the namespace
`CategoryTheory.Cat.CanonicalModel`; the instances on the morphism properties are global.

## References

* Charles Rezk, *A model category for categories*, Proposition 2.1, Theorem 3.1 and Remark 3.2.
-/

public section

universe v u

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra

namespace CategoryTheory.Cat.CanonicalModel

/-- Equivalences of categories, regarded as a morphism property on `Cat`. -/
def equivalences : MorphismProperty Cat.{v, u} :=
  fun _ _ f ↦ f.toFunctor.IsEquivalence

/-- Functors injective on objects, regarded as a morphism property on `Cat`. -/
def injectiveOnObjects : MorphismProperty Cat.{v, u} :=
  (MorphismProperty.injective (Type u)).inverseImage Cat.objects

/-- Isofibrations, regarded as a morphism property on `Cat`. -/
def isofibrations : MorphismProperty Cat.{v, u} :=
  fun _ _ f ↦ f.toFunctor.IsIsofibration

/-- Membership in `equivalences` is precisely `Functor.IsEquivalence`. -/
theorem mem_equivalences_iff {C D : Cat.{v, u}} (f : C ⟶ D) :
    equivalences f ↔ f.toFunctor.IsEquivalence := Iff.rfl

/-- Membership in `injectiveOnObjects` is precisely injectivity of the object map. -/
theorem mem_injectiveOnObjects_iff {C D : Cat.{v, u}} (f : C ⟶ D) :
    injectiveOnObjects f ↔ Function.Injective f.toFunctor.obj := Iff.rfl

/-- Membership in `isofibrations` is precisely `Functor.IsIsofibration`. -/
theorem mem_isofibrations_iff {C D : Cat.{v, u}} (f : C ⟶ D) :
    isofibrations f ↔ f.toFunctor.IsIsofibration := Iff.rfl

/-- Equivalences of categories have the two-out-of-three property. -/
instance : equivalences.{v, u}.HasTwoOutOfThreeProperty where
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
def cylinderFactorization {C D : Cat.{v, u}} (f : C ⟶ D) :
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

/-- The intermediate category of the mapping-cylinder factorization. -/
@[simp] theorem cylinderFactorization_Z {C D : Cat.{v, u}} (f : C ⟶ D) :
    (cylinderFactorization f).Z = Cat.of f.toFunctor.MappingCylinder := (rfl)

/-- The first map of the mapping-cylinder factorization. -/
@[simp] theorem cylinderFactorization_i {C D : Cat.{v, u}} (f : C ⟶ D) :
    (cylinderFactorization f).i = (Functor.MappingCylinder.inclusion f.toFunctor).toCatHom ≫
      eqToHom (cylinderFactorization_Z f).symm := (rfl)

/-- The second map of the mapping-cylinder factorization. -/
@[simp] theorem cylinderFactorization_p {C D : Cat.{v, u}} (f : C ⟶ D) :
    (cylinderFactorization f).p = eqToHom (cylinderFactorization_Z f) ≫
      (Functor.MappingCylinder.projection f.toFunctor).toCatHom := (rfl)

/-- The factorization of a functor through its mapping path category, as an equivalence injective
on objects followed by an isofibration. -/
def pathFactorization {C D : Cat.{v, v}} (f : C ⟶ D) :
    MapFactorizationData (injectiveOnObjects ⊓ equivalences) isofibrations f where
  Z := Cat.of (CategoricalPullback f.toFunctor (𝟭 D))
  i := f.toFunctor.mappingPathInclusion.toCatHom
  p := (CategoricalPullback.π₂ f.toFunctor (𝟭 D)).toCatHom
  fac := Cat.Hom.ext f.toFunctor.mappingPathInclusion_comp_π₂
  hi := ⟨(mem_injectiveOnObjects_iff _).2 f.toFunctor.mappingPathInclusion_obj_injective,
    (mem_equivalences_iff _).2 f.toFunctor.isEquivalence_mappingPathInclusion⟩
  hp := (mem_isofibrations_iff _).2 (CategoricalPullback.isIsofibration_π₂ _ _)

/-- The intermediate category of the mapping-path factorization. -/
@[simp] theorem pathFactorization_Z {C D : Cat.{v, v}} (f : C ⟶ D) :
    (pathFactorization f).Z = Cat.of (CategoricalPullback f.toFunctor (𝟭 D)) := (rfl)

/-- The first map of the mapping-path factorization. -/
@[simp] theorem pathFactorization_i {C D : Cat.{v, v}} (f : C ⟶ D) :
    (pathFactorization f).i = f.toFunctor.mappingPathInclusion.toCatHom ≫
      eqToHom (pathFactorization_Z f).symm := (rfl)

/-- The second map of the mapping-path factorization. -/
@[simp] theorem pathFactorization_p {C D : Cat.{v, v}} (f : C ⟶ D) :
    (pathFactorization f).p = eqToHom (pathFactorization_Z f) ≫
      (CategoricalPullback.π₂ f.toFunctor (𝟭 D)).toCatHom := (rfl)

/-- Every functor factors as one injective on objects followed by an isofibration that is an
equivalence. -/
instance : HasFactorization injectiveOnObjects.{v, u}
    (isofibrations.{v, u} ⊓ equivalences.{v, u}) where
  nonempty_mapFactorizationData f := ⟨cylinderFactorization f⟩

/-- Every functor factors as an equivalence injective on objects followed by an isofibration. -/
instance : HasFactorization (injectiveOnObjects.{v, v} ⊓ equivalences.{v, v})
    isofibrations.{v, v} where
  nonempty_mapFactorizationData f := ⟨pathFactorization f⟩

/-- Functors injective on objects are stable under retracts. -/
instance : injectiveOnObjects.{v, u}.IsStableUnderRetracts := by
  unfold injectiveOnObjects
  infer_instance

section TrivialFibrationLifting

noncomputable section

variable {A B X Y : Cat.{v, u}} {i : A ⟶ B} {p : X ⟶ Y} {U : A ⟶ X} {V : B ⟶ Y}

/-- Lift a bottom functor through a fully faithful functor along a strict lift `l` on objects. -/
private noncomputable def trivialFibrationLift [p.toFunctor.Full] [p.toFunctor.Faithful]
    (l : B → X) (hV : ∀ b, p.toFunctor.obj (l b) = V.toFunctor.obj b) : B ⥤ X :=
  Functor.Faithful.div V.toFunctor p.toFunctor l hV
    (fun {b b'} f ↦ p.toFunctor.preimage
      (eqToHom (hV b) ≫ V.toFunctor.map f ≫ eqToHom (hV b').symm))
    (fun {b b'} _ ↦ (conj_eqToHom_iff_heq _ _ (hV b) (hV b')).1 (p.toFunctor.map_preimage _))

/-- The lower triangle of the fully faithful lift commutes strictly. -/
private theorem trivialFibrationLift_comp [p.toFunctor.Full] [p.toFunctor.Faithful]
    (l : B → X) (hV : ∀ b, p.toFunctor.obj (l b) = V.toFunctor.obj b) :
    trivialFibrationLift l hV ⋙ p.toFunctor = V.toFunctor :=
  Functor.Faithful.div_comp ..

/-- The upper triangle of the fully faithful lift commutes strictly if it does on objects. -/
private theorem comp_trivialFibrationLift [p.toFunctor.Full] [p.toFunctor.Faithful]
    (sq : CommSq U i p V) (l : B → X) (hV : ∀ b, p.toFunctor.obj (l b) = V.toFunctor.obj b)
    (hU : ∀ a, l (i.toFunctor.obj a) = U.toFunctor.obj a) :
    i.toFunctor ⋙ trivialFibrationLift l hV = U.toFunctor := by
  have hp : (i.toFunctor ⋙ trivialFibrationLift l hV) ⋙ p.toFunctor =
      U.toFunctor ⋙ p.toFunctor := by
    rw [Functor.assoc, trivialFibrationLift_comp]
    exact congrArg Cat.Hom.toFunctor sq.w.symm
  exact Functor.hext hU fun a a' f ↦
    Functor.heq_of_map_heq_of_faithful p.toFunctor (hU a) (hU a') (Functor.hcongr_hom hp f)

end

end TrivialFibrationLifting

/-- An injective-on-objects functor has the left lifting property against an isofibration that
is also an equivalence. -/
theorem hasLiftingProperty_of_injectiveOnObjects_of_trivialFibration
    {A B X Y : Cat.{v, u}} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : injectiveOnObjects i) (hp : isofibrations ⊓ equivalences <| p) :
    HasLiftingProperty i p := by
  let _ : p.toFunctor.IsIsofibration := (mem_isofibrations_iff p).1 hp.1
  let _ : p.toFunctor.IsEquivalence := (mem_equivalences_iff p).1 hp.2
  have : Mono (Cat.objects.map i) :=
    (mono_iff_injective _).2 ((mem_injectiveOnObjects_iff i).1 hi)
  have : Epi (Cat.objects.map p) :=
    (epi_iff_surjective _).2 (Functor.IsIsofibration.obj_surjective p.toFunctor)
  constructor
  intro U V sq
  -- On objects the lift is one of an injection against a surjection of types.
  have sq' := sq.map Cat.objects
  have hU (a : A) : sq'.lift (i.toFunctor.obj a) = U.toFunctor.obj a :=
    ConcreteCategory.congr_hom sq'.fac_left a
  have hV (b : B) : p.toFunctor.obj (sq'.lift b) = V.toFunctor.obj b :=
    ConcreteCategory.congr_hom sq'.fac_right b
  exact CommSq.HasLift.mk'
    { l := (trivialFibrationLift sq'.lift hV).toCatHom
      fac_left := Cat.Hom.ext (comp_trivialFibrationLift sq _ hV hU)
      fac_right := Cat.Hom.ext (trivialFibrationLift_comp _ hV) }

/-- Equivalences of categories are stable under retracts. -/
instance : equivalences.{v, u}.IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg := by
    rw [mem_equivalences_iff] at hg ⊢
    exact h.isEquivalence_toFunctor

/-- Isofibrations are stable under retracts. -/
instance : isofibrations.{v, u}.IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg := by
    rw [mem_isofibrations_iff] at hg ⊢
    exact h.isIsofibration_toFunctor

section TrivialCofibrationLifting

noncomputable section

variable {A B : Cat.{v, u}} (i : A ⟶ B) [i.toFunctor.EssSurj]

variable {X Y : Cat.{v, u}} (p : X ⟶ Y) (U : A ⟶ X) (V : B ⟶ Y)

/-- The base isomorphism that Rezk lifts through an isofibration. -/
private noncomputable def rezkBaseIso (sq : CommSq U i p V) (b : B) :
    p.toFunctor.obj (U.toFunctor.obj (i.toFunctor.strictInverseObj b)) ≅ V.toFunctor.obj b :=
  eqToIso (Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.w) (i.toFunctor.strictInverseObj b)) ≪≫
    V.toFunctor.mapIso (i.toFunctor.strictInverseObjIso b)

/-- The base isomorphisms are natural with respect to a morphism `s` whose image under `i` is `f`,
conjugated by the chosen isomorphisms. -/
private theorem rezkBaseIso_naturality (sq : CommSq U i p V) {b b' : B} (f : b ⟶ b')
    (s : i.toFunctor.strictInverseObj b ⟶ i.toFunctor.strictInverseObj b')
    (hs : i.toFunctor.map s =
      (i.toFunctor.strictInverseObjIso b).hom ≫ f ≫ (i.toFunctor.strictInverseObjIso b').inv) :
    (rezkBaseIso i p U V sq b).inv ≫ p.toFunctor.map (U.toFunctor.map s) ≫
      (rezkBaseIso i p U V sq b').hom = V.toFunctor.map f := by
  have h := Functor.congr_hom (congrArg Cat.Hom.toFunctor sq.w) s
  simp only [Cat.Hom.comp_map] at h
  simp [rezkBaseIso, h, hs]

/-- Rezk's lifted object and isomorphism as a single dependent pair. -/
private noncomputable def rezkLift (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (b : B) : Σ x : X, U.toFunctor.obj (i.toFunctor.strictInverseObj b) ≅ x := by
  classical
  exact if _h : ∃ a, i.toFunctor.obj a = b then
      ⟨U.toFunctor.obj (i.toFunctor.strictInverseObj b), Iso.refl _⟩
    else ⟨Functor.IsIsofibration.chooseIsoLiftObj p.toFunctor (rezkBaseIso i p U V sq b),
      Functor.IsIsofibration.chooseIsoLift p.toFunctor (rezkBaseIso i p U V sq b)⟩

/-- Rezk's lifted object, normalized on the image of `i`. -/
private noncomputable abbrev rezkObj (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (b : B) : X :=
  (rezkLift i p U V sq b).1

/-- Rezk's lifted isomorphism, the identity on the image of `i`. -/
private noncomputable abbrev rezkIso (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (b : B) : U.toFunctor.obj (i.toFunctor.strictInverseObj b) ≅ rezkObj i p U V sq b :=
  (rezkLift i p U V sq b).2

/-- Rezk's lifted object agrees with the top functor on the image. -/
private theorem rezkObj_inclusion (sq : CommSq U i p V) [p.toFunctor.IsIsofibration]
    (hi : Function.Injective i.toFunctor.obj) (a : A) :
    rezkObj i p U V sq (i.toFunctor.obj a) = U.toFunctor.obj a := by
  unfold rezkObj rezkLift
  rw [dite_eq_left ⟨a, rfl⟩]
  exact congrArg U.toFunctor.obj (i.toFunctor.strictInverseObj_obj hi a)

/-- Rezk's lifted isomorphism lies over the base isomorphism. -/
private theorem rezkIso_hom (sq : CommSq U i p V) [p.toFunctor.IsIsofibration] (b : B) :
    p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b).hom (rezkIso i p U V sq b).hom := by
  classical
  unfold rezkObj rezkIso rezkLift
  by_cases h : ∃ a, i.toFunctor.obj a = b
  · rw [dite_eq_left h]
    have he := i.toFunctor.strictInverseObjIso_eq_eqToIso h
    have hb : p.toFunctor.obj (U.toFunctor.obj (i.toFunctor.strictInverseObj b)) =
        V.toFunctor.obj b :=
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.w) (i.toFunctor.strictInverseObj b)).trans
        (congrArg V.toFunctor.obj (i.toFunctor.obj_strictInverseObj_of_exists h))
    have h' : (rezkBaseIso i p U V sq b).hom = eqToHom hb := by
      unfold rezkBaseIso
      rw [he]
      simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, eqToHom_map, eqToHom_trans]
    rw [h']
    exact IsHomLift.id_lift_eqToHom_codomain (p := p.toFunctor) hb hb
  · rw [dite_eq_right h]
    exact Functor.IsIsofibration.chooseIsoLift_hom p.toFunctor (rezkBaseIso i p U V sq b)

/-- The conjugate by Rezk's lifted isomorphisms of the image of `s` lies over the image of `f`, if
the image of `s` under `i` is the conjugate of `f` by the chosen isomorphisms. -/
private theorem isHomLift_conj_rezkIso (sq : CommSq U i p V) [p.toFunctor.IsIsofibration] {b b' : B}
    (f : b ⟶ b') (s : i.toFunctor.strictInverseObj b ⟶ i.toFunctor.strictInverseObj b')
    (hs : i.toFunctor.map s =
      (i.toFunctor.strictInverseObjIso b).hom ≫ f ≫ (i.toFunctor.strictInverseObjIso b').inv) :
    p.toFunctor.IsHomLift (V.toFunctor.map f)
      ((rezkIso i p U V sq b).inv ≫ U.toFunctor.map s ≫ (rezkIso i p U V sq b').hom) := by
  have := rezkIso_hom i p U V sq b
  have := rezkIso_hom i p U V sq b'
  rw [← rezkBaseIso_naturality i p U V sq f s hs]
  infer_instance

/-- Rezk's lifted object lies strictly over the bottom functor. -/
private theorem rezkObj_over (sq : CommSq U i p V) [p.toFunctor.IsIsofibration] (b : B) :
    p.toFunctor.obj (rezkObj i p U V sq b) = V.toFunctor.obj b := by
  let _ : p.toFunctor.IsHomLift (rezkBaseIso i p U V sq b).hom (rezkIso i p U V sq b).hom :=
    rezkIso_hom i p U V sq b
  exact IsHomLift.codomain_eq p.toFunctor (rezkBaseIso i p U V sq b).hom
    (rezkIso i p U V sq b).hom

end

noncomputable section

variable {A B : Cat.{v, u}} (i : A ⟶ B) [i.toFunctor.IsEquivalence]
variable {X Y : Cat.{v, u}} (p : X ⟶ Y) (U : A ⟶ X) (V : B ⟶ Y)

/-- Rezk's lifted functor. -/
private noncomputable def rezkLiftFunctor (sq : CommSq U i p V) [p.toFunctor.IsIsofibration] :
    B ⥤ X :=
  (i.toFunctor.strictInverse ⋙ U.toFunctor).copyObj
    (rezkObj i p U V sq) (rezkIso i p U V sq)

/-- Rezk's lifted functor makes the lower triangle commute strictly. -/
private theorem rezkLiftFunctor_comp (sq : CommSq U i p V) [p.toFunctor.IsIsofibration] :
    rezkLiftFunctor i p U V sq ⋙ p.toFunctor = V.toFunctor := by
  refine Functor.ext (rezkObj_over i p U V sq) fun b b' f ↦ ?_
  -- By definition, `Functor.copyObj` conjugates by the lifted isomorphisms.
  have : p.toFunctor.IsHomLift (V.toFunctor.map f) ((rezkLiftFunctor i p U V sq).map f) :=
    isHomLift_conj_rezkIso i p U V sq f _ (i.toFunctor.map_strictInverse_map f)
  exact IsHomLift.fac' p.toFunctor (V.toFunctor.map f) ((rezkLiftFunctor i p U V sq).map f)

/-- Rezk's lifted functor makes the upper triangle commute strictly. -/
private theorem rezkLiftFunctor_inclusion_comp (sq : CommSq U i p V)
    [p.toFunctor.IsIsofibration] (hi : Function.Injective i.toFunctor.obj) :
    i.toFunctor ⋙ rezkLiftFunctor i p U V sq = U.toFunctor := by
  apply Functor.hext (fun a ↦ rezkObj_inclusion i p U V sq hi a)
  intro a a' f
  dsimp only [rezkLiftFunctor]
  -- Expose Rezk's formula on the image of `i`.
  change (rezkIso i p U V sq (i.toFunctor.obj a)).inv ≫
    U.toFunctor.map (i.toFunctor.strictInverse.map (i.toFunctor.map f)) ≫
      (rezkIso i p U V sq (i.toFunctor.obj a')).hom ≍ U.toFunctor.map f
  unfold rezkIso rezkObj rezkLift
  rw [dite_eq_left ⟨a, rfl⟩, dite_eq_left ⟨a', rfl⟩]
  dsimp only
  simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp]
  have hKU : (i.toFunctor ⋙ i.toFunctor.strictInverse) ⋙ U.toFunctor = 𝟭 A ⋙ U.toFunctor :=
    congrArg (fun k : A ⥤ A ↦ k ⋙ U.toFunctor) (i.toFunctor.comp_strictInverse hi)
  simpa using Functor.hcongr_hom hKU f

end

/-- A trivial cofibration has the left lifting property against every isofibration. -/
theorem hasLiftingProperty_of_trivialCofibration
    {A B X Y : Cat.{v, u}} (i : A ⟶ B) (p : X ⟶ Y)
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

/-- Every small category is cofibrant. -/
scoped instance isCofibrant (C : Cat.{v, v}) : IsCofibrant C := by
  rw [HomotopicalAlgebra.isCofibrant_iff, HomotopicalAlgebra.cofibration_iff]
  let _ : IsEmpty (⊥_ Cat.{v, v}) := Cat.isEmpty_of_isInitial initialIsInitial
  exact (mem_injectiveOnObjects_iff _).2 (Function.injective_of_subsingleton _)

/-- Every small category is fibrant. -/
scoped instance isFibrant (C : Cat.{v, v}) : IsFibrant C := by
  rw [isFibrant_iff_of_isTerminal (Cat.isTerminalDiscretePUnit.from C)
    Cat.isTerminalDiscretePUnit,
    HomotopicalAlgebra.fibration_iff]
  exact (mem_isofibrations_iff _).2
    (Functor.IsIsofibration.of_isDiscrete (D := Discrete PUnit) _)

end CategoryTheory.Cat.CanonicalModel
