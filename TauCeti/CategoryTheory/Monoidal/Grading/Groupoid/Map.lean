/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import TauCeti.CategoryTheory.Monoidal.Grading.Groupoid
public import TauCeti.CategoryTheory.Semisimple.Monoidal.Unit.Map
public import TauCeti.CategoryTheory.Skeletal.ZeroMorphisms

/-!
# Functoriality of the universal grading groupoid

A faithful monoidal functor `F : C ⥤ D` which sends simple objects to simple objects induces a
functor from the universal grading groupoid of `C` to that of `D`. The generators of the groupoid
are the simple classes `S` with a left unit and a right unit, and the generator of `S` is sent to
that of its image under `F`. The functor depends only on the isomorphism classes of the objects
`F.obj X` for `X` simple, and it is compatible with identities and composition. All these statements
are equalities of functors, and they need only zero morphisms in `C` and `D`.

So a monoidal equivalence `C ≌ D` induces an isomorphism between the universal grading groupoids:
the functors induced by its two directions are inverse to each other on the nose. In particular the
groupoid does not depend on the choice of a skeleton. That choice enters the construction, since its
generators are simple classes, which are objects of the skeleton of `C`, and its relations are
stated for their chosen representatives. The relation for arbitrary simple objects is
`TauCeti.UniversalGradingGroupoid.of_map_comp_of_iso`.

On the side of gradings, a grading of `D` pulls back to a grading of `C` along `F`. Suppose that `C`
and `D` are preadditive with kernels, that their tensor units are semisimple and that their tensor
products are additive in each variable. Then every simple class has a left and a right unit, hence a
universal degree, the induced functor sends the universal degree of `S` to that of its image, and
the pullback of gradings corresponds to composition with the induced functor.

## Main declarations

* `TauCeti.UniversalGradingGroupoid.map`: the functor induced by `F`, with
  `TauCeti.UniversalGradingGroupoid.map_id`, `TauCeti.UniversalGradingGroupoid.map_comp` and
  `TauCeti.UniversalGradingGroupoid.map_congr`;
* `TauCeti.UniversalGradingGroupoid.mapEquivalence`: the equivalence induced by a monoidal
  equivalence, and `TauCeti.UniversalGradingGroupoid.map_functor_comp_map_inverse`: it is an
  isomorphism, whose unit and counit are given by equalities of objects;
* `TauCeti.UniversalGradingGroupoid.skeletonEquivalence`: the universal grading groupoid of the
  skeleton of `C` is that of `C`;
* `TauCeti.GroupoidGrading.comap`: the pullback of a grading, with
  `TauCeti.GroupoidGrading.comap_id`, `TauCeti.GroupoidGrading.comap_comp` and
  `TauCeti.GroupoidGrading.comap_congr`, and `TauCeti.GroupoidGrading.comap_inverse_comap_functor`:
  the pullbacks along the two directions of a monoidal equivalence are inverse to each other;
* `TauCeti.GroupoidGrading.map_universal_map`: the image of the universal grading of `C` under the
  induced functor is the pullback of the universal grading of `D`;
* `TauCeti.GroupoidGrading.equivFunctor_comap`: naturality of the universal property.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*,
  [arXiv:1808.00323](https://arxiv.org/abs/1808.00323), §3.3, for the universal grading groupoid
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v₁ v₂ v₃ u₁ u₂ u₃ v' u'

namespace TauCeti

section Functoriality

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E] [MonoidalCategory E]

/-- The action of a faithful monoidal functor which sends simple objects to simple objects on the
generators of the universal grading groupoid: a simple class `S` with left unit `K` and right unit
`L` is sent to its image, whose left and right units are the images of `K` and `L`. -/
def UnitConstituent.mapHom (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) {K L : UnitConstituent C} (S : K ⟶ L) :
    K.map F hF ⟶ L.map F hF :=
  -- An arrow of generators is a simple class with the proofs that `K` and `L` are its units.
  ⟨S.val.map F hF, S.property.1.map F hF, S.property.2.map F hF⟩

/-- The simple class of the image of a generator is the image of its simple class. -/
@[simp]
theorem UnitConstituent.mapHom_val (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) {K L : UnitConstituent C} (S : K ⟶ L) :
    (mapHom F hF S).val = S.val.map F hF := (rfl)

namespace UniversalGradingGroupoid

open UnitConstituent (mapHom)

/-- The assignment on generators which defines `TauCeti.UniversalGradingGroupoid.map`. -/
private def mapPrefunctor (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) :
    UnitConstituent C ⥤q UniversalGradingGroupoid D where
  obj K := (of D).obj (K.map F hF)
  map S := (of D).map (mapHom F hF S)

private theorem mapPrefunctor_map_comp (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) {K L M : UnitConstituent C} (S : K ⟶ L)
    (T : L ⟶ M) (U : K ⟶ M) (f : U.val.repr ⟶ S.val.repr ⊗ T.val.repr) (hf : f ≠ 0) :
    (mapPrefunctor F hF).map S ≫ (mapPrefunctor F hF).map T = (mapPrefunctor F hF).map U :=
  have ⟨g, hg⟩ := SimpleClasses.exists_map_hom_ne_zero F hF hf
  of_map_comp (mapHom F hF S) (mapHom F hF T) (mapHom F hF U) g hg

/-- The functor between universal grading groupoids induced by a faithful monoidal functor `F` which
sends simple objects to simple objects. It sends the generator of a simple class with left unit `K`
and right unit `L` to the generator of its image under `F`, whose left and right units are the
images of `K` and `L`. -/
def map (F : C ⥤ D) [F.Monoidal] [F.Faithful] (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) :
    UniversalGradingGroupoid C ⥤ UniversalGradingGroupoid D :=
  lift (mapPrefunctor F hF) (mapPrefunctor_map_comp F hF)

section Map

variable (F : C ⥤ D) [F.Monoidal] [F.Faithful] (hF : ∀ (X : C) [Simple X], Simple (F.obj X))

/-- The induced functor acts on objects as `F` acts on unit constituents. -/
@[simp]
theorem map_obj_of_obj (K : UnitConstituent C) :
    (map F hF).obj ((of C).obj K) = (of D).obj (K.map F hF) :=
  lift_obj_of_obj (mapPrefunctor F hF) (mapPrefunctor_map_comp F hF) K

/-- The induced functor sends the generator of a simple class with left unit `K` and right unit `L`
to the generator of its image. -/
@[simp]
theorem map_map_of_map {K L : UnitConstituent C} (S : K ⟶ L) :
    (map F hF).map ((of C).map S) = eqToHom (map_obj_of_obj F hF K) ≫
      (of D).map (mapHom F hF S) ≫ eqToHom (map_obj_of_obj F hF L).symm :=
  lift_map_of_map (mapPrefunctor F hF) (mapPrefunctor_map_comp F hF) S

/-- Two functors which send every simple object to isomorphic objects induce the same functor
between universal grading groupoids. The isomorphisms need neither be natural nor compatible with
the monoidal structures. -/
theorem map_congr {F G : C ⥤ D} [F.Monoidal] [F.Faithful] [G.Monoidal] [G.Faithful]
    (i : ∀ (X : C) [Simple X], Nonempty (F.obj X ≅ G.obj X))
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) (hG : ∀ (X : C) [Simple X], Simple (G.obj X)) :
    map F hF = map G hG := by
  have hS (S : SimpleClasses C) : S.map F hF = S.map G hG := S.map_congr (i S.repr).some hF hG
  have hK (K : UnitConstituent C) : K.map F hF = K.map G hG := K.map_congr (i K.repr).some hF hG
  refine functor_ext (fun K ↦ ?_) fun {K L} S ↦ ?_
  · rw [map_obj_of_obj, map_obj_of_obj, hK]
  · rw [map_map_of_map, map_map_of_map, of_map_congr (mapHom F hF S) (mapHom G hG S) (hS S.val)
      (hK K) (hK L)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

variable (C) in
/-- The identity functor induces the identity. -/
@[simp]
theorem map_id (h : ∀ (X : C) [Simple X], Simple ((𝟭 C).obj X)) : map (𝟭 C) h = 𝟭 _ := by
  refine functor_ext (fun K ↦ ?_) fun {K L} S ↦ ?_
  · simp only [map_obj_of_obj, UnitConstituent.map_id, Functor.id_obj]
  · simp only [map_map_of_map, Functor.id_map]
    rw [of_map_congr (mapHom (𝟭 C) h S) S (S.val.map_id h) (K.map_id h) (L.map_id h)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- A composite functor induces the composite of the induced functors. -/
theorem map_comp (G : D ⥤ E) [G.Monoidal] [G.Faithful]
    (hG : ∀ (X : D) [Simple X], Simple (G.obj X)) :
    map (F ⋙ G) (fun X _ ↦ have := hF X; hG (F.obj X)) = map F hF ⋙ map G hG := by
  refine functor_ext (fun K ↦ ?_) fun {K L} S ↦ ?_
  · simp only [Functor.comp_obj, map_obj_of_obj, UnitConstituent.map_map]
  · simp only [Functor.comp_map, map_map_of_map, Functor.map_comp, eqToHom_map, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc]
    rw [of_map_congr (mapHom (F ⋙ G) _ S) (mapHom G hG (mapHom F hF S))
      (S.val.map_map F G hF hG).symm (K.map_map F G hF hG).symm (L.map_map F G hF hG).symm]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Map

section Equivalence

variable (e : C ≌ D)

omit [HasZeroMorphisms D] [MonoidalCategory D] in
/-- The functor of an equivalence followed by its inverse induces the identity, for any monoidal
structure on the composite. -/
@[simp]
theorem map_functor_comp_inverse [(e.functor ⋙ e.inverse).Monoidal]
    (h : ∀ (X : C) [Simple X], Simple ((e.functor ⋙ e.inverse).obj X)) :
    map (e.functor ⋙ e.inverse) h = 𝟭 _ := by
  rw [map_congr (fun X _ ↦ ⟨e.unitIso.symm.app X⟩) h fun X _ ↦ ‹Simple X›, map_id]

omit [HasZeroMorphisms C] [MonoidalCategory C] in
/-- The inverse of an equivalence followed by its functor induces the identity, for any monoidal
structure on the composite. -/
@[simp]
theorem map_inverse_comp_functor [(e.inverse ⋙ e.functor).Monoidal]
    (h : ∀ (X : D) [Simple X], Simple ((e.inverse ⋙ e.functor).obj X)) :
    map (e.inverse ⋙ e.functor) h = 𝟭 _ := by
  rw [map_congr (fun X _ ↦ ⟨e.counitIso.app X⟩) h fun X _ ↦ ‹Simple X›, map_id]

/-- The functors between universal grading groupoids induced by the two directions of an equivalence
are inverse to each other: this is the composite on the side of `C`. Both directions are assumed to
be monoidal, but no compatibility between the two monoidal structures is needed. -/
@[simp]
theorem map_functor_comp_map_inverse [e.functor.Monoidal] [e.inverse.Monoidal] :
    map e.functor (fun X _ ↦ simple_obj e.functor X) ⋙
      map e.inverse (fun X _ ↦ simple_obj e.inverse X) = 𝟭 _ := by
  rw [← map_comp, map_functor_comp_inverse]

/-- The functors between universal grading groupoids induced by the two directions of an equivalence
are inverse to each other: this is the composite on the side of `D`. Both directions are assumed to
be monoidal, but no compatibility between the two monoidal structures is needed. -/
@[simp]
theorem map_inverse_comp_map_functor [e.functor.Monoidal] [e.inverse.Monoidal] :
    map e.inverse (fun X _ ↦ simple_obj e.inverse X) ⋙
      map e.functor (fun X _ ↦ simple_obj e.functor X) = 𝟭 _ := by
  rw [← map_comp, map_inverse_comp_functor]

/-- The functors induced by the two directions of an equivalence cancel on objects, on the side of
`C`. -/
@[simp]
theorem map_inverse_obj_map_functor_obj [e.functor.Monoidal] [e.inverse.Monoidal]
    (x : UniversalGradingGroupoid C) :
    (map e.inverse fun X _ ↦ simple_obj e.inverse X).obj
      ((map e.functor fun X _ ↦ simple_obj e.functor X).obj x) = x :=
  Functor.congr_obj (map_functor_comp_map_inverse e) x

/-- The functors induced by the two directions of an equivalence cancel on objects, on the side of
`D`. -/
@[simp]
theorem map_functor_obj_map_inverse_obj [e.functor.Monoidal] [e.inverse.Monoidal]
    (y : UniversalGradingGroupoid D) :
    (map e.functor fun X _ ↦ simple_obj e.functor X).obj
      ((map e.inverse fun X _ ↦ simple_obj e.inverse X).obj y) = y :=
  Functor.congr_obj (map_inverse_comp_map_functor e) y

/-- The functors induced by the two directions of an equivalence cancel on morphisms, on the side of
`C`, up to the identifications of the objects. -/
@[simp]
theorem map_inverse_map_map_functor_map [e.functor.Monoidal] [e.inverse.Monoidal]
    {x y : UniversalGradingGroupoid C} (f : x ⟶ y) :
    (map e.inverse fun X _ ↦ simple_obj e.inverse X).map
      ((map e.functor fun X _ ↦ simple_obj e.functor X).map f) =
        eqToHom (map_inverse_obj_map_functor_obj e x) ≫ f ≫
          eqToHom (map_inverse_obj_map_functor_obj e y).symm :=
  Functor.congr_hom (map_functor_comp_map_inverse e) f

/-- The functors induced by the two directions of an equivalence cancel on morphisms, on the side of
`D`, up to the identifications of the objects. -/
@[simp]
theorem map_functor_map_map_inverse_map [e.functor.Monoidal] [e.inverse.Monoidal]
    {x y : UniversalGradingGroupoid D} (f : x ⟶ y) :
    (map e.functor fun X _ ↦ simple_obj e.functor X).map
      ((map e.inverse fun X _ ↦ simple_obj e.inverse X).map f) =
        eqToHom (map_functor_obj_map_inverse_obj e x) ≫ f ≫
          eqToHom (map_functor_obj_map_inverse_obj e y).symm :=
  Functor.congr_hom (map_inverse_comp_map_functor e) f

/-- **Transport of the universal grading groupoid**: an equivalence of categories whose functor is
monoidal induces an equivalence of universal grading groupoids. It is the equivalence underlying an
isomorphism of categories, given by
`TauCeti.UniversalGradingGroupoid.map_functor_comp_map_inverse` and
`TauCeti.UniversalGradingGroupoid.map_inverse_comp_map_functor`. -/
def mapEquivalence [e.functor.Monoidal] :
    UniversalGradingGroupoid C ≌ UniversalGradingGroupoid D :=
  letI := e.inverseMonoidal
  IsoCat.toEquivalence
    { functor := map e.functor fun X _ ↦ simple_obj e.functor X
      inverse := map e.inverse fun X _ ↦ simple_obj e.inverse X
      unit_eq := (map_functor_comp_map_inverse e).symm
      counit_eq := map_inverse_comp_map_functor e }

/-- The functor of the induced equivalence is the functor induced by `e.functor`. -/
@[simp]
theorem mapEquivalence_functor [e.functor.Monoidal] :
    (mapEquivalence e).functor = map e.functor fun X _ ↦ simple_obj e.functor X := (rfl)

/-- The inverse of the induced equivalence is the functor induced by `e.inverse`, for any monoidal
structure on `e.inverse`. -/
@[simp]
theorem mapEquivalence_inverse [e.functor.Monoidal] [i : e.inverse.Monoidal] :
    (mapEquivalence e).inverse = map e.inverse fun X _ ↦ simple_obj e.inverse X :=
  -- The two sides use two monoidal structures on `e.inverse`.
  @map_congr _ _ _ _ _ _ _ _ e.inverse e.inverse e.inverseMonoidal inferInstance i inferInstance
    (fun _ _ ↦ ⟨.refl _⟩) (fun X _ ↦ simple_obj e.inverse X) fun X _ ↦ simple_obj e.inverse X

/-- The functor of the induced equivalence followed by its inverse is equal to the identity. -/
theorem mapEquivalence_functor_comp_inverse [e.functor.Monoidal] :
    (mapEquivalence e).functor ⋙ (mapEquivalence e).inverse = 𝟭 _ := by
  let := e.inverseMonoidal
  rw [mapEquivalence_functor, mapEquivalence_inverse, map_functor_comp_map_inverse]

/-- The inverse of the induced equivalence followed by its functor is equal to the identity. -/
theorem mapEquivalence_inverse_comp_functor [e.functor.Monoidal] :
    (mapEquivalence e).inverse ⋙ (mapEquivalence e).functor = 𝟭 _ := by
  let := e.inverseMonoidal
  rw [mapEquivalence_functor, mapEquivalence_inverse, map_inverse_comp_map_functor]

/-- The unit of the induced equivalence is the isomorphism defined by an equality of functors. -/
theorem mapEquivalence_unitIso [e.functor.Monoidal] :
    (mapEquivalence e).unitIso = eqToIso (mapEquivalence_functor_comp_inverse e).symm := (rfl)

/-- The counit of the induced equivalence is the isomorphism defined by an equality of functors. -/
theorem mapEquivalence_counitIso [e.functor.Monoidal] :
    (mapEquivalence e).counitIso = eqToIso (mapEquivalence_inverse_comp_functor e) := (rfl)

/-- The components of the unit of the induced equivalence are given by equalities of objects. -/
@[simp]
theorem mapEquivalence_unitIso_hom_app [e.functor.Monoidal] (x : UniversalGradingGroupoid C) :
    (mapEquivalence e).unitIso.hom.app x =
      eqToHom (Functor.congr_obj (mapEquivalence_functor_comp_inverse e).symm x) := by
  rw [mapEquivalence_unitIso, eqToIso.hom, eqToHom_app]

/-- The components of the inverse of the unit of the induced equivalence are given by equalities of
objects. -/
@[simp]
theorem mapEquivalence_unitIso_inv_app [e.functor.Monoidal] (x : UniversalGradingGroupoid C) :
    (mapEquivalence e).unitIso.inv.app x =
      eqToHom (Functor.congr_obj (mapEquivalence_functor_comp_inverse e) x) := by
  rw [mapEquivalence_unitIso, eqToIso.inv, eqToHom_app]

/-- The components of the counit of the induced equivalence are given by equalities of objects. -/
@[simp]
theorem mapEquivalence_counitIso_hom_app [e.functor.Monoidal] (y : UniversalGradingGroupoid D) :
    (mapEquivalence e).counitIso.hom.app y =
      eqToHom (Functor.congr_obj (mapEquivalence_inverse_comp_functor e) y) := by
  rw [mapEquivalence_counitIso, eqToIso.hom, eqToHom_app]

/-- The components of the inverse of the counit of the induced equivalence are given by equalities
of objects. -/
@[simp]
theorem mapEquivalence_counitIso_inv_app [e.functor.Monoidal] (y : UniversalGradingGroupoid D) :
    (mapEquivalence e).counitIso.inv.app y =
      eqToHom (Functor.congr_obj (mapEquivalence_inverse_comp_functor e).symm y) := by
  rw [mapEquivalence_counitIso, eqToIso.inv, eqToHom_app]

end Equivalence

variable (C) in
/-- **Independence of the skeleton**: the universal grading groupoid of the skeleton of `C`, with
the transported monoidal structure, is equivalent to that of `C`. Any other skeleton of `C` can be
treated in the same way, by `TauCeti.UniversalGradingGroupoid.mapEquivalence`. -/
def skeletonEquivalence :
    UniversalGradingGroupoid (Skeleton C) ≌ UniversalGradingGroupoid C :=
  mapEquivalence (CategoryTheory.skeletonEquivalence C)

variable (C) in
/-- The equivalence between the universal grading groupoids of the skeleton of `C` and of `C` is
the one induced by `CategoryTheory.skeletonEquivalence C`. -/
theorem skeletonEquivalence_def :
    skeletonEquivalence C = mapEquivalence (CategoryTheory.skeletonEquivalence C) := (rfl)

end UniversalGradingGroupoid

namespace GroupoidGrading

variable {G : Type u'} [Category.{v'} G]

/-- The **pullback** of a grading of `D` along a faithful monoidal functor `F : C ⥤ D` which sends
simple objects to simple objects: the degree of a simple class is the degree of its image. -/
def comap (d : GroupoidGrading D G) (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) : GroupoidGrading C G where
  source S := d.source (S.map F hF)
  target S := d.target (S.map F hF)
  degree S := d.degree (S.map F hF)
  exists_degree_eq _ _ _ _ hf :=
    have ⟨g, hg⟩ := SimpleClasses.exists_map_hom_ne_zero F hF hf
    d.exists_degree_eq _ _ _ g hg

section Comap

variable (d : GroupoidGrading D G) (F : C ⥤ D) [F.Monoidal] [F.Faithful]
  (hF : ∀ (X : C) [Simple X], Simple (F.obj X))

/-- The source of a degree in the pullback is the source of the degree of the image. -/
@[simp]
theorem comap_source (S : SimpleClasses C) :
    (d.comap F hF).source S = d.source (S.map F hF) := (rfl)

/-- The target of a degree in the pullback is the target of the degree of the image. -/
@[simp]
theorem comap_target (S : SimpleClasses C) :
    (d.comap F hF).target S = d.target (S.map F hF) := (rfl)

/-- The degree of a simple class in the pullback is the degree of its image. -/
@[simp]
theorem comap_degree (S : SimpleClasses C) :
    (d.comap F hF).degree S = eqToHom (comap_source d F hF S) ≫ d.degree (S.map F hF) ≫
      eqToHom (comap_target d F hF S).symm :=
  -- By definition the left side is `d.degree (S.map F hF)`, and both `eqToHom`s are identities.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Pullback along a functor commutes with taking the image under a functor of the targets. -/
theorem comap_map {H : Type*} [Category* H] (P : G ⥤ H) :
    (d.map P).comap F hF = (d.comap F hF).map P := by
  refine ext (fun S ↦ ?_) (fun S ↦ ?_) fun S ↦ ?_
  · simp only [comap_source, map_source]
  · simp only [comap_target, map_target]
  · simp only [comap_degree, map_degree, Functor.map_comp, eqToHom_map, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc]

/-- The pullbacks along two functors which send every simple object to isomorphic objects are equal.
The isomorphisms need neither be natural nor compatible with the monoidal structures. -/
theorem comap_congr {F F' : C ⥤ D} [F.Monoidal] [F.Faithful] [F'.Monoidal] [F'.Faithful]
    (i : ∀ (X : C) [Simple X], Nonempty (F.obj X ≅ F'.obj X))
    (hF : ∀ (X : C) [Simple X], Simple (F.obj X)) (hF' : ∀ (X : C) [Simple X], Simple (F'.obj X)) :
    d.comap F hF = d.comap F' hF' := by
  have hS (S : SimpleClasses C) : S.map F hF = S.map F' hF' := S.map_congr (i S.repr).some hF hF'
  refine ext (fun S ↦ ?_) (fun S ↦ ?_) fun S ↦ ?_
  · rw [comap_source, comap_source, hS]
  · rw [comap_target, comap_target, hS]
  · rw [comap_degree, comap_degree, d.degree_congr (hS S)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The pullback along the identity functor is the original grading. -/
@[simp]
theorem comap_id (h : ∀ (X : D) [Simple X], Simple ((𝟭 D).obj X)) : d.comap (𝟭 D) h = d := by
  refine ext (fun S ↦ ?_) (fun S ↦ ?_) fun S ↦ ?_
  · simp only [comap_source, SimpleClasses.map_id]
  · simp only [comap_target, SimpleClasses.map_id]
  · rw [comap_degree, d.degree_congr (S.map_id h)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The pullback along a composite functor is the iterated pullback. -/
theorem comap_comp (d : GroupoidGrading E G) (P : D ⥤ E) [P.Monoidal] [P.Faithful]
    (hP : ∀ (X : D) [Simple X], Simple (P.obj X)) :
    d.comap (F ⋙ P) (fun X _ ↦ have := hF X; hP (F.obj X)) = (d.comap P hP).comap F hF := by
  refine ext (fun S ↦ ?_) (fun S ↦ ?_) fun S ↦ ?_
  · simp only [comap_source, SimpleClasses.map_map]
  · simp only [comap_target, SimpleClasses.map_map]
  · simp only [comap_degree, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rw [d.degree_congr (S.map_map F P hF hP)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Comap

section Equivalence

variable (e : C ≌ D)

omit [HasZeroMorphisms D] [MonoidalCategory D] in
/-- The pullback along the functor of an equivalence followed by its inverse is the original
grading, for any monoidal structure on the composite. -/
@[simp]
theorem comap_functor_comp_inverse (d : GroupoidGrading C G) [(e.functor ⋙ e.inverse).Monoidal]
    (h : ∀ (X : C) [Simple X], Simple ((e.functor ⋙ e.inverse).obj X)) :
    d.comap (e.functor ⋙ e.inverse) h = d := by
  rw [d.comap_congr (fun X _ ↦ ⟨e.unitIso.symm.app X⟩) h fun X _ ↦ ‹Simple X›, comap_id]

omit [HasZeroMorphisms C] [MonoidalCategory C] in
/-- The pullback along the inverse of an equivalence followed by its functor is the original
grading, for any monoidal structure on the composite. -/
@[simp]
theorem comap_inverse_comp_functor (d : GroupoidGrading D G) [(e.inverse ⋙ e.functor).Monoidal]
    (h : ∀ (X : D) [Simple X], Simple ((e.inverse ⋙ e.functor).obj X)) :
    d.comap (e.inverse ⋙ e.functor) h = d := by
  rw [d.comap_congr (fun X _ ↦ ⟨e.counitIso.app X⟩) h fun X _ ↦ ‹Simple X›, comap_id]

/-- Pulling a grading back along the inverse of an equivalence and then along its functor gives the
original grading. Both directions are assumed to be monoidal, but no compatibility between the two
monoidal structures is needed. -/
@[simp]
theorem comap_inverse_comap_functor (d : GroupoidGrading C G) [e.functor.Monoidal]
    [e.inverse.Monoidal] :
    (d.comap e.inverse fun X _ ↦ simple_obj e.inverse X).comap e.functor
      (fun X _ ↦ simple_obj e.functor X) = d := by
  rw [← comap_comp, comap_functor_comp_inverse]

/-- Pulling a grading back along the functor of an equivalence and then along its inverse gives the
original grading. Both directions are assumed to be monoidal, but no compatibility between the two
monoidal structures is needed. -/
@[simp]
theorem comap_functor_comap_inverse (d : GroupoidGrading D G) [e.functor.Monoidal]
    [e.inverse.Monoidal] :
    (d.comap e.functor fun X _ ↦ simple_obj e.functor X).comap e.inverse
      (fun X _ ↦ simple_obj e.inverse X) = d := by
  rw [← comap_comp, comap_inverse_comp_functor]

end Equivalence

end GroupoidGrading

end Functoriality

namespace GroupoidGrading

open UniversalGradingGroupoid

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasKernels C] [MonoidalCategory C]
  [MonoidalPreadditive C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasKernels D]
  [MonoidalCategory D] [MonoidalPreadditive D] (F : C ⥤ D) [F.Monoidal] [F.Faithful]
  (hF : ∀ (X : C) [Simple X], Simple (F.obj X))

/-- Suppose that `C` and `D` are preadditive with kernels, that their tensor units are semisimple
and that their tensor products are additive in each variable. Then the functor induced by `F` sends
the universal degree of a simple class to the universal degree of its image: the image of the
universal grading of `C` is the pullback of the universal grading of `D`. -/
theorem map_universal_map (h1 : IsSemisimpleObject (𝟙_ C)) (h1' : IsSemisimpleObject (𝟙_ D)) :
    (universal h1).map (UniversalGradingGroupoid.map F hF) = (universal h1').comap F hF := by
  refine ext (fun S ↦ ?_) (fun S ↦ ?_) fun S ↦ ?_
  · simp only [map_source, comap_source, universal_source, map_obj_of_obj,
      SimpleClasses.leftUnit_map h1 h1']
  · simp only [map_target, comap_target, universal_target, map_obj_of_obj,
      SimpleClasses.rightUnit_map h1 h1']
  · simp only [map_degree, comap_degree, universal_degree, map_map_of_map, Functor.map_comp,
      eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rw [of_map_congr (UnitConstituent.mapHom F hF (S.toHom h1)) ((S.map F hF).toHom h1') (by simp)
      (S.leftUnit_map h1 h1' F hF).symm (S.rightUnit_map h1 h1' F hF).symm]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- **Naturality of the universal property**: suppose that `C` and `D` are preadditive with kernels,
that their tensor units are semisimple and that their tensor products are additive in each variable.
Then the functor defined by the pullback of a grading along `F` is the composite of the functor
induced by `F` with the functor defined by the grading. -/
theorem equivFunctor_comap {G : Type u'} [Groupoid.{v'} G] (h1 : IsSemisimpleObject (𝟙_ C))
    (h1' : IsSemisimpleObject (𝟙_ D)) (d : GroupoidGrading D G) :
    equivFunctor h1 (d.comap F hF) = UniversalGradingGroupoid.map F hF ⋙ equivFunctor h1' d := by
  have h : d.comap F hF =
      (universal h1).map (UniversalGradingGroupoid.map F hF ⋙ equivFunctor h1' d) := by
    simp only [GroupoidGrading.map_comp, map_universal_map F hF h1 h1', ← comap_map,
      map_universal_equivFunctor]
  rw [h, equivFunctor_map_universal]

end GroupoidGrading

end TauCeti
