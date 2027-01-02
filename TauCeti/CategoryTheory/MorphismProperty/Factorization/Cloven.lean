/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Endofunctor.Pointed
public import TauCeti.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

import TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Cloven maps of a functorial factorization

Let `F` be a functorial factorization `f = i_f ≫ p_f` with middle object `Z f`. A cloven left map is
a map `f : X ⟶ Y` with a section `s : Y ⟶ Z f` of `p_f` such that `f ≫ s = i_f`; a cloven right map
is a map `g : X ⟶ Y` with a retraction `r : Z g ⟶ X` of `i_g` such that `r ≫ g = p_g`. These are the
coalgebras for the copointed endofunctor of first factors and the algebras for the pointed
endofunctor of second factors.

A cloven left map has a chosen lift against every cloven right map, natural in both. It follows that
the factorization belongs to a weak factorization system if and only if all its first factors admit
the structure of a cloven left map and all its second factors that of a cloven right map. The two
classes of the system are then the maps that admit such a structure.

A cloven left map can be composed with a map that lifts against the second factor of the composite,
in particular with every map of the left class of a weak factorization system to which `F` belongs,
and dually.

## Main definitions

* `FunctorialFactorizationData.ClovenLeft`, `FunctorialFactorizationData.ClovenRight`: the
  categories of cloven left and right maps.
* `FunctorialFactorizationData.clovenLeftMaps`, `FunctorialFactorizationData.clovenRightMaps`: the
  classes of maps that admit a structure of a cloven left or right map.
* `FunctorialFactorizationData.clovenLift`: the lift of a cloven left map against a cloven right
  map.
* `FunctorialFactorizationData.ClovenLeft.comp`, `FunctorialFactorizationData.ClovenRight.comp`:
  the cloven structures on composites.

## Main results

* `FunctorialFactorizationData.clovenLeftMaps_eq`, `FunctorialFactorizationData.clovenRightMaps_eq`:
  if the factors belong to the two classes of a weak factorization system, these classes consist of
  the maps that admit a cloven structure.
* `FunctorialFactorizationData.isWeakFactorizationSystem_clovenMaps`,
  `FunctorialFactorizationData.exists_isWeakFactorizationSystem_iff`: the characterization of the
  factorizations that belong to a weak factorization system.

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, Journal of Topology
  13 (2020), 59-76, Definition 2.8, Lemma 2.12 and Lemma 3.1.
* J. Rosický and W. Tholen, *Lax factorization algebras*, Journal of Pure and Applied Algebra
  175 (2002), 355-382, Theorem 2.4.
-/

public section

universe v u

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R)

/-- The category of cloven left maps of a functorial factorization: maps `f : X ⟶ Y` with a section
`s : Y ⟶ Z f` of the second factor `p_f` such that `f ≫ s = i_f`. They are the coalgebras for the
copointed endofunctor of first factors. -/
abbrev ClovenLeft : Type _ := CopointedEndofunctor.Coalgebra F.lFun F.copoint

/-- The category of cloven right maps of a functorial factorization: maps `g : X ⟶ Y` with a
retraction `r : Z g ⟶ X` of the first factor `i_g` such that `r ≫ g = p_g`. They are the algebras
for the pointed endofunctor of second factors. -/
abbrev ClovenRight : Type _ := PointedEndofunctor.Algebra F.rFun F.point

variable {F}

namespace ClovenLeft

/-- The section of the second factor that belongs to a cloven left map. -/
def sectionMap (A : F.ClovenLeft) : A.obj.right ⟶ F.Z.obj A.obj := A.str.right

@[simp]
lemma str_right (A : F.ClovenLeft) : A.str.right = A.sectionMap := (rfl)

@[simp]
lemma str_left (A : F.ClovenLeft) : A.str.left = 𝟙 A.obj.left := by
  have h := congrArg Arrow.Hom.left A.counit
  rw [Arrow.comp_left, copoint_app_left, Arrow.id_left] at h
  -- `rw` cannot remove the identity: it is that of `A.obj.left`, which is the source
  -- `(F.lFun.obj A.obj).left` of the first factor only by unfolding `lFun`.
  exact (Category.comp_id _).symm.trans h

@[reassoc (attr := simp)]
lemma sectionMap_p (A : F.ClovenLeft) : A.sectionMap ≫ F.p.app A.obj = 𝟙 A.obj.right := by
  simpa [-CopointedEndofunctor.Coalgebra.counit] using congrArg Arrow.Hom.right A.counit

@[reassoc (attr := simp)]
lemma hom_sectionMap (A : F.ClovenLeft) : A.obj.hom ≫ A.sectionMap = F.i.app A.obj := by
  simpa using A.str.w.symm

/-- A morphism of cloven left maps commutes with the sections. -/
@[reassoc (attr := simp)]
lemma sectionMap_naturality {A B : F.ClovenLeft} (φ : A ⟶ B) :
    A.sectionMap ≫ F.Z.map φ.f = φ.f.right ≫ B.sectionMap := by
  simpa [-CopointedEndofunctor.Coalgebra.Hom.comm] using congrArg Arrow.Hom.right φ.comm

variable (F) in
/-- The cloven left map given by a map `f` and a section `s` of its second factor with
`f ≫ s = i_f`. -/
-- Exposed since the statement of `ofSection_sectionMap` needs the value of the underlying arrow.
@[expose]
def ofSection {X Y : C} (f : X ⟶ Y) (s : Y ⟶ F.Z.obj (.mk f))
    (hom_s : f ≫ s = F.i.app (.mk f)) (s_p : s ≫ F.p.app (.mk f) = 𝟙 Y) :
    F.ClovenLeft where
  obj := .mk f
  str := CategoryTheory.Arrow.homMk (𝟙 X) s (by simp [hom_s])
  counit := by
    -- `Arrow.homMk` has the endpoint `F.lFun.obj (Arrow.mk f)` here only by unfolding `lFun`, so
    -- `simp` cannot compute its components; the two terms below are checked by that unfolding.
    ext
    · rw [Arrow.comp_left, copoint_app_left]
      exact Category.comp_id (𝟙 X)
    · rw [Arrow.comp_right, copoint_app_right]
      exact s_p

section

variable {X Y : C} (f : X ⟶ Y) (s : Y ⟶ F.Z.obj (.mk f))
  (hom_s : f ≫ s = F.i.app (.mk f)) (s_p : s ≫ F.p.app (.mk f) = 𝟙 Y)

@[simp]
lemma ofSection_obj : (ofSection F f s hom_s s_p).obj = .mk f := rfl

@[simp]
lemma ofSection_sectionMap : (ofSection F f s hom_s s_p).sectionMap = s := (rfl)

end

/-- A cloven left map is determined by its underlying map and its section. -/
@[simp]
lemma ofSection_hom_sectionMap (A : F.ClovenLeft) :
    ofSection F A.obj.hom A.sectionMap A.hom_sectionMap A.sectionMap_p = A := by
  have h := A.str_left
  cases A
  -- The components of the structure map of `ofSection` are by definition `𝟙 _` and the section,
  -- which is the component `A.str.right`.
  exact (CopointedEndofunctor.Coalgebra.mk.injEq ..).mpr
    ⟨rfl, heq_of_eq (Arrow.hom_ext _ _ h.symm rfl)⟩

/-- A square that commutes with the sections is a morphism of cloven left maps. -/
def homMk {A B : F.ClovenLeft} (φ : A.obj ⟶ B.obj)
    (h : A.sectionMap ≫ F.Z.map φ = φ.right ≫ B.sectionMap) : A ⟶ B where
  f := φ
  comm := by ext <;> simp [h]

@[simp]
lemma homMk_f {A B : F.ClovenLeft} (φ : A.obj ⟶ B.obj)
    (h : A.sectionMap ≫ F.Z.map φ = φ.right ≫ B.sectionMap) : (homMk φ h).f = φ := (rfl)

section Comp

variable (A : F.ClovenLeft) {Y : C} (g : A.obj.right ⟶ Y)

/-- The square `(𝟙, g)` from a cloven left map `f` to its composite `f ≫ g`. -/
def compSquare : A.obj ⟶ .mk (A.obj.hom ≫ g) := CategoryTheory.Arrow.homMk (𝟙 _) g

@[simp]
lemma compSquare_left : (A.compSquare g).left = 𝟙 A.obj.left := (rfl)

@[simp]
lemma compSquare_right : (A.compSquare g).right = g := (rfl)

/-- The square whose lift is the section of the composite `f ≫ g`. -/
lemma compSquare_commSq :
    CommSq (A.sectionMap ≫ F.Z.map (A.compSquare g)) g (F.p.app (.mk (A.obj.hom ≫ g))) (𝟙 Y) :=
  ⟨by simp⟩

variable [(A.compSquare_commSq g).HasLift]

/-- The composite `f ≫ g` of a cloven left map `f` with a map `g`, as a cloven left map, if the
square `compSquare_commSq` from `g` to the second factor of `f ≫ g` has a lift. This holds if `g`
has the left lifting property against that factor; so if `F` is a factorization of a weak
factorization system, it holds for every `g` in the left class, by `hasLiftingProperty_of_wfs`. -/
-- Exposed since the statement of `comp_sectionMap` needs the value of the underlying arrow.
@[expose]
noncomputable def comp : F.ClovenLeft :=
  ofSection F (A.obj.hom ≫ g) (A.compSquare_commSq g).lift
    (by simp [← F.i.naturality, -NatTrans.naturality]) (A.compSquare_commSq g).fac_right

@[simp]
lemma comp_obj : (A.comp g).obj = .mk (A.obj.hom ≫ g) := rfl

/-- The section of the composite extends the section of the cloven left map. -/
@[reassoc (attr := simp)]
lemma comp_sectionMap :
    g ≫ (A.comp g).sectionMap = A.sectionMap ≫ F.Z.map (A.compSquare g) :=
  (A.compSquare_commSq g).fac_left

/-- The square `(𝟙, g)` is a morphism from a cloven left map to its composite with `g`. -/
noncomputable def compHom : A ⟶ A.comp g := homMk (A.compSquare g) (A.comp_sectionMap g).symm

@[simp]
lemma compHom_f : (A.compHom g).f = A.compSquare g := (rfl)

end Comp

end ClovenLeft

namespace ClovenRight

/-- The retraction of the first factor that belongs to a cloven right map. -/
def retractionMap (B : F.ClovenRight) : F.Z.obj B.obj ⟶ B.obj.left := B.str.left

@[simp]
lemma str_left (B : F.ClovenRight) : B.str.left = B.retractionMap := (rfl)

@[simp]
lemma str_right (B : F.ClovenRight) : B.str.right = 𝟙 B.obj.right := by
  have h := congrArg Arrow.Hom.right B.unit
  rw [Arrow.comp_right, point_app_right, Arrow.id_right] at h
  -- `rw` cannot remove the identity: it is that of `B.obj.right`, which is the target
  -- `(F.rFun.obj B.obj).right` of the second factor only by unfolding `rFun`.
  exact (Category.id_comp _).symm.trans h

@[reassoc (attr := simp)]
lemma i_retractionMap (B : F.ClovenRight) : F.i.app B.obj ≫ B.retractionMap = 𝟙 B.obj.left := by
  simpa [-PointedEndofunctor.Algebra.unit] using congrArg Arrow.Hom.left B.unit

@[reassoc (attr := simp)]
lemma retractionMap_hom (B : F.ClovenRight) : B.retractionMap ≫ B.obj.hom = F.p.app B.obj := by
  simpa using B.str.w

/-- A morphism of cloven right maps commutes with the retractions. -/
@[reassoc (attr := simp)]
lemma retractionMap_naturality {A B : F.ClovenRight} (φ : A ⟶ B) :
    F.Z.map φ.f ≫ B.retractionMap = A.retractionMap ≫ φ.f.left := by
  simpa [-PointedEndofunctor.Algebra.Hom.comm] using congrArg Arrow.Hom.left φ.comm

variable (F) in
/-- The cloven right map given by a map `g` and a retraction `r` of its first factor with
`r ≫ g = p_g`. -/
-- Exposed since the statement of `ofRetraction_retractionMap` needs the value of the underlying
-- arrow.
@[expose]
def ofRetraction {X Y : C} (g : X ⟶ Y) (r : F.Z.obj (.mk g) ⟶ X)
    (i_r : F.i.app (.mk g) ≫ r = 𝟙 X) (r_hom : r ≫ g = F.p.app (.mk g)) :
    F.ClovenRight where
  obj := .mk g
  str := CategoryTheory.Arrow.homMk r (𝟙 Y) (by simp [r_hom])
  unit := by
    -- `Arrow.homMk` has the endpoint `F.rFun.obj (Arrow.mk g)` here only by unfolding `rFun`, so
    -- `simp` cannot compute its components; the two terms below are checked by that unfolding.
    ext
    · rw [Arrow.comp_left, point_app_left]
      exact i_r
    · rw [Arrow.comp_right, point_app_right]
      exact Category.comp_id (𝟙 Y)

section

variable {X Y : C} (g : X ⟶ Y) (r : F.Z.obj (.mk g) ⟶ X)
  (i_r : F.i.app (.mk g) ≫ r = 𝟙 X) (r_hom : r ≫ g = F.p.app (.mk g))

@[simp]
lemma ofRetraction_obj : (ofRetraction F g r i_r r_hom).obj = .mk g := rfl

@[simp]
lemma ofRetraction_retractionMap : (ofRetraction F g r i_r r_hom).retractionMap = r := (rfl)

end

/-- A cloven right map is determined by its underlying map and its retraction. -/
@[simp]
lemma ofRetraction_hom_retractionMap (B : F.ClovenRight) :
    ofRetraction F B.obj.hom B.retractionMap B.i_retractionMap B.retractionMap_hom = B := by
  have h := B.str_right
  cases B
  -- The components of the structure map of `ofRetraction` are by definition the retraction, which
  -- is the component `B.str.left`, and `𝟙 _`.
  exact (PointedEndofunctor.Algebra.mk.injEq ..).mpr
    ⟨rfl, heq_of_eq (Arrow.hom_ext _ _ rfl h.symm)⟩

/-- A square that commutes with the retractions is a morphism of cloven right maps. -/
def homMk {A B : F.ClovenRight} (φ : A.obj ⟶ B.obj)
    (h : F.Z.map φ ≫ B.retractionMap = A.retractionMap ≫ φ.left) : A ⟶ B where
  f := φ
  comm := by ext <;> simp [h]

@[simp]
lemma homMk_f {A B : F.ClovenRight} (φ : A.obj ⟶ B.obj)
    (h : F.Z.map φ ≫ B.retractionMap = A.retractionMap ≫ φ.left) : (homMk φ h).f = φ := (rfl)

section Comp

variable (B : F.ClovenRight) {X : C} (f : X ⟶ B.obj.left)

/-- The square `(f, 𝟙)` to a cloven right map `g` from its composite `f ≫ g`. -/
def compSquare : CategoryTheory.Arrow.mk (f ≫ B.obj.hom) ⟶ B.obj :=
  CategoryTheory.Arrow.homMk f (𝟙 _)

@[simp]
lemma compSquare_left : (B.compSquare f).left = f := (rfl)

@[simp]
lemma compSquare_right : (B.compSquare f).right = 𝟙 B.obj.right := (rfl)

/-- The square whose lift is the retraction of the composite `f ≫ g`. -/
lemma compSquare_commSq :
    CommSq (𝟙 X) (F.i.app (.mk (f ≫ B.obj.hom))) f
      (F.Z.map (B.compSquare f) ≫ B.retractionMap) :=
  ⟨by simp [← F.i.naturality_assoc, -NatTrans.naturality_assoc]⟩

variable [(B.compSquare_commSq f).HasLift]

/-- The composite `f ≫ g` of a cloven right map `g` with a map `f`, as a cloven right map, if the
square `compSquare_commSq` from the first factor of `f ≫ g` to `f` has a lift. This holds if `f` has
the right lifting property against that factor; so if `F` is a factorization of a weak factorization
system, it holds for every `f` in the right class, by `hasLiftingProperty_of_wfs`. -/
-- Exposed since the statement of `comp_retractionMap_comp` needs the value of the underlying arrow.
@[expose]
noncomputable def comp : F.ClovenRight :=
  ofRetraction F (f ≫ B.obj.hom) (B.compSquare_commSq f).lift (B.compSquare_commSq f).fac_left (by
    rw [(B.compSquare_commSq f).fac_right_assoc, Category.assoc, retractionMap_hom]
    simp)

@[simp]
lemma comp_obj : (B.comp f).obj = .mk (f ≫ B.obj.hom) := rfl

/-- The retraction of the composite lifts the retraction of the cloven right map. -/
@[reassoc (attr := simp)]
lemma comp_retractionMap_comp :
    (B.comp f).retractionMap ≫ f = F.Z.map (B.compSquare f) ≫ B.retractionMap :=
  (B.compSquare_commSq f).fac_right

/-- The square `(f, 𝟙)` is a morphism to a cloven right map from its composite with `f`. -/
noncomputable def compHom : B.comp f ⟶ B :=
  homMk (B.compSquare f) (B.comp_retractionMap_comp f).symm

@[simp]
lemma compHom_f : (B.compHom f).f = B.compSquare f := (rfl)

end Comp

end ClovenRight

/-- The lift of a cloven left map against a cloven right map: the section, followed by the map of
middle objects, followed by the retraction. -/
def clovenLift (A : F.ClovenLeft) (B : F.ClovenRight) (φ : A.obj ⟶ B.obj) :
    Arrow.LiftStruct φ where
  l := A.sectionMap ≫ F.Z.map φ ≫ B.retractionMap
  fac_left := by simp [← F.i.naturality_assoc, -NatTrans.naturality_assoc]
  fac_right := by simp

@[simp]
lemma clovenLift_l (A : F.ClovenLeft) (B : F.ClovenRight) (φ : A.obj ⟶ B.obj) :
    (clovenLift A B φ).l = A.sectionMap ≫ F.Z.map φ ≫ B.retractionMap := (rfl)

/-- The lifts of cloven left maps against cloven right maps are natural in both. -/
lemma clovenLift_naturality {A A' : F.ClovenLeft} {B B' : F.ClovenRight} (a : A' ⟶ A)
    (φ : A.obj ⟶ B.obj) (b : B ⟶ B') :
    a.f.right ≫ (clovenLift A B φ).l ≫ b.f.left = (clovenLift A' B' (a.f ≫ φ ≫ b.f)).l := by
  simp

variable (F)

/-- The class of maps that admit the structure of a cloven left map. -/
def clovenLeftMaps : MorphismProperty C := fun _ Y f ↦
  ∃ s : Y ⟶ F.Z.obj (.mk f), f ≫ s = F.i.app (.mk f) ∧ s ≫ F.p.app (.mk f) = 𝟙 Y

/-- The class of maps that admit the structure of a cloven right map. -/
def clovenRightMaps : MorphismProperty C := fun X _ g ↦
  ∃ r : F.Z.obj (.mk g) ⟶ X, F.i.app (.mk g) ≫ r = 𝟙 X ∧ r ≫ g = F.p.app (.mk g)

variable {F} in
/-- Membership in `clovenLeftMaps`, in terms of a section of the second factor. -/
lemma clovenLeftMaps_iff {X Y : C} {f : X ⟶ Y} :
    F.clovenLeftMaps f ↔ ∃ s : Y ⟶ F.Z.obj (.mk f),
      f ≫ s = F.i.app (.mk f) ∧ s ≫ F.p.app (.mk f) = 𝟙 Y := Iff.rfl

variable {F} in
/-- Membership in `clovenRightMaps`, in terms of a retraction of the first factor. -/
lemma clovenRightMaps_iff {X Y : C} {g : X ⟶ Y} :
    F.clovenRightMaps g ↔ ∃ r : F.Z.obj (.mk g) ⟶ X,
      F.i.app (.mk g) ≫ r = 𝟙 X ∧ r ≫ g = F.p.app (.mk g) := Iff.rfl

variable {F} in
/-- The underlying map of a cloven left map admits the structure of a cloven left map. -/
@[simp]
lemma ClovenLeft.clovenLeftMaps_hom (A : F.ClovenLeft) : F.clovenLeftMaps A.obj.hom :=
  ⟨A.sectionMap, A.hom_sectionMap, A.sectionMap_p⟩

variable {F} in
/-- The underlying map of a cloven right map admits the structure of a cloven right map. -/
@[simp]
lemma ClovenRight.clovenRightMaps_hom (B : F.ClovenRight) : F.clovenRightMaps B.obj.hom :=
  ⟨B.retractionMap, B.i_retractionMap, B.retractionMap_hom⟩

variable {F} in
/-- The class `clovenLeftMaps` is the image of the forgetful functor of cloven left maps. -/
lemma clovenLeftMaps_iff_exists_obj_eq {X Y : C} {f : X ⟶ Y} :
    F.clovenLeftMaps f ↔ ∃ A : F.ClovenLeft, A.obj = .mk f where
  mp := fun ⟨s, h, h'⟩ ↦ ⟨.ofSection F f s h h', rfl⟩
  mpr := fun ⟨A, h⟩ ↦ by
    have := A.clovenLeftMaps_hom
    rwa [h] at this

variable {F} in
/-- The class `clovenRightMaps` is the image of the forgetful functor of cloven right maps. -/
lemma clovenRightMaps_iff_exists_obj_eq {X Y : C} {g : X ⟶ Y} :
    F.clovenRightMaps g ↔ ∃ B : F.ClovenRight, B.obj = .mk g where
  mp := fun ⟨r, h, h'⟩ ↦ ⟨.ofRetraction F g r h h', rfl⟩
  mpr := fun ⟨B, h⟩ ↦ by
    have := B.clovenRightMaps_hom
    rwa [h] at this

/-- Maps that admit the structure of a cloven left map have the left lifting property against maps
that admit the structure of a cloven right map. -/
lemma clovenLeftMaps_le_llp : F.clovenLeftMaps ≤ F.clovenRightMaps.llp := by
  rintro X Y f ⟨s, h, h'⟩ X' Y' g ⟨r, k, k'⟩
  rw [Arrow.hasLiftingProperty_iff]
  exact fun φ ↦ ⟨clovenLift (.ofSection F f s h h') (.ofRetraction F g r k k') φ⟩

/-- A map with the left lifting property against its own second factor admits the structure of a
cloven left map. -/
lemma clovenLeftMaps_of_hasLiftingProperty {X Y : C} (f : X ⟶ Y)
    [HasLiftingProperty f (F.p.app (.mk f))] : F.clovenLeftMaps f :=
  have sq : CommSq (F.i.app (.mk f)) f (F.p.app (.mk f)) (𝟙 Y) := ⟨by simp⟩
  ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A map with the right lifting property against its own first factor admits the structure of a
cloven right map. -/
lemma clovenRightMaps_of_hasLiftingProperty {X Y : C} (g : X ⟶ Y)
    [HasLiftingProperty (F.i.app (.mk g)) g] : F.clovenRightMaps g :=
  have sq : CommSq (𝟙 X) (F.i.app (.mk g)) g (F.p.app (.mk g)) := ⟨by simp⟩
  ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A map that admits the structure of a cloven left map is a retract of its first factor, so it
belongs to every class of maps that contains the first factors and is stable under retracts. -/
lemma clovenLeftMaps_le {W : MorphismProperty C} [W.IsStableUnderRetracts]
    (hi : ∀ f, W (F.i.app f)) : F.clovenLeftMaps ≤ W := fun X _ f ⟨s, h, h'⟩ ↦
  W.of_retract (g := F.i.app (CategoryTheory.Arrow.mk f))
    { i := CategoryTheory.Arrow.homMk (𝟙 X) s (by simp [h])
      r := CategoryTheory.Arrow.homMk (𝟙 X) (F.p.app (CategoryTheory.Arrow.mk f)) } (hi _)

/-- A map that admits the structure of a cloven right map is a retract of its second factor, so it
belongs to every class of maps that contains the second factors and is stable under retracts. -/
lemma clovenRightMaps_le {W : MorphismProperty C} [W.IsStableUnderRetracts]
    (hp : ∀ f, W (F.p.app f)) : F.clovenRightMaps ≤ W := fun _ Y g ⟨r, h, h'⟩ ↦
  W.of_retract (g := F.p.app (CategoryTheory.Arrow.mk g))
    { i := CategoryTheory.Arrow.homMk (F.i.app (CategoryTheory.Arrow.mk g)) (𝟙 Y)
      r := CategoryTheory.Arrow.homMk r (𝟙 Y) (by simp [h']) } (hp _)

instance : F.clovenLeftMaps.IsStableUnderRetracts where
  of_retract {X Y X' Y' f g} h := fun ⟨s, hs, hs'⟩ ↦ by
    refine ⟨h.i.right ≫ s ≫ F.Z.map h.r, ?_, by simp [reassoc_of% hs']⟩
    rw [← h.i_w_assoc, reassoc_of% hs, ← F.i.naturality, Arrow.leftFunc_map,
      h.retract_left_assoc]
    exact Category.id_comp _

instance : F.clovenRightMaps.IsStableUnderRetracts where
  of_retract {X Y X' Y' f g} h := fun ⟨r, hr, hr'⟩ ↦ by
    refine ⟨F.Z.map h.i ≫ r ≫ h.r.left, by
      simp [← F.i.naturality_assoc, -NatTrans.naturality_assoc, reassoc_of% hr], ?_⟩
    rw [Category.assoc, Category.assoc, h.r_w, reassoc_of% hr']
    simp

section

variable {L' R' : MorphismProperty C} [IsWeakFactorizationSystem L' R']
  (hi : ∀ f, L' (F.i.app f)) (hp : ∀ f, R' (F.p.app f))

include hi hp

/-- If the first and second factors of a functorial factorization belong to the left and right class
of a weak factorization system, then the left class consists of the maps that admit the structure of
a cloven left map. For the two classes of the factorization itself, `hi` and `hp` are `F.hi` and
`F.hp`. -/
theorem clovenLeftMaps_eq : F.clovenLeftMaps = L' := by
  have := isStableUnderRetracts_left_of_wfs L' R'
  refine le_antisymm (F.clovenLeftMaps_le hi) fun X Y f hf ↦ ?_
  have := hasLiftingProperty_of_wfs f (F.p.app (.mk f)) hf (hp _)
  exact F.clovenLeftMaps_of_hasLiftingProperty f

/-- If the first and second factors of a functorial factorization belong to the left and right class
of a weak factorization system, then the right class consists of the maps that admit the structure
of a cloven right map. For the two classes of the factorization itself, `hi` and `hp` are `F.hi` and
`F.hp`. -/
theorem clovenRightMaps_eq : F.clovenRightMaps = R' := by
  have := isStableUnderRetracts_right_of_wfs R' L'
  refine le_antisymm (F.clovenRightMaps_le hp) fun X Y g hg ↦ ?_
  have := hasLiftingProperty_of_wfs (F.i.app (.mk g)) g (hi _) hg
  exact F.clovenRightMaps_of_hasLiftingProperty g

end

/-- If all first factors admit the structure of a cloven left map and all second factors that of a
cloven right map, then the maps that admit such structures form a weak factorization system. -/
theorem isWeakFactorizationSystem_clovenMaps (hi : ∀ f, F.clovenLeftMaps (F.i.app f))
    (hp : ∀ f, F.clovenRightMaps (F.p.app f)) :
    IsWeakFactorizationSystem F.clovenLeftMaps F.clovenRightMaps :=
  have : HasFactorization F.clovenLeftMaps F.clovenRightMaps :=
    ⟨fun f ↦ ⟨{ F.factorizationData f with hi := hi (.mk f), hp := hp (.mk f) }⟩⟩
  .mk' _ _ fun i p hi hp ↦ F.clovenLeftMaps_le_llp i hi p hp

/-- A functorial factorization belongs to a weak factorization system if and only if all its first
factors admit the structure of a cloven left map and all its second factors that of a cloven right
map. By `clovenLeftMaps_eq` and `clovenRightMaps_eq` the two classes are then `clovenLeftMaps` and
`clovenRightMaps`. -/
theorem exists_isWeakFactorizationSystem_iff :
    (∃ L' R' : MorphismProperty C, IsWeakFactorizationSystem L' R' ∧
      (∀ f, L' (F.i.app f)) ∧ ∀ f, R' (F.p.app f)) ↔
    (∀ f, F.clovenLeftMaps (F.i.app f)) ∧ ∀ f, F.clovenRightMaps (F.p.app f) where
  mp := fun ⟨_, _, _, hi, hp⟩ ↦
    ⟨F.clovenLeftMaps_eq hi hp ▸ hi, F.clovenRightMaps_eq hi hp ▸ hp⟩
  mpr := fun ⟨hi, hp⟩ ↦ ⟨_, _, F.isWeakFactorizationSystem_clovenMaps hi hp, hi, hp⟩

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
