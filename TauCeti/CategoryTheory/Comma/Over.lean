/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Yoneda
import TauCeti.CategoryTheory.Category.Basic

/-!
# Isomorphisms and base change of objects over a base

An isomorphism in `Over X` is an isomorphism of the underlying objects. Mathlib records this
for comma categories (`CategoryTheory.Comma.instIsIsoLeft`) and for arrow categories
(`CategoryTheory.Arrow.isIso_left`), but `Over X` is a `def` rather than an abbreviation for
a comma category, so instance search does not see through it to the comma statement. This file
supplies the missing `Over` form, which lets `infer_instance` discharge `IsIso φ.left` goals
that otherwise have to name the forgetful functor by hand.

Base change `Over.pullback f` along `f : T ⟶ S` sends a morphism `g : A ⟶ B` over `S` to the
induced morphism `A ×_S T ⟶ B ×_S T`, which is the pullback of `g` along the projection
`B ×_S T ⟶ B`. For `f : X ⟶ S` and `g : S' ⟶ S`, the two base changes of `X` to an object
`T` over `S'` agree, `T ×_{S'} (S' ×_S X) ≅ T ×_S X` (`pullbackRightPullbackFstIso`), naturally in
`T`.

Factorization through a morphism `i` over `S` can be checked after base change whenever the
projection to the source has the left lifting property against the underlying morphism of `i`,
for instance when it is a strong epimorphism and `i` is a monomorphism (Mathlib's
`StrongEpi.llp`). The factorization is obtained from `CommSq.lift`.

## Main declarations

* `CategoryTheory.Over.isIso_left`: the underlying morphism of an isomorphism over a base is
  an isomorphism.
* `CategoryTheory.Over.hom_commSq`: a morphism in a slice category commutes with the structure
  morphisms and the identity of the base.
* `CategoryTheory.Over.isIso_of_isIso_left`: a morphism over a base whose underlying morphism is
  an isomorphism is an isomorphism.
* `CategoryTheory.Over.yoneda_map_app_left`: the underlying morphism of a point after applying
  a Yoneda map in the slice category is the composite of the underlying morphisms.
* `CategoryTheory.Over.mapMkIso`: an object `Z` over `S` is the image under `Over.map p` of
  `Over.mk a`, for a lift `a` of its structure morphism through `p : S' ⟶ S`, with its forward
  morphism `Over.homMk (𝟙 Z.left)` (`CategoryTheory.Over.mapMkIso_hom`), and
  `CategoryTheory.Over.mapObjMkIdHom` its forward morphism for the identity lift.
* `CategoryTheory.Over.mapCompOfHom`: for `p : Z' ⟶ Z` over `U`, the identification of
  `Over.map Z'.hom` with `Over.map p.left ⋙ Over.map Z.hom`.
* `CategoryTheory.Over.map_obj_hom_of_comp`: a lift of a structure map remains a lift
  after composing to the base.
* `CategoryTheory.Over.preservesLimitsOfShape_map`: `Over.map y` preserves connected limits.
* `CategoryTheory.Over.Hom.exists_comp_eq_iff`: a morphism over `S` factors through another one
  exactly when the underlying morphisms do. More precisely, the lifts of a morphism along another
  one in the category of objects over `S` are the lifts of the underlying morphism
  (`CategoryTheory.Over.Hom.liftEquiv`).
* `CategoryTheory.Over.isPullback_pullback_map_left`: base change of a morphism over `S` is a
  pullback of it.
* `CategoryTheory.Over.exists_comp_pullback_map_eq_iff`: factorization through a morphism `i`
  can be checked after base change if the projection to the source has the left lifting property
  against `i.left`.
* `CategoryTheory.Over.map_left_op_map_hom_op`: for a presheaf of types `F` on `C`, restricting
  a section of `F` over `S` to `Y` and then along a morphism `Z ⟶ Y` over `S` is restricting it
  to `Z`.
* `CategoryTheory.Over.pullbackRightPullbackFstIso_inv_comp_pullback_map`: the identification
  `T ×_S X ≅ T ×_{S'} (S' ×_S X)` is natural in `T` over `S'`.
* `CategoryTheory.Over.mapSection`: a section of a presheaf on `Over S` over `T` restricts to a
  section of its restriction along `Over.map T.hom`.
* `CategoryTheory.isPullback_overPost_iff`: for `F : C ⥤ D` and `X : C`, a square in
  `Over (F.obj X)` with a side `(Over.post F).map snd` is a pullback square exactly when the
  underlying square in `D` is.
* `CategoryTheory.Over.postHomMk`: for `F` full, a morphism `F.obj a ⟶ B.left` regarded as a
  morphism of `Over (F.obj X)` out of the image under `Over.post F` of an object over `X`.
* `CategoryTheory.Over.baseChangeSliceFunctor`: for `p : S' ⟶ S` admitting pullbacks and
  `U` over `S`, a map to the pullback of `U` along `p` goes to its composite with the
  projection to `U`.
-/

public section

open CategoryTheory.Limits

universe w' w v u

namespace CategoryTheory

namespace Over

/-- Evaluating a Yoneda map in a slice category composes the underlying morphisms. -/
theorem yoneda_map_app_left {C : Type u} [Category.{v} C] {S : C}
    {T : (Over S)ᵒᵖ} {A B : Over S} (g : A ⟶ B) (x : T.unop ⟶ A) :
    ((yoneda.map g).app T x).left = x.left ≫ g.left := by
  simp only [yoneda_map_app, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk, Over.comp_left]

/-- A lift of a structure map remains a lift after composing the base maps. -/
theorem map_obj_hom_of_comp {C : Type u} [Category.{v} C] {S S' T : C}
    {r : S' ⟶ T} {q : T ⟶ S} {p : S' ⟶ S} (hq : r ≫ q = p)
    {Z : Over T} {a : Z.left ⟶ S'} (ha : a ≫ r = Z.hom) :
    a ≫ p = ((Over.map q).obj Z).hom :=
  Category.comp_eq_of_comp_eq ha hq (Over.map_obj_hom (f := q) (U := Z)).symm

/-- Composition with a morphism `y : Y ⟶ X`, as a functor from `Over Y` to `Over X`, preserves
connected limits, for instance pullbacks. -/
instance preservesLimitsOfShape_map {C : Type u} [Category.{v} C] {J : Type w} [Category.{w'} J]
    [IsConnected J] {X Y : C} (y : Y ⟶ X) : PreservesLimitsOfShape J (Over.map y) := by
  have : PreservesLimitsOfShape J (Over.map y ⋙ Over.forget X) := by
    rw [Over.mapForget_eq]
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves (Over.map y) (Over.forget X)

/-- A commutative square with a side over `S` remains commutative after composing to `S`. -/
theorem Hom.comp_hom_eq_of_comm {C : Type u} [Category.{v} C] {S A B : C}
    {X Y : Over S} (f : X ⟶ Y) {x : A ⟶ X.left} {i : A ⟶ B} {y : B ⟶ Y.left}
    (w : x ≫ f.left = i ≫ y) : x ≫ X.hom = i ≫ y ≫ Y.hom := by
  calc
    x ≫ X.hom = (x ≫ f.left) ≫ Y.hom := by rw [Category.assoc, Over.w]
    _ = i ≫ y ≫ Y.hom := by rw [w, Category.assoc]

/-- A factorization through the underlying map of a slice morphism agrees over the base. -/
theorem Hom.comp_hom_eq_of_comp_left_eq {C : Type u} [Category.{v} C] {S A : C}
    {X Y : Over S} (f : X ⟶ Y) {x : A ⟶ X.left} {y : A ⟶ Y.left}
    (w : x ≫ f.left = y) : x ≫ X.hom = y ≫ Y.hom := by
  exact (f.comp_hom_eq_of_comm (i := 𝟙 A) (w.trans (Category.id_comp y).symm)).trans
    (Category.id_comp _)

/-- The lifts of `y : Z ⟶ Y` along `f : X ⟶ Y` in the category of objects over `S` are the lifts of
the underlying morphism of `y` along that of `f`. -/
def Hom.liftEquiv {C : Type u} [Category.{v} C] {S : C} {X Y Z : Over S} (f : X ⟶ Y) (y : Z ⟶ Y) :
    {x : Z ⟶ X // x ≫ f = y} ≃ {l : Z.left ⟶ X.left // l ≫ f.left = y.left} where
  toFun x := ⟨x.val.left, by rw [← Over.comp_left, x.property]⟩
  invFun l := ⟨Over.homMk l.val ((f.comp_hom_eq_of_comp_left_eq l.property).trans (Over.w y)),
    Over.OverMorphism.ext ((Over.comp_left _ _).trans l.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem Hom.liftEquiv_apply_val {C : Type u} [Category.{v} C] {S : C} {X Y Z : Over S}
    (f : X ⟶ Y) (y : Z ⟶ Y) (x : {x : Z ⟶ X // x ≫ f = y}) :
    (f.liftEquiv y x).val = x.val.left :=
  (rfl)

@[simp]
theorem Hom.liftEquiv_symm_apply_val_left {C : Type u} [Category.{v} C] {S : C} {X Y Z : Over S}
    (f : X ⟶ Y) (y : Z ⟶ Y) (l : {l : Z.left ⟶ X.left // l ≫ f.left = y.left}) :
    ((f.liftEquiv y).symm l).val.left = l.val :=
  (rfl)

/-- **Factorization over a base.** A morphism `y : Z ⟶ Y` over `S` factors through `f : X ⟶ Y` over
`S` exactly when its underlying morphism factors through that of `f`. -/
theorem Hom.exists_comp_eq_iff {C : Type u} [Category.{v} C] {S : C} {X Y Z : Over S}
    (f : X ⟶ Y) (y : Z ⟶ Y) :
    (∃ g : Z ⟶ X, g ≫ f = y) ↔ ∃ g : Z.left ⟶ X.left, g ≫ f.left = y.left :=
  nonempty_subtype.symm.trans ((f.liftEquiv y).nonempty_congr.trans nonempty_subtype)

/-- A morphism in a slice category forms a commutative square with the structure morphisms and the
identity of the base. -/
theorem hom_commSq {C : Type u} [Category.{v} C] {S : C} (G H : Over S) (f : G ⟶ H) :
    CommSq f.left G.hom H.hom (𝟙 S) :=
  CommSq.mk (by rw [Over.w f, Category.comp_id])

/-- The underlying morphism of an isomorphism in `Over X` is an isomorphism. -/
instance isIso_left {T : Type u} [Category.{v} T] {X : T} {f g : Over X} (φ : f ⟶ g)
    [IsIso φ] : IsIso φ.left :=
  (Over.forget X).map_isIso φ

/-- A morphism in `Over X` is an isomorphism if its underlying morphism is an isomorphism. -/
theorem isIso_of_isIso_left {T : Type u} [Category.{v} T] {X : T} {f g : Over X} (φ : f ⟶ g)
    [IsIso φ.left] : IsIso φ :=
  have : IsIso ((Over.forget X).map φ) := by rw [Over.forget_map]; infer_instance
  isIso_of_reflects_iso φ (Over.forget X)

/-- An object `Z` over `S` is the image under `Over.map p` of `Over.mk a`, for a lift
`a : Z.left ⟶ S'` of its structure morphism through `p : S' ⟶ S`. -/
def mapMkIso {T : Type u} [Category.{v} T] {S S' : T} {p : S' ⟶ S} {Z : Over S}
    (a : Z.left ⟶ S') (ha : a ≫ p = Z.hom) : (Over.map p).obj (Over.mk a) ≅ Z :=
  Over.isoMk (Iso.refl Z.left) (by simp [ha])

/-- The forward morphism of `mapMkIso` is the morphism over `S` given by the identity of
`Z.left`. -/
theorem mapMkIso_hom {T : Type u} [Category.{v} T] {S S' : T} {p : S' ⟶ S} {Z : Over S}
    (a : Z.left ⟶ S') (ha : a ≫ p = Z.hom) :
    (mapMkIso a ha).hom =
      Over.homMk (U := (Over.map p).obj (Over.mk a)) (𝟙 Z.left) (by simp [ha]) := by
  ext
  simp [mapMkIso]

/-- The isomorphism `mapMkIso` is the identity on underlying objects. -/
@[simp]
theorem mapMkIso_hom_left {T : Type u} [Category.{v} T] {S S' : T} {p : S' ⟶ S} {Z : Over S}
    (a : Z.left ⟶ S') (ha : a ≫ p = Z.hom) : (mapMkIso a ha).hom.left = 𝟙 Z.left := by
  simp [mapMkIso]

/-- The inverse of `mapMkIso` is the identity on underlying objects. -/
@[simp]
theorem mapMkIso_inv_left {T : Type u} [Category.{v} T] {S S' : T} {p : S' ⟶ S} {Z : Over S}
    (a : Z.left ⟶ S') (ha : a ≫ p = Z.hom) : (mapMkIso a ha).inv.left = 𝟙 Z.left := by
  simp [mapMkIso]

/-- The forward morphism of `mapMkIso` for the identity lift: the morphism
`(Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ⟶ Z` of `Over U` whose underlying morphism is the
identity of `Z.left`. -/
abbrev mapObjMkIdHom {T : Type u} [Category.{v} T] {U : T} (Z : Over U) :
    (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ⟶ Z :=
  (mapMkIso (𝟙 Z.left) (Category.id_comp Z.hom)).hom

/-- For `p : Z' ⟶ Z` in `Over U`, the identification of `Over.map Z'.hom` with the composite of
`Over.map p.left` and `Over.map Z.hom`. -/
abbrev mapCompOfHom {T : Type u} [Category.{v} T] {U : T} {Z Z' : Over U} (p : Z' ⟶ Z) :
    Over.map Z'.hom ≅ Over.map p.left ⋙ Over.map Z.hom :=
  Over.mapCongr Z'.hom (p.left ≫ Z.hom) (Over.w p).symm ≪≫ Over.mapComp p.left Z.hom

/-- Base change along `f : T ⟶ S` of a morphism `g : A ⟶ B` over `S` is the pullback of `g.left`
along the projection `B ×_S T ⟶ B`: the square formed by `A ×_S T ⟶ B ×_S T`, the two first
projections and `g.left` is cartesian. -/
theorem isPullback_pullback_map_left {C : Type u} [Category.{v} C] {S T : C} (f : T ⟶ S)
    [HasPullbacksAlong f] {A B : Over S} (g : A ⟶ B) :
    IsPullback ((Over.pullback f).map g).left (pullback.fst A.hom f) (pullback.fst B.hom f)
      g.left := by
  refine IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback B.hom f).flip
  simpa using (IsPullback.of_hasPullback A.hom f).flip

/-- The identification `T ×_S X ≅ T ×_{S'} (S' ×_S X)` of the two base changes of `f : X ⟶ S` to
an object `T` over `S'`, where `T` lies over `S` through `g : S' ⟶ S`, commutes with the morphisms
induced by a morphism `φ : T ⟶ T'` over `S'`. -/
@[reassoc]
theorem pullbackRightPullbackFstIso_inv_comp_pullback_map {C : Type u} [Category.{v} C]
    {S S' X : C} (f : X ⟶ S) (g : S' ⟶ S) [HasPullbacksAlong f]
    [HasPullbacksAlong (pullback.fst g f)] {T T' : Over S'} (φ : T ⟶ T') :
    (pullbackRightPullbackFstIso g f T.hom).inv ≫ ((Over.pullback (pullback.fst g f)).map φ).left =
      ((Over.pullback f).map ((Over.map g).map φ)).left ≫
        (pullbackRightPullbackFstIso g f T'.hom).inv := by
  apply pullback.hom_ext
  · simp
  · apply pullback.hom_ext
    · simp
    · simp

/-- A morphism `f : Z ⟶ Y` over `S` factors through `i : X ⟶ Y` if and only if its base change
along `p` does, provided the projection `Z ×_S S' ⟶ Z` has the left lifting property against
`i.left`. This holds when that projection is a strong epimorphism and `i` is a monomorphism. -/
theorem exists_comp_pullback_map_eq_iff {C : Type u} [Category.{v} C]
    {S S' : C} (p : S' ⟶ S) [HasPullbacksAlong p]
    {X Y Z : Over S} (i : X ⟶ Y) (f : Z ⟶ Y)
    [HasLiftingProperty (pullback.fst Z.hom p) i.left] :
    (∃ g : (Over.pullback p).obj Z ⟶ (Over.pullback p).obj X,
      g ≫ (Over.pullback p).map i = (Over.pullback p).map f) ↔
      ∃ g : Z ⟶ X, g ≫ i = f := by
  constructor
  · rintro ⟨g, hg⟩
    have sq : CommSq (g.left ≫ pullback.fst X.hom p) (pullback.fst Z.hom p) i.left f.left := by
      constructor
      simpa using congr(($hg).left ≫ pullback.fst Y.hom p)
    refine ⟨Over.homMk sq.lift ?_, ?_⟩
    · simpa only [Category.assoc, i.w, f.w] using congr($(sq.fac_right) ≫ Y.hom)
    · ext1
      simpa only [comp_left, homMk_left] using sq.fac_right
  · rintro ⟨g, rfl⟩
    exact ⟨(Over.pullback p).map g, ((Over.pullback p).map_comp g i).symm⟩

/-- For a presheaf of types `F` on `C` and a morphism `f : Z ⟶ Y` over `S`, restricting a section
`z` of `F` over `S` to `Y` and then along `f.left` is restricting it to `Z`. -/
lemma map_left_op_map_hom_op {C : Type u} [Category.{v} C] {S : C} (F : Cᵒᵖ ⥤ Type w)
    {Y Z : Over S} (f : Z ⟶ Y) (z : F.obj (Opposite.op S)) :
    F.map f.left.op (F.map Y.hom.op z) = F.map Z.hom.op z := by
  rw [← Functor.map_comp_apply, ← op_comp, Over.w]

/-- A section `ξ` of a presheaf `F` on `Over S` over an object `T` restricts to every object
`(Over.map T.hom).obj T'` for `T'` over `T.left`, along the morphism `T'` itself; these
restrictions form a section of the presheaf `(Over.map T.hom).op ⋙ F` on `Over T.left`. -/
def mapSection {C : Type u} [Category.{v} C] {S : C} (F : (Over S)ᵒᵖ ⥤ Type*) {T : Over S}
    (ξ : F.obj (Opposite.op T)) : ((Over.map T.hom).op ⋙ F).sections where
  val T' := F.map (Over.homMk T'.unop.hom : (Over.map T.hom).obj T'.unop ⟶ T).op ξ
  property {T₁ T₂} f := by
    dsimp
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 3
    ext
    simp

/-- The section `mapSection F ξ` over `T'` is the restriction of `ξ` along `T'`. -/
@[simp]
lemma mapSection_coe {C : Type u} [Category.{v} C] {S : C} (F : (Over S)ᵒᵖ ⥤ Type*) {T : Over S}
    (ξ : F.obj (Opposite.op T)) (T' : (Over T.left)ᵒᵖ) :
    (mapSection F ξ).val T' =
      F.map (Over.homMk T'.unop.hom : (Over.map T.hom).obj T'.unop ⟶ T).op ξ :=
  (rfl)

end Over

section OverPost

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (F : C ⥤ D) {X : C}

/-- A square in `Over (F.obj X)` with a side `(Over.post F).map snd` is a pullback square exactly
when the underlying square in `D` is. -/
lemma isPullback_overPost_iff {A B : Over (F.obj X)} {f : A ⟶ B} {a b : Over X}
    {g : (Over.post F).obj a ⟶ B} {fst : (Over.post F).obj b ⟶ A} {snd : b ⟶ a} :
    IsPullback fst ((Over.post F).map snd) f g ↔
      IsPullback fst.left (F.map snd.left) f.left g.left := by
  refine ⟨fun h ↦ h.map (Over.forget _), fun h ↦ IsPullback.of_map (Over.forget _) ?_ h⟩
  ext
  exact h.w

variable {F}

/-- A pullback square in `D` with sides `F.map snd` and `g.left`, for `g : (Over.post F).obj a ⟶ B`
in `Over (F.obj X)`, lifts to a pullback square in `Over (F.obj X)`, with `b` lying over `X`
through `snd ≫ a.hom`. -/
lemma IsPullback.overPost_homMk {A B : Over (F.obj X)} {f : A ⟶ B} {a : Over X} {b : C}
    {g : (Over.post F).obj a ⟶ B} {fst : F.obj b ⟶ A.left} {snd : b ⟶ a.left}
    (h : IsPullback fst (F.map snd) f.left g.left) :
    IsPullback (Over.homMk (U := (Over.post F).obj (Over.mk (snd ≫ a.hom))) fst
        (by rw [← Over.w f, reassoc_of% h.w, Over.w g]; exact (F.map_comp _ _).symm) : _ ⟶ A)
      ((Over.post F).map (Over.homMk snd : Over.mk (snd ≫ a.hom) ⟶ a)) f g :=
  (isPullback_overPost_iff F).2 h

variable [F.Full]

/-- A morphism `g : F.obj a ⟶ B.left` to the underlying object of `B : Over (F.obj X)`, regarded
as a morphism of `Over (F.obj X)` out of the image under `Over.post F` of `a` over `X`. -/
noncomputable abbrev Over.postHomMk {B : Over (F.obj X)} {a : C} (g : F.obj a ⟶ B.left) :
    (Over.post F).obj (Over.mk (F.preimage (g ≫ B.hom))) ⟶ B :=
  Over.homMk g (by simp)

end OverPost

variable {C : Type u} [Category.{v} C] {S S' : C} (p : S' ⟶ S)
  [HasPullbacksAlong p] (U : Over S)

/-- The functor from the slice of `Over S'` over the base change `U ×_S S'` to the slice of
`Over S` over `U`: a morphism `V ⟶ U ×_S S'` goes to its composite with the projection to `U`,
with `V` regarded over `S` through `S'`. It is left adjoint to `Over.post (Over.pullback p)`
(`Over.postAdjunctionRight`). -/
noncomputable abbrev Over.baseChangeSliceFunctor : Over ((Over.pullback p).obj U) ⥤ Over U :=
  Over.post (Over.map p) ⋙ Over.map ((Over.mapPullbackAdj p).counit.app U)

end CategoryTheory
