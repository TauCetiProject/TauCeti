/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Representable
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Consequences of the Yoneda lemma

## Isomorphism criteria through descriptions of morphisms out of an object

Let `f : A' ⟶ A` be a morphism. Suppose that for every object `F` the morphisms `A ⟶ F` are
described as the elements of some type `X F` satisfying a property `P F`, the morphisms `A' ⟶ F`
as the elements of `X' F` satisfying `P' F`, and that under these descriptions precomposition with
`f` is a map `r F : X F → X' F`. By the Yoneda lemma, `f` is an isomorphism if and only if every
element of `X' F` satisfying `P' F` is the image under `r F` of a unique element of `X F`
satisfying `P F`.

A typical instance is a map of relative free sheaves, where morphisms out of the relative free
sheaf of `i : U ⟶ V` are the sections over `V` that restrict to zero along `i`, and `r F` is a
restriction map of sections.

## Representations of presheaves

For representations `R : F.RepresentableBy Y` of presheaves `F : Cᵒᵖ ⥤ Type w`, this file records
how classifying elements behave under transport of `R` along an isomorphism of presheaves, under
the comparison isomorphism between two representing objects, and under postcomposition with a
morphism between representing objects.

The universe-lifted Yoneda presheaf is represented by its defining object. Its classifying
equivalence sends a morphism to its universe lift.

## Corepresentations of functors to types

For a functor `Y : C ⥤ Type w` corepresented by `A`, natural transformations from `Y` to any
functor `G` are the elements of `G(A)`
(`CategoryTheory.Functor.CorepresentableBy.natTransEquiv`). Mathlib states this only for the
standard corepresentable functors `coyoneda.obj (op A)` and their universe lifts. In particular an
endomorphism `g` of `A` induces the endomorphism of `Y` that precomposes with `g`
(`CategoryTheory.Functor.CorepresentableBy.precompEndo`); its classifying morphism is `g`
(`CategoryTheory.Functor.CorepresentableBy.homEquiv_symm_precompEndo_app_homEquiv_id`), and it
sends `𝟙 A` to `𝟙 Y` and reverses composition
(`CategoryTheory.Functor.CorepresentableBy.precompEndo_id` and
`CategoryTheory.Functor.CorepresentableBy.precompEndo_comp`).
The comparison isomorphism between two corepresenting objects classifies, under the first
corepresentation, the universal element of the second.

A corepresentation of `Y` by `A` is also a representation by `op A` of the presheaf
`unopUnop C ⋙ Y` on `Cᵒᵖ` (`CategoryTheory.Functor.CorepresentableBy.unopUnop`), which brings the
presheaf API, such as group objects built from representing presheaves, to corepresentable
functors.

A representable presheaf on `Cᵒᵖ`, read on `C` through `opOp C`, is corepresentable: the functor
`opOp C ⋙ yoneda.obj (op X)` is corepresented by `X`
(`CategoryTheory.Functor.CorepresentableBy.opOpCompYonedaObj`). This is how the functor of points
of an affine scheme, a presheaf on the opposite of the category of commutative algebras, is
corepresented by its algebra.

## Main results

* `TauCeti.CategoryTheory.isIso_iff_existsUnique_of_homEquiv`: the isomorphism criterion.
* `CategoryTheory.yonedaEquiv_symm_eq_yoneda_map`: a morphism `f`, viewed as a point of a
  representable presheaf, corresponds under the Yoneda lemma to `yoneda.map f`.
* `CategoryTheory.uliftYonedaEquiv_uliftYonedaIsoYoneda_hom_app_comp`: the Yoneda lemma for
  `uliftYoneda.obj X` and for `yoneda.obj X` agree through Mathlib's `uliftYonedaIsoYoneda`.
* `CategoryTheory.Functor.RepresentableBy.ofIso_homEquiv_apply`: transporting a representation
  along an isomorphism `e` of presheaves applies `e` to its classifying elements.
* `CategoryTheory.Functor.RepresentableBy.homEquiv_uniqueUpToIso_hom`: the isomorphism between two
  representing objects classifies the universal element of the first.
* `CategoryTheory.Functor.RepresentableBy.ofIsoObj_uniqueUpToIso`: transport along that
  isomorphism recovers the original representation.
* `CategoryTheory.Functor.RepresentableBy.homEquiv_comp_uniqueUpToIso_inv`: postcomposition
  with the inverse comparison identifies the two representations on every point.
* `CategoryTheory.Functor.RepresentableBy.homEquiv_homEquiv_symm_comp_naturality`: postcomposition
  with a morphism between representing objects, read through the two representations, commutes
  with the maps of the presheaves.
* `CategoryTheory.Functor.RepresentableBy.homOfNatTrans`: the morphism of representing objects
  classified by a natural transformation, with its action on points and its functoriality.
* `CategoryTheory.Functor.RepresentableBy.exists_comp_eq_iff_of_homEquiv_comp`: a point of the
  target representing object lifts through the morphism between representing objects exactly when
  its classifying element is in the image of the natural transformation.
* `CategoryTheory.Functor.RepresentableBy.exists_comp_eq_of_homEquiv_comp`: surjectivity at a
  test object gives lifts through the morphism between representing objects.
* `CategoryTheory.Functor.RepresentableBy.ofFull`: a presheaf which is empty outside the essential
  image of a full functor `L` is represented by `L.obj X` as soon as its restriction along `L` is
  represented by `X`; `CategoryTheory.Functor.IsRepresentedBy.of_full` is the statement that the
  universal element of the restriction is universal.
* `CategoryTheory.Functor.RepresentableBy.ofShrink`: transport a representation of a presheaf with
  shrunken values back to the original presheaf, with computation rule
  `CategoryTheory.Functor.RepresentableBy.ofShrink_homEquiv_apply`.
* `CategoryTheory.Functor.RepresentableBy.ofBijectiveMapComp`: a morphism `q : P.obj X' ⟶ X` through
  which the points of `X'` over `T` are the points of `X` over `P.obj T` represents by `X'` the
  restriction along `P` of the presheaf represented by `X`.
* `CategoryTheory.Functor.RepresentableBy.representableByUliftFunctorEquiv_symm_homEquiv_apply`:
  a representation of `F`, viewed as one of the universe-lifted presheaf, on points.
* `CategoryTheory.Functor.RepresentableBy.uliftYoneda`: the representation of the universe-lifted
  Yoneda presheaf.
* `CategoryTheory.Functor.CorepresentableBy.ofIso_homEquiv_apply` and
  `CategoryTheory.Functor.CorepresentableBy.ofIso_homEquiv_symm_apply`: transporting a
  corepresentation along an isomorphism of functors, on points.
* `CategoryTheory.Functor.CorepresentableBy.natTransEquiv`: the Yoneda lemma for an arbitrary
  corepresentation of a functor to types, and
  `CategoryTheory.Functor.CorepresentableBy.precompEndo_app_apply`: the endomorphism attached to
  `g : A ⟶ A` precomposes with `g`.
* `CategoryTheory.Functor.CorepresentableBy.homOfNatTrans`: the morphism of corepresenting objects
  induced by a transformation of functors, compatible with identities and composition.
* `CategoryTheory.Functor.CorepresentableBy.homEquiv_uniqueUpToIso_hom`: the isomorphism between
  two corepresenting objects classifies the universal element of the second.
* `CategoryTheory.Functor.CorepresentableBy.homEquiv_uniqueUpToIso_inv_comp`: precomposition with
  the inverse comparison identifies the two corepresentations.
* `CategoryTheory.Functor.CorepresentableBy.uliftCoyoneda`: the corepresentation of the
  universe-lifted co-Yoneda functor, with `uliftCoyoneda_homEquiv_apply`,
  `uliftCoyoneda_homEquiv_symm_apply` and `uliftCoyoneda_map_app_homEquiv`.
* `CategoryTheory.Functor.CorepresentableBy.unopUnop`: a corepresentation as a representation on
  the opposite category.
* `CategoryTheory.Functor.CorepresentableBy.opOpCompYonedaObj`: the functor
  `opOp C ⋙ yoneda.obj (op X)` is corepresented by `X`.
* `CategoryTheory.Functor.CorepresentableBy.whiskerLeft`: restricting a functor corepresented by
  `φ.obj A'` along a fully faithful functor `φ` gives a functor corepresented by `A'`.
* `CategoryTheory.uliftCoyoneda_naturality_down`: a natural transformation `Y ⟶ Hom(R, -)` assigns
  to the image of a point along `g` the morphism it assigns to the point, followed by `g`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/Basic.lean` (declaration `New.Variety.homReprEquiv`, the free abelian
  group adjunction followed by Mathlib's `uliftCoyonedaEquiv`); Apache 2.0, Copyright 2026
  Anthropic, PBC. `CategoryTheory.Functor.CorepresentableBy.natTransEquiv` generalises its Yoneda
  step to an arbitrary corepresentation.
-/

public section

open CategoryTheory

universe w w' v u

namespace TauCeti.CategoryTheory

variable {D : Type u} [Category.{v} D]

/-- Let `f : A' ⟶ A`, and suppose that for every object `F`, morphisms `A ⟶ F` and `A' ⟶ F`
correspond to the elements of `X F` satisfying `P F` and of `X' F` satisfying `P' F`, in such a
way that precomposition with `f` becomes `r F : X F → X' F`. Then `f` is an isomorphism if and only
if every element of `X' F` satisfying `P' F` is `r F t` for a unique `t` satisfying `P F`. -/
theorem isIso_iff_existsUnique_of_homEquiv {A' A : D} (f : A' ⟶ A) {X X' : D → Type w}
    {P : ∀ F, X F → Prop} {P' : ∀ F, X' F → Prop} (r : ∀ F, X F → X' F)
    (e : ∀ F, (A ⟶ F) ≃ {t // P F t}) (e' : ∀ F, (A' ⟶ F) ≃ {s // P' F s})
    (he : ∀ F (g : A ⟶ F), (e' F (f ≫ g) : X' F) = r F (e F g)) :
    IsIso f ↔ ∀ F (s : X' F), P' F s → ∃! t : X F, P F t ∧ r F t = s := by
  -- both directions compare precomposition with `f` and `r` through `e` and `e'`
  have key (F : D) (g : A ⟶ F) (g' : A' ⟶ F) : f ≫ g = g' ↔ r F (e F g) = e' F g' := by
    rw [← he, Subtype.coe_inj, (e' F).injective.eq_iff]
  constructor
  · intro _ F s hs
    let g' := (e' F).symm ⟨s, hs⟩
    refine ⟨e F (inv f ≫ g'), ⟨(e F _).property, ?_⟩, ?_⟩
    · simpa [g'] using (key F (inv f ≫ g') g').1 (IsIso.hom_inv_id_assoc f g')
    · rintro t ⟨ht, hts⟩
      have h : f ≫ (e F).symm ⟨t, ht⟩ = g' := (key F _ g').2 (by simpa [g'] using hts)
      rw [← h, IsIso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  · intro h
    refine isIso_of_coyoneda_map_bijective f fun F ↦ ⟨fun g₁ g₂ hg ↦ ?_, fun g' ↦ ?_⟩
    · set s := e' F (f ≫ g₂)
      apply (e F).injective
      exact Subtype.ext <| (h F s s.property).unique ⟨(e F g₁).property, (key F g₁ _).1 hg⟩
        ⟨(e F g₂).property, (key F g₂ _).1 rfl⟩
    · obtain ⟨t, ⟨ht, hts⟩, -⟩ := h F _ (e' F g').property
      refine ⟨(e F).symm ⟨t, ht⟩, (key F _ g').2 ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hts

end TauCeti.CategoryTheory

namespace CategoryTheory

/-- A morphism `f : X ⟶ Y`, viewed as a point of the presheaf `yoneda.obj Y`, corresponds under
the Yoneda lemma to `yoneda.map f`: Mathlib's `CategoryTheory.yonedaEquiv_yoneda_map`, read
through the inverse equivalence. -/
lemma yonedaEquiv_symm_eq_yoneda_map {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    (yonedaEquiv (F := yoneda.obj Y)).symm f = yoneda.map f :=
  yonedaEquiv.symm_apply_eq.2 (yonedaEquiv_yoneda_map f).symm

/-- When no universe lift is needed, precomposition with the isomorphism `uliftYonedaIsoYoneda`
turns the Yoneda lemma for `yoneda.obj X` into the one for `uliftYoneda.obj X`. -/
@[simp]
lemma uliftYonedaEquiv_uliftYonedaIsoYoneda_hom_app_comp {C : Type u} [Category.{max w v} C]
    {X : C} {F : Cᵒᵖ ⥤ Type (max w v)} (f : yoneda.obj X ⟶ F) :
    uliftYonedaEquiv.{w} (uliftYonedaIsoYoneda.{w}.hom.app X ≫ f) = yonedaEquiv f := by
  simp [uliftYonedaEquiv_apply, yonedaEquiv_apply]

end CategoryTheory

namespace CategoryTheory.Functor.RepresentableBy

open Opposite

/-- Let `φ : D ⟶ P` be a morphism of representing objects which induces a natural transformation `α`
at a test object `T`. A morphism `q : T ⟶ P` lifts through `φ` exactly when the element it
classifies is in the image of `α` at `T`. -/
theorem exists_comp_eq_iff_of_homEquiv_comp {C : Type u} [Category.{v} C]
    {D P : C} {F G : Cᵒᵖ ⥤ Type w} (rD : F.RepresentableBy D) (rP : G.RepresentableBy P)
    (α : F ⟶ G) (φ : D ⟶ P) {T : C} (hφ : ∀ x : T ⟶ D,
      rP.homEquiv (x ≫ φ) = α.app (op T) (rD.homEquiv x)) (q : T ⟶ P) :
    (∃ x : T ⟶ D, x ≫ φ = q) ↔ rP.homEquiv q ∈ Set.range (α.app (op T)) := by
  rw [← rD.homEquiv.surjective.range_comp, Set.mem_range]
  exact exists_congr fun x ↦ by rw [Function.comp_apply, ← hφ, rP.homEquiv.apply_eq_iff_eq]

/-- If a natural transformation is surjective at a test object, every morphism from that
object to the target representing object lifts through the morphism inducing the transformation. -/
theorem exists_comp_eq_of_homEquiv_comp {C : Type u} [Category.{v} C]
    {D P : C} {F G : Cᵒᵖ ⥤ Type w} (rD : F.RepresentableBy D) (rP : G.RepresentableBy P)
    (α : F ⟶ G) (φ : D ⟶ P) {T : C} (hφ : ∀ x : T ⟶ D,
      rP.homEquiv (x ≫ φ) = α.app (op T) (rD.homEquiv x)) (q : T ⟶ P)
    (hα : Function.Surjective (α.app (op T))) : ∃ x : T ⟶ D, x ≫ φ = q :=
  (exists_comp_eq_iff_of_homEquiv_comp rD rP α φ hφ q).mpr (hα _)

/-- A presheaf with exactly one element at each object is represented by a terminal object. -/
noncomputable def ofIsTerminal {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w)
    {Y : C} (hY : Limits.IsTerminal Y) [∀ T, Unique (F.obj T)] :
    F.RepresentableBy Y where
  homEquiv := Equiv.ofBijective (fun _ ↦ default)
    ⟨fun _ _ _ ↦ hY.hom_ext _ _, fun x ↦ ⟨hY.from _, Subsingleton.elim _ x⟩⟩
  homEquiv_comp _ _ := Subsingleton.elim _ _

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} {Y : C} (R : F.RepresentableBy Y)

/-- A representation of `F`, viewed as a representation of the universe-lifted presheaf, classifies
a morphism by the universe lift of its class. Not `@[simp]`: `simp` first unfolds the left-hand side
by Mathlib's projection lemma `representableByUliftFunctorEquiv_symm_apply_homEquiv`. -/
theorem representableByUliftFunctorEquiv_symm_homEquiv_apply {T : C} (f : T ⟶ Y) :
    (representableByUliftFunctorEquiv.{w'}.symm R).homEquiv f = ULift.up (R.homEquiv f) :=
  (rfl)

/-- An object represents its Yoneda presheaf after lifting the universe of its values. -/
def uliftYoneda (X : C) : (yoneda.obj X ⋙ uliftFunctor.{w}).RepresentableBy X :=
  representableByUliftFunctorEquiv.symm (RepresentableBy.yoneda X)

/-- The class of a morphism in the lifted Yoneda representation is its universe lift. -/
-- Simplify the value before the presheaf's object type is rewritten by `Functor.comp_obj`.
@[simp↓]
theorem uliftYoneda_homEquiv_apply {X T : C} (f : T ⟶ X) :
    (uliftYoneda X).homEquiv f = ULift.up.{w} f :=
  (rfl)

/-- Let `P : D ⥤ C` be a functor and `q : P.obj X' ⟶ X` a morphism. If the points of `X'` over `T`
are the points of `X` over `P.obj T`, by `x ↦ P.map x ≫ q`, then `X'` represents the restriction
along `P` of the presheaf represented by `X`. -/
noncomputable def ofBijectiveMapComp {D : Type*} [Category* D] {P : D ⥤ C} {X' : D} {X : C}
    (q : P.obj X' ⟶ X) (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) :
    (P.op ⋙ yoneda.obj X).RepresentableBy X' where
  homEquiv {T} := Equiv.ofBijective (fun x : T ⟶ X' ↦ P.map x ≫ q) (hq T)
  homEquiv_comp f x := by
    -- the presheaf `P.op ⋙ yoneda.obj X` sends `f` to precomposition with `P.map f` by definition
    change P.map (f ≫ x) ≫ q = P.map f ≫ P.map x ≫ q
    rw [P.map_comp, Category.assoc]

/-- The representation `ofBijectiveMapComp q hq` sends a point `x` of `X'` to `P.map x ≫ q`. -/
-- Simplify the value before the presheaf's object type is rewritten by `Functor.comp_obj`.
@[simp↓]
theorem ofBijectiveMapComp_homEquiv_apply {D : Type*} [Category* D] {P : D ⥤ C} {X' : D} {X : C}
    (q : P.obj X' ⟶ X) (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) {T : D}
    (x : T ⟶ X') : (ofBijectiveMapComp q hq).homEquiv x = P.map x ≫ q :=
  (rfl)

/-- A representation of the shrunken presheaf represents the original presheaf. -/
noncomputable def ofShrink {P : Cᵒᵖ ⥤ Type w'} [FunctorToTypes.Small.{w} P]
    (r : (FunctorToTypes.shrink.{w} P).RepresentableBy Y) : P.RepresentableBy Y where
  homEquiv := r.homEquiv.trans (equivShrink _).symm
  homEquiv_comp f a := by
    apply (equivShrink.{w} _).injective
    simp [r.homEquiv_comp, FunctorToTypes.shrink_map]

/-- The transported representation applies the inverse shrink equivalence to its classifying
element. -/
@[simp]
theorem ofShrink_homEquiv_apply {P : Cᵒᵖ ⥤ Type w'} [FunctorToTypes.Small.{w} P]
    (r : (FunctorToTypes.shrink.{w} P).RepresentableBy Y) {X : C} (f : X ⟶ Y) :
    r.ofShrink.homEquiv f = (equivShrink _).symm (r.homEquiv f) :=
  (rfl)

/-- Transporting a representation along a presheaf isomorphism applies that isomorphism to
its classifying element. -/
@[simp]
theorem ofIso_homEquiv_apply {G : Cᵒᵖ ⥤ Type w} (e : F ≅ G) {X : C} (f : X ⟶ Y) :
    (R.ofIso e).homEquiv f = e.hom.app (op X) (R.homEquiv f) :=
  rfl

/-- The isomorphism between two representing objects of `F` classifies, under the second
representation, the universal element of the first. -/
-- top-down (`↓`): bottom-up, `simp` first rewrites the comparison isomorphism by
-- `uniqueUpToIso_hom` into a Yoneda preimage, after which this lemma no longer matches
@[simp↓]
theorem homEquiv_uniqueUpToIso_hom {Y' : C} (R' : F.RepresentableBy Y') :
    R'.homEquiv (R.uniqueUpToIso R').hom = R.homEquiv (𝟙 Y) := by
  rw [uniqueUpToIso_hom, Yoneda.fullyFaithful_preimage]
  -- the preimage under Yoneda is the image of `𝟙 Y` under `R'.homEquiv.symm ∘ R.homEquiv`
  exact R'.homEquiv.apply_symm_apply _

/-- Transport of a representation along the canonical comparison recovers the original
representation. -/
@[simp]
theorem ofIsoObj_uniqueUpToIso {Y' : C} (R' : F.RepresentableBy Y') :
    R'.ofIsoObj (R.uniqueUpToIso R') = R := by
  apply Functor.RepresentableBy.ext
  -- The identity at the original representing object transports to the comparison map.
  change R'.homEquiv (𝟙 Y ≫ (R.uniqueUpToIso R').hom) = R.homEquiv (𝟙 Y)
  rw [Category.id_comp, homEquiv_uniqueUpToIso_hom]

/-- The comparison `uniqueUpToIso` of two representing objects carries the representation `e'` to
the representation `e`. -/
lemma homEquiv_comp_uniqueUpToIso_inv
    {C : Type*} [Category C] {F : Cᵒᵖ ⥤ Type*} {Y Y' : C} (e : F.RepresentableBy Y)
    (e' : F.RepresentableBy Y') {T : C} (x : T ⟶ Y') :
    e.homEquiv (x ≫ (e.uniqueUpToIso e').inv) = e'.homEquiv x := by
  have h : e.homEquiv (e.uniqueUpToIso e').inv = e'.homEquiv (𝟙 Y') :=
    e.homEquiv.apply_symm_apply _
  rw [e.homEquiv_comp, h, ← e'.homEquiv_comp, Category.comp_id]

/-- Postcomposition with a morphism `s : Y ⟶ Y'` between representing objects, read through the
representations `R` of `F` and `R'` of `G`, commutes with the maps of `F` and `G`. -/
theorem homEquiv_homEquiv_symm_comp_naturality {G : Cᵒᵖ ⥤ Type w'} {Y' : C}
    (R' : G.RepresentableBy Y') (s : Y ⟶ Y') {X X' : C} (f : X ⟶ X') (x : F.obj (op X')) :
    R'.homEquiv (R.homEquiv.symm (F.map f.op x) ≫ s) =
      G.map f.op (R'.homEquiv (R.homEquiv.symm x ≫ s)) := by
  rw [← comp_homEquiv_symm, Category.assoc, homEquiv_comp]

section HomOfNatTrans

variable {G H : Cᵒᵖ ⥤ Type w} {Z W : C} (R' : G.RepresentableBy Z)

/-- A transformation of represented presheaves induces a morphism of representing objects.
It is classified by the image of the universal element of the source. -/
def homOfNatTrans (α : F ⟶ G) : Y ⟶ Z :=
  R'.homEquiv.symm (α.app (op Y) (R.homEquiv (𝟙 Y)))

/-- The class of the induced morphism is the image of the universal element. -/
@[simp]
theorem homEquiv_homOfNatTrans (α : F ⟶ G) :
    R'.homEquiv (R.homOfNatTrans R' α) = α.app (op Y) (R.homEquiv (𝟙 Y)) :=
  R'.homEquiv.apply_symm_apply _

/-- Postcomposing a point with the induced morphism applies the transformation to its class. -/
@[simp]
theorem homEquiv_comp_homOfNatTrans (α : F ⟶ G) {X : C} (f : X ⟶ Y) :
    R'.homEquiv (f ≫ R.homOfNatTrans R' α) = α.app (op X) (R.homEquiv f) := by
  rw [R'.homEquiv_comp, homEquiv_homOfNatTrans, R.homEquiv_eq f]
  exact (α.naturality_apply f.op (R.homEquiv (𝟙 Y))).symm

/-- The identity transformation induces the identity on a representing object. -/
@[simp]
theorem homOfNatTrans_id : R.homOfNatTrans R (𝟙 F) = 𝟙 Y := by
  apply R.homEquiv.injective
  simp only [homEquiv_homOfNatTrans, NatTrans.id_app, types_id_apply]

/-- A composite of transformations induces the composite of the representing morphisms. -/
theorem homOfNatTrans_comp (R'' : H.RepresentableBy W) (α : F ⟶ G) (β : G ⟶ H) :
    R.homOfNatTrans R'' (α ≫ β) = R.homOfNatTrans R' α ≫ R'.homOfNatTrans R'' β := by
  apply R''.homEquiv.injective
  rw [homEquiv_homOfNatTrans, homEquiv_comp_homOfNatTrans, homEquiv_homOfNatTrans]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]

end HomOfNatTrans

end CategoryTheory.Functor.RepresentableBy

namespace CategoryTheory.Functor.RepresentableBy

section OfFull

open Opposite

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} [L.Full] {F : Dᵒᵖ ⥤ Type w}
  {X : C}

/-- Let `L : C ⥤ D` be full and let `F` be a presheaf on `D` which is empty outside the essential
image of `L`. If the restriction of `F` along `L` is represented by `X`, then its universal element,
as an element of `F` at `L.obj X`, is universal for `F`. -/
theorem _root_.CategoryTheory.Functor.IsRepresentedBy.of_full
    (hF : ∀ Y, Nonempty (F.obj (op Y)) → L.essImage Y) (R : (L.op ⋙ F).RepresentableBy X) :
    F.IsRepresentedBy (X := L.obj X) (R.homEquiv (𝟙 X)) := by
  refine ⟨fun {Y} ↦ ?_⟩
  -- on the image of `L`, the map is the given representation; `(L.op ⋙ F).map g.op` is
  -- `F.map (L.map g).op` by definition
  have key {Z : C} (g : Z ⟶ X) : F.map (L.map g).op (R.homEquiv (𝟙 X)) = R.homEquiv g :=
    (R.homEquiv_eq g).symm
  -- an object receiving either side lies in the essential image of `L`
  have hY (y : F.obj (op Y)) : ∃ Z, Nonempty (L.obj Z ≅ Y) := hF Y ⟨y⟩
  constructor
  · intro f f' h
    obtain ⟨Z, ⟨e⟩⟩ := hY (F.map f.op (R.homEquiv (𝟙 X)))
    obtain ⟨g, hg⟩ := L.map_surjective (e.hom ≫ f)
    obtain ⟨g', hg'⟩ := L.map_surjective (e.hom ≫ f')
    have : g = g' := R.homEquiv.injective <| (key g).symm.trans <| .trans (by
      rw [hg, hg', op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact congrArg _ h) (key g')
    rw [← cancel_epi e.hom, ← hg, ← hg', this]
  · intro y
    obtain ⟨Z, ⟨e⟩⟩ := hY y
    refine ⟨e.inv ≫ L.map (R.homEquiv.symm (F.map e.hom.op y)), ?_⟩
    dsimp only
    rw [op_comp, Functor.map_comp_apply, key]
    -- the equivalence takes values in `(L.op ⋙ F).obj (op Z)`, which is `F.obj (op (L.obj Z))` by
    -- definition, so `rw` does not find `apply_symm_apply` here
    refine (congrArg _ (R.homEquiv.apply_symm_apply _)).trans ?_
    rw [← Functor.map_comp_apply, ← op_comp, e.inv_hom_id, op_id, Functor.map_id_apply]

/-- **Representability is detected on the essential image of a full functor.** Let
`L : C ⥤ D` be full and let `F` be a presheaf on `D` which is empty outside the essential image of
`L`. If the restriction of `F` along `L` is represented by `X`, then `F` is represented by
`L.obj X`. An arrow `f : Y ⟶ L.obj X` corresponds to the pull-back along `f` of the universal
element of the restriction (`ofFull_homEquiv_apply`). -/
noncomputable def ofFull (hF : ∀ Y, Nonempty (F.obj (op Y)) → L.essImage Y)
    (R : (L.op ⋙ F).RepresentableBy X) :
    F.RepresentableBy (L.obj X) :=
  (IsRepresentedBy.of_full hF R).representableBy

/-- The representation `ofFull` sends `f : Y ⟶ L.obj X` to the pull-back along `f` of the
universal element. -/
theorem ofFull_homEquiv_apply (hF : ∀ Y, Nonempty (F.obj (op Y)) → L.essImage Y)
    (R : (L.op ⋙ F).RepresentableBy X) {Y : D}
    (f : Y ⟶ L.obj X) :
    (ofFull hF R).homEquiv f = F.map f.op (R.homEquiv (𝟙 X)) :=
  IsRepresentedBy.representableBy_homEquiv_apply _ f

/-- On the image of `L`, the representation `ofFull` is the given one. -/
@[simp]
theorem ofFull_homEquiv_map (hF : ∀ Y, Nonempty (F.obj (op Y)) → L.essImage Y)
    (R : (L.op ⋙ F).RepresentableBy X) {Z : C}
    (g : Z ⟶ X) : (ofFull hF R).homEquiv (L.map g) = R.homEquiv g :=
  -- `(L.op ⋙ F).map g.op` is `F.map (L.map g).op` by definition
  (ofFull_homEquiv_apply hF R _).trans (R.homEquiv_eq g).symm

end OfFull

end CategoryTheory.Functor.RepresentableBy

namespace CategoryTheory.Functor.CorepresentableBy

variable {C : Type u} [Category.{v} C] {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A)

/-- Transporting a corepresentation along an isomorphism of functors applies that isomorphism to
its classifying element. -/
@[simp]
theorem ofIso_homEquiv_apply {G : C ⥤ Type w} (i : Y ≅ G) {X : C} (f : A ⟶ X) :
    (e.ofIso i).homEquiv f = i.hom.app X (e.homEquiv f) :=
  rfl

/-- The morphism that classifies `x` for the transported corepresentation is the one that classifies
the image of `x` under the inverse isomorphism. -/
@[simp]
theorem ofIso_homEquiv_symm_apply {G : C ⥤ Type w} (i : Y ≅ G) {X : C} (x : G.obj X) :
    (e.ofIso i).homEquiv.symm x = e.homEquiv.symm (i.inv.app X x) :=
  rfl

/-- **Yoneda lemma** for a functor `Y : C ⥤ Type w` corepresented by `A`: natural transformations
from `Y` to a functor `G` are the elements of `G(A)`, by evaluation at the universal element. -/
def natTransEquiv (G : C ⥤ Type w) : (Y ⟶ G) ≃ G.obj A where
  toFun φ := φ.app A (e.homEquiv (𝟙 A))
  invFun g :=
    { app _ := ↾fun y ↦ G.map (e.homEquiv.symm y) g
      naturality _ _ f := by
        ext y
        simp [← e.homEquiv_symm_comp] }
  left_inv φ := by
    ext c y
    obtain ⟨f, rfl⟩ := e.homEquiv.surjective y
    simp [← NatTrans.naturality_apply, ← e.homEquiv_comp]
  right_inv g := by simp

/-- The Yoneda bijection evaluates a natural transformation at the universal element. -/
@[simp]
lemma natTransEquiv_apply (G : C ⥤ Type w) (φ : Y ⟶ G) :
    e.natTransEquiv G φ = φ.app A (e.homEquiv (𝟙 A)) :=
  (rfl)

/-- The natural transformation corresponding to `g ∈ G(A)` sends `y ∈ Y(c)`, the image of a
morphism `A ⟶ c`, to the image of `g` under that morphism. -/
@[simp]
lemma natTransEquiv_symm_apply_app (G : C ⥤ Type w) (g : G.obj A) {c : C} (y : Y.obj c) :
    ((e.natTransEquiv G).symm g).app c y = G.map (e.homEquiv.symm y) g :=
  (rfl)

/-- Let `e'` corepresent `G` by `B`. A morphism `p : B ⟶ A` that classifies `φ : Y ⟶ G` at the
universal element of `Y` sends a morphism `g : A ⟶ c` to the element that `φ` assigns to the element
classified by `g`. -/
theorem homEquiv_comp_eq_app {G : C ⥤ Type w} {B : C} (e' : G.CorepresentableBy B) {φ : Y ⟶ G}
    {p : B ⟶ A} (hp : e'.homEquiv p = φ.app A (e.homEquiv (𝟙 A))) {c : C} (g : A ⟶ c) :
    e'.homEquiv (p ≫ g) = φ.app c (e.homEquiv g) := by
  rw [e'.homEquiv_comp, hp, e.homEquiv_eq g]
  exact (NatTrans.naturality_apply φ g _).symm

section HomOfNatTrans

variable {G H : C ⥤ Type w} {B D : C} (e' : G.CorepresentableBy B)

/-- A transformation of corepresented functors induces a morphism of corepresenting objects in the
opposite direction. It is classified by the image of the universal element of the source. -/
def homOfNatTrans (φ : Y ⟶ G) : B ⟶ A :=
  e'.homEquiv.symm (φ.app A (e.homEquiv (𝟙 A)))

/-- The class of the induced morphism is the image of the universal element. -/
@[simp]
theorem homEquiv_homOfNatTrans (φ : Y ⟶ G) :
    e'.homEquiv (e.homOfNatTrans e' φ) = φ.app A (e.homEquiv (𝟙 A)) :=
  e'.homEquiv.apply_symm_apply _

/-- Precomposing a point with the induced morphism applies the transformation to its class. -/
@[simp]
theorem homEquiv_homOfNatTrans_comp (φ : Y ⟶ G) {c : C} (g : A ⟶ c) :
    e'.homEquiv (e.homOfNatTrans e' φ ≫ g) = φ.app c (e.homEquiv g) :=
  e.homEquiv_comp_eq_app e' (e.homEquiv_homOfNatTrans e' φ) g

/-- The identity transformation induces the identity on a corepresenting object. -/
@[simp]
theorem homOfNatTrans_id : e.homOfNatTrans e (𝟙 Y) = 𝟙 A := by
  apply e.homEquiv.injective
  simp only [homEquiv_homOfNatTrans, NatTrans.id_app, types_id_apply]

/-- A composite of transformations induces the composite of the corepresenting morphisms. -/
theorem homOfNatTrans_comp (e'' : H.CorepresentableBy D) (φ : Y ⟶ G) (ψ : G ⟶ H) :
    e.homOfNatTrans e'' (φ ≫ ψ) = e'.homOfNatTrans e'' ψ ≫ e.homOfNatTrans e' φ := by
  apply e''.homEquiv.injective
  rw [homEquiv_homOfNatTrans, homEquiv_homOfNatTrans_comp, homEquiv_homOfNatTrans]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]

end HomOfNatTrans

/-- The endomorphism of a functor `Y` corepresented by `A` induced by `g : A ⟶ A`: the natural
transformation that the Yoneda bijection `e.natTransEquiv Y` attaches to the element of `Y(A)`
given by `g`. The element of `Y(c)` given by a morphism `k : A ⟶ c` goes to the one given by
`g ≫ k` (`CategoryTheory.Functor.CorepresentableBy.precompEndo_app_apply`). -/
def precompEndo (g : A ⟶ A) : Y ⟶ Y :=
  (e.natTransEquiv Y).symm (e.homEquiv g)

/-- The Yoneda bijection `e.natTransEquiv Y` sends `e.precompEndo g` to the element of `Y(A)` given
by `g`. -/
lemma natTransEquiv_precompEndo (g : A ⟶ A) :
    e.natTransEquiv Y (e.precompEndo g) = e.homEquiv g :=
  (e.natTransEquiv Y).apply_symm_apply _

/-- The morphism `A ⟶ A` classifying `e.precompEndo g`, given by the image of the universal element
`e.homEquiv (𝟙 A)`, is `g`. -/
lemma homEquiv_symm_precompEndo_app_homEquiv_id (g : A ⟶ A) :
    e.homEquiv.symm ((e.precompEndo g).app A (e.homEquiv (𝟙 A))) = g :=
  (congrArg e.homEquiv.symm (e.natTransEquiv_precompEndo g)).trans (e.homEquiv.symm_apply_apply g)

/-- `e.precompEndo g` precomposes with `g` the morphism that an element represents. -/
@[simp]
lemma precompEndo_app_apply (g : A ⟶ A) (c : C) (y : Y.obj c) :
    (e.precompEndo g).app c y = e.homEquiv (g ≫ e.homEquiv.symm y) :=
  (e.natTransEquiv_symm_apply_app Y _ y).trans (e.homEquiv_comp _ _).symm

/-- Precomposition with the identity is the identity. -/
@[simp]
lemma precompEndo_id : e.precompEndo (𝟙 A) = 𝟙 Y := by
  ext c y
  simp

/-- Precomposition with `g ≫ g'` first precomposes with `g'`, then with `g`. -/
lemma precompEndo_comp (g g' : A ⟶ A) :
    e.precompEndo (g ≫ g') = e.precompEndo g' ≫ e.precompEndo g := by
  ext c y
  simp

/-- The isomorphism between two corepresenting objects of `Y` classifies, under the first
corepresentation, the universal element of the second. -/
-- top-down (`↓`): bottom-up, `simp` first rewrites the comparison isomorphism by
-- `uniqueUpToIso_hom` into a coyoneda preimage, after which this lemma no longer matches
@[simp↓]
theorem homEquiv_uniqueUpToIso_hom {A' : C} (e' : Y.CorepresentableBy A') :
    e.homEquiv (e.uniqueUpToIso e').hom = e'.homEquiv (𝟙 A') := by
  rw [uniqueUpToIso_hom, Coyoneda.fullyFaithful_preimage]
  -- the preimage under coyoneda is the image of `𝟙 A'` under `e.homEquiv.symm ∘ e'.homEquiv`
  exact e.homEquiv.apply_symm_apply _

/-- The comparison `uniqueUpToIso` of two corepresenting objects carries the corepresentation `e` to
the corepresentation `e'`: precomposition with its inverse does not change the classified
element. -/
lemma homEquiv_uniqueUpToIso_inv_comp {A' : C} (e' : Y.CorepresentableBy A') {B : C} (f : A ⟶ B) :
    e'.homEquiv ((e.uniqueUpToIso e').inv ≫ f) = e.homEquiv f := by
  have h : e'.homEquiv (e.uniqueUpToIso e').inv = e.homEquiv (𝟙 A) := by
    rw [uniqueUpToIso_inv, Coyoneda.fullyFaithful_preimage]
    -- the preimage under coyoneda is the image of `𝟙 A` under `e'.homEquiv.symm ∘ e.homEquiv`
    exact e'.homEquiv.apply_symm_apply _
  rw [e'.homEquiv_comp, h, ← e.homEquiv_comp, Category.id_comp]

/-- Compatibility of `coyoneda.map φ.op` with the canonical corepresentations of `coyoneda`. -/
theorem coyoneda_map_app_homEquiv {C : Type u} [Category.{v} C] {B X A : C} (φ : B ⟶ X)
    (g : X ⟶ A) :
    (coyoneda.map φ.op).app A ((Functor.CorepresentableBy.coyoneda (Opposite.op X)).homEquiv g) =
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)).homEquiv (φ ≫ g) := by
  simp [Functor.CorepresentableBy.coyoneda_homEquiv]

/-- An object corepresents its universe-lifted co-Yoneda functor: `uliftCoyoneda.obj X` is
corepresented by `X.unop`. -/
protected def uliftCoyoneda {C : Type u} [Category.{v} C] (X : Cᵒᵖ) :
    (uliftCoyoneda.{w}.obj X).CorepresentableBy X.unop :=
  corepresentableByUliftFunctorEquiv.symm (CorepresentableBy.coyoneda X)

/-- The class of a morphism in the corepresentation of `uliftCoyoneda.obj X` is its universe
lift. -/
-- Simplify the value before the functor's object type is rewritten by `Functor.comp_obj`.
@[simp↓]
theorem uliftCoyoneda_homEquiv_apply {C : Type u} [Category.{v} C] (X : Cᵒᵖ) {T : C}
    (f : X.unop ⟶ T) :
    (CorepresentableBy.uliftCoyoneda.{w} X).homEquiv f = ULift.up.{w} f :=
  (rfl)

/-- The morphism classified by an element of `uliftCoyoneda.obj X` is the underlying morphism. -/
-- Simplify the value before the functor's object type is rewritten by `Functor.comp_obj`.
@[simp↓]
theorem uliftCoyoneda_homEquiv_symm_apply {C : Type u} [Category.{v} C] (X : Cᵒᵖ) {T : C}
    (f : (uliftCoyoneda.{w}.obj X).obj T) :
    (CorepresentableBy.uliftCoyoneda.{w} X).homEquiv.symm f = f.down :=
  (rfl)

/-- Compatibility of `uliftCoyoneda.map φ.op` with the canonical corepresentations of
`uliftCoyoneda`. -/
theorem uliftCoyoneda_map_app_homEquiv {C : Type u} [Category.{v} C] {B X A : C} (φ : B ⟶ X)
    (g : X ⟶ A) :
    (uliftCoyoneda.{w}.map φ.op).app A
        ((CorepresentableBy.uliftCoyoneda.{w} (Opposite.op X)).homEquiv g) =
      (CorepresentableBy.uliftCoyoneda.{w} (Opposite.op B)).homEquiv (φ ≫ g) := by
  simp

/-- A corepresentation of a functor `Y : C ⥤ Type w` by `A` is a representation by `op A` of the
presheaf `unopUnop C ⋙ Y` on the opposite category `Cᵒᵖ`. -/
def unopUnop : (unopUnop C ⋙ Y).RepresentableBy (Opposite.op A) where
  homEquiv {X} := (opEquiv X (Opposite.op A)).trans e.homEquiv
  homEquiv_comp {X X'} f g := by
    -- This conversion unfolds only `Equiv.trans` and the forward application of `opEquiv`. The
    -- composite-functor map stays visible for the explicit variance rewrite rather than being
    -- discharged by definitional equality.
    change e.homEquiv ((f ≫ g).unop) = (CategoryTheory.unopUnop C ⋙ Y).map f.op (e.homEquiv g.unop)
    rw [unop_comp, e.homEquiv_comp, Functor.comp_map, unopUnop_map, Quiver.Hom.unop_op]

/-- The representation of `unopUnop C ⋙ Y` on the opposite category classifies a morphism by the
classifying element of its underlying morphism of `C`. Not `@[simp]`: `simp` rewrites the type
of the left-hand side, so the lemma would not be in simp normal form. -/
theorem unopUnop_homEquiv_apply {X : Cᵒᵖ} (f : X ⟶ Opposite.op A) :
    e.unopUnop.homEquiv f = e.homEquiv f.unop :=
  (rfl)

/-- The functor `opOp C ⋙ yoneda.obj (op X)`, which sends `Y` to the morphisms `op Y ⟶ op X`, is
corepresented by `X`: a morphism `f : X ⟶ Y` corresponds to `f.op`. On the opposite of the
category of commutative algebras, this says that the functor of points of an affine scheme,
evaluated on algebras, is corepresented by its algebra. -/
def opOpCompYonedaObj (X : C) : (opOp C ⋙ yoneda.obj (Opposite.op X)).CorepresentableBy X where
  homEquiv := Quiver.Hom.opEquiv
  homEquiv_comp _ _ := rfl

/-- The corepresentation of `opOp C ⋙ yoneda.obj (op X)` by `X` is `Quiver.Hom.opEquiv`: it sends
`f : X ⟶ Y` to `f.op`, and a point `g : op Y ⟶ op X` back to `g.unop`. Stated as an equation of
equivalences, like Mathlib's `CategoryTheory.Functor.CorepresentableBy.coyoneda_homEquiv`: on
applied forms `simp` would first rewrite the type of the point through
`CategoryTheory.Functor.comp_obj`. -/
@[simp]
lemma opOpCompYonedaObj_homEquiv (X Y : C) :
    (opOpCompYonedaObj X).homEquiv (Y := Y) = Quiver.Hom.opEquiv :=
  (rfl)

/-- Restriction along a fully faithful functor `φ : C' ⥤ C` preserves corepresentations: if `Y` is
corepresented by `φ.obj A'`, then `φ ⋙ Y` is corepresented by `A'`, since morphisms out of `A'` are
the morphisms out of `φ.obj A'` between objects in the image of `φ`. -/
def whiskerLeft {C' : Type*} [Category* C'] {φ : C' ⥤ C} (hφ : φ.FullyFaithful) {A' : C'}
    (e : Y.CorepresentableBy (φ.obj A')) : (φ ⋙ Y).CorepresentableBy A' where
  homEquiv := hφ.homEquiv.trans e.homEquiv
  homEquiv_comp g f := by simp [e.homEquiv_comp]

/-- The restricted corepresentation classifies a morphism by its image under `φ`. The coercion
is taken with values in `Y.obj (φ.obj c)`, the `simp`-normal form of `(φ ⋙ Y).obj c`, so that
the left-hand side is in `simp`-normal form. -/
@[simp]
lemma whiskerLeft_homEquiv {C' : Type*} [Category* C'] {φ : C' ⥤ C} (hφ : φ.FullyFaithful)
    {A' : C'} (e : Y.CorepresentableBy (φ.obj A')) {c : C'} (f : A' ⟶ c) :
    DFunLike.coe (F := (A' ⟶ c) ≃ Y.obj (φ.obj c)) (e.whiskerLeft hφ).homEquiv f =
      e.homEquiv (φ.map f) :=
  (rfl)

end CategoryTheory.Functor.CorepresentableBy

namespace CategoryTheory

/-- A natural transformation `s : Y ⟶ Hom(R, -)` (universe-lifted) assigns to the image of a point
`y ∈ Y(B)` along `g : B ⟶ B'` the morphism `R ⟶ B` it assigns to `y`, followed by `g`. Not a
`simp` lemma: `simp` proves it from `NatTrans.naturality_apply` and the `simp` lemmas for
`uliftCoyoneda`. -/
lemma uliftCoyoneda_naturality_down {C : Type u} [Category.{v} C] {R : C}
    {Y : C ⥤ Type (max w v)} (s : Y ⟶ uliftCoyoneda.{w}.obj (Opposite.op R)) {B B' : C}
    (g : B ⟶ B') (y : Y.obj B) :
    (s.app B' (Y.map g y)).down = (s.app B y).down ≫ g :=
  congrArg ULift.down (NatTrans.naturality_apply s g y)

end CategoryTheory
