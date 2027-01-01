/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Span.Correspondence.Basic
public import TauCeti.CategoryTheory.Exact.BaseChange
public import TauCeti.CategoryTheory.Exact.Split
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Subobject.Lattice
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Kernel

/-!
# Quillen's Q-construction of an exact category

For an exact structure `E` on `C`, Quillen's category `Q(E)` has the objects of `C`. A morphism
`X ⟶ Y` is a span `X ↞ M ↣ Y` whose left leg is a deflation and whose right leg is an inflation,
taken up to an isomorphism of `M` compatible with both legs. The composite of `X ↞ M ↣ Y` and
`Y ↞ N ↣ Z` is the outer span of the pullback `M ×_Y N`: its projection to `M` is a deflation
because deflations are stable under base change, and its projection to `N` is an inflation
because inflations are stable under base change along deflations.

We obtain `Q(E)` as the category of correspondences
`TauCeti.CategoryTheory.Bicategory.CorrespondenceCat` whose
left legs are deflations and whose right legs are inflations. The classifying space of `Q(E)` is
the space whose loop space is the algebraic K-theory of `E`.

## Main definitions

* `TauCeti.ExactStructure.QConstruction E`: Quillen's category `Q(E)`.
* `TauCeti.ExactStructure.QConstruction.obj`: the object of `C` underlying an object of `Q(E)`.
* `TauCeti.ExactStructure.QConstruction.homMk`: the Q-morphism represented by a span.
* `TauCeti.ExactStructure.QConstruction.homLift`: a function on spans invariant under
  isomorphism of their middle objects, descended to Q-morphisms.
* `TauCeti.ExactStructure.QConstruction.ofInflation`: the Q-morphism `X ⟶ Y` of an inflation
  `X ↣ Y`.
* `TauCeti.ExactStructure.QConstruction.ofDeflation`: the reversed Q-morphism `Y ⟶ X` of a
  deflation `X ↞ Y`.
* `TauCeti.ExactStructure.QConstruction.ofIso`: the isomorphism of the Q-construction attached to
  an isomorphism of `C`.
* `TauCeti.ExactStructure.QConstruction.coreFunctor`: the faithful functor `e ↦ ofIso e` from the
  groupoid of isomorphisms of `C`.
* `TauCeti.ExactStructure.QConstruction.homFromZeroEquiv`: Q-morphisms out of the zero object
  are the admissible subobjects of the target.

## Main results

* `TauCeti.ExactStructure.QConstruction.homMk_eq_homMk_iff`: two spans represent the same
  Q-morphism exactly when they are isomorphic.
* `TauCeti.ExactStructure.QConstruction.homMk_comp_homMk`: composition is computed by any
  pullback of the inner legs.
* `TauCeti.ExactStructure.QConstruction.ofDeflation_comp_ofInflation`: every Q-morphism factors
  as a reversed deflation followed by an inflation; with `homMk_eq_homMk_iff` this normal form is
  unique up to isomorphism of its middle object.
* `TauCeti.ExactStructure.QConstruction.ofInflation_comp_ofDeflation`: an inflation followed by a
  reversed deflation is rewritten in normal form along a pullback square.
* `TauCeti.ExactStructure.QConstruction.ofInflation_inj` and
  `TauCeti.ExactStructure.QConstruction.ofDeflation_inj`: inflations and reversed deflations embed
  faithfully into the Q-construction.
* `TauCeti.ExactStructure.QConstruction.exists_homMk_of_ofDeflation_comp_eq`: a Q-morphism whose
  composite with a reversed deflation is the Q-morphism of a span is itself given by a span with
  the same inflation.
* `TauCeti.ExactStructure.QConstruction.mono_ofInflation`: the Q-morphism of an inflation is a
  monomorphism. In fact every Q-morphism is one, which
  `TauCeti/CategoryTheory/Exact/QConstruction/Opposite.lean` deduces by duality.
* `TauCeti.ExactStructure.QConstruction.isIso_homMk_iff`: a Q-morphism is invertible exactly when
  both legs of its span are isomorphisms of `C`.
* `TauCeti.ExactStructure.QConstruction.isIso_iff_exists_iso`: the isomorphisms of the
  Q-construction are exactly those `ofIso e` coming from isomorphisms `e` of `C`.
* `TauCeti.ExactStructure.QConstruction.subsingleton_hom_of_isZero`: there is at most one
  Q-morphism into a zero object.
* `TauCeti.ExactStructure.QConstruction.isZero_of_hom_of_isZero`: the source of a Q-morphism into
  a zero object is a zero object.
* `TauCeti.ExactStructure.QConstruction.comp_ofInflation_zero` and
  `TauCeti.ExactStructure.QConstruction.comp_ofDeflation_zero`: replacing `0` by another zero object
  `Z` in the Q-morphisms from `0` to `X` of the zero and of the whole subobject.
* `TauCeti.ExactStructure.QConstruction.isConnected`: the Q-construction is a connected
  category.
* `TauCeti.ExactStructure.QConstruction.ofInflation_zero_comp_ofDeflation`: for a conflation
  `X₁ ↣ X₂ ↠ X₃`, the zero subobject of `X₃` followed by the reversed deflation is the Q-morphism
  `0 ⟶ X₂` of the admissible subobject `X₁ ↣ X₂`.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Definition 6.1 and the remarks 6.1.1--6.1.2.
* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Propositions 2.15 and 2.16.
* The span bicategory `CategoryTheory.Span.SpanBicat` used here is Robin Carlier's
  formalization in Mathlib, `Mathlib/CategoryTheory/Bicategory/Span/Basic.lean`.
-/

public section

namespace TauCeti

open _root_.CategoryTheory Limits Bicategory Span TauCeti.CategoryTheory.Bicategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ExactStructure

variable (E : ExactStructure C)

/-- **Quillen's Q-construction** of an exact category. Its objects are those of `C`, and its
morphisms `X ⟶ Y` are the isomorphism classes of spans `X ↞ M ↣ Y` whose left leg is a
deflation and whose right leg is an inflation. -/
@[expose] def QConstruction : Type u :=
  CorrespondenceCat C E.deflations E.inflations

namespace QConstruction

/-- The category structure on the Q-construction, in which spans compose by pullback. -/
noncomputable instance : Category.{max u v} E.QConstruction :=
  inferInstanceAs (Category (CorrespondenceCat C E.deflations E.inflations))

/-- The object of the Q-construction attached to an object of `C`. -/
@[expose] noncomputable def mk (X : C) : E.QConstruction :=
  ⟨⟨X⟩⟩

variable {E} in
/-- The object of `C` underlying an object of the Q-construction. -/
@[expose] noncomputable def obj (Z : E.QConstruction) : C :=
  Z.as.of

/-- The object of `C` underlying `mk E X` is `X`. -/
@[simp]
theorem obj_mk (X : C) : (mk E X).obj = X :=
  rfl

/-- Every object of the Q-construction is `mk E` of its underlying object. -/
@[simp]
theorem mk_obj (Z : E.QConstruction) : mk E Z.obj = Z :=
  rfl

/-- Induction principle for objects of the Q-construction: a property holding for every object
coming from `C` holds for every object. -/
@[elab_as_elim]
theorem obj_induction {motive : E.QConstruction → Prop} (h : ∀ X : C, motive (mk E X))
    (Z : E.QConstruction) : motive Z :=
  mk_obj E Z ▸ h Z.obj

/-- Every object of the Q-construction comes from an object of `C`. -/
theorem mk_surjective : Function.Surjective (mk E) :=
  fun Z => ⟨Z.obj, mk_obj E Z⟩

/-- Distinct objects of `C` give distinct objects of the Q-construction. -/
theorem mk_injective : Function.Injective (mk E) :=
  fun _ _ h => by simpa using congrArg obj h

variable {E}

/-- The Q-morphism `X ⟶ Y` represented by a span `X ↞ M ↣ Y`, whose left leg `p` is a deflation
and whose right leg `i` is an inflation. -/
noncomputable def homMk {X Y M : C} (p : M ⟶ X) (hp : E.IsDeflation p) (i : M ⟶ Y)
    (hi : E.IsInflation i) : mk E X ⟶ mk E Y :=
  CorrespondenceCat.homMk p hp i hi

/-- Every Q-morphism is represented by a span. -/
theorem homMk_surjective {X Y : C} (f : mk E X ⟶ mk E Y) :
    ∃ (M : C) (p : M ⟶ X) (hp : E.IsDeflation p) (i : M ⟶ Y) (hi : E.IsInflation i),
      homMk p hp i hi = f :=
  CorrespondenceCat.homMk_surjective f

/-- Induction principle for Q-morphisms: a property holding for the Q-morphism of every span holds
for every Q-morphism. -/
@[elab_as_elim]
theorem hom_induction {X Y : C} {motive : (mk E X ⟶ mk E Y) → Prop}
    (h : ∀ (M : C) (p : M ⟶ X) (hp : E.IsDeflation p) (i : M ⟶ Y) (hi : E.IsInflation i),
      motive (homMk p hp i hi))
    (f : mk E X ⟶ mk E Y) : motive f :=
  CorrespondenceCat.hom_induction h f

/-- A function on spans `X ↞ M ↣ Y` that takes the same value on spans related by an isomorphism
of their middle objects compatible with both legs descends to the Q-morphisms `X ⟶ Y`. -/
noncomputable def homLift {X Y : C} {α : Sort*}
    (F : ∀ (M : C) (p : M ⟶ X), E.IsDeflation p → ∀ i : M ⟶ Y, E.IsInflation i → α)
    (hF : ∀ ⦃M M' : C⦄ (e : M ≅ M') ⦃p : M ⟶ X⦄ (hp : E.IsDeflation p) ⦃i : M ⟶ Y⦄
      (hi : E.IsInflation i) ⦃p' : M' ⟶ X⦄ (hp' : E.IsDeflation p') ⦃i' : M' ⟶ Y⦄
      (hi' : E.IsInflation i'), e.hom ≫ p' = p → e.hom ≫ i' = i →
        F M p hp i hi = F M' p' hp' i' hi') :
    (mk E X ⟶ mk E Y) → α :=
  CorrespondenceCat.homLift F hF

/-- Evaluating a function descended with `homLift` on the Q-morphism of a span returns its value
on that span. -/
@[simp]
theorem homLift_homMk {X Y M : C} {α : Sort*}
    (F : ∀ (M : C) (p : M ⟶ X), E.IsDeflation p → ∀ i : M ⟶ Y, E.IsInflation i → α)
    (hF : ∀ ⦃M M' : C⦄ (e : M ≅ M') ⦃p : M ⟶ X⦄ (hp : E.IsDeflation p) ⦃i : M ⟶ Y⦄
      (hi : E.IsInflation i) ⦃p' : M' ⟶ X⦄ (hp' : E.IsDeflation p') ⦃i' : M' ⟶ Y⦄
      (hi' : E.IsInflation i'), e.hom ≫ p' = p → e.hom ≫ i' = i →
        F M p hp i hi = F M' p' hp' i' hi')
    (p : M ⟶ X) (hp : E.IsDeflation p) (i : M ⟶ Y) (hi : E.IsInflation i) :
    homLift F hF (homMk p hp i hi) = F M p hp i hi :=
  CorrespondenceCat.homLift_homMk (Wₗ := E.deflations) (Wᵣ := E.inflations) F hF p hp i hi

/-- Two spans represent the same Q-morphism exactly when there is an isomorphism of their middle
objects compatible with both legs. -/
theorem homMk_eq_homMk_iff {X Y M M' : C} {p : M ⟶ X} {hp : E.IsDeflation p} {i : M ⟶ Y}
    {hi : E.IsInflation i} {p' : M' ⟶ X} {hp' : E.IsDeflation p'} {i' : M' ⟶ Y}
    {hi' : E.IsInflation i'} :
    homMk p hp i hi = homMk p' hp' i' hi' ↔ ∃ e : M ≅ M', e.hom ≫ p' = p ∧ e.hom ≫ i' = i :=
  CorrespondenceCat.homMk_eq_homMk_iff

/-- The identity Q-morphism is represented by the span of two identities. -/
theorem homMk_id (X : C) :
    homMk (𝟙 X) (E.isDeflation_id X) (𝟙 X) (E.isInflation_id X) = 𝟙 (mk E X) :=
  CorrespondenceCat.homMk_id X

/-- Evaluate a descended function at the identity span. -/
@[simp]
theorem homLift_id {X : C} {α : Sort*}
    (F : ∀ (M : C) (p : M ⟶ X), E.IsDeflation p → ∀ i : M ⟶ X, E.IsInflation i → α)
    (hF : ∀ ⦃M M' : C⦄ (e : M ≅ M') ⦃p : M ⟶ X⦄ (hp : E.IsDeflation p) ⦃i : M ⟶ X⦄
      (hi : E.IsInflation i) ⦃p' : M' ⟶ X⦄ (hp' : E.IsDeflation p') ⦃i' : M' ⟶ X⦄
      (hi' : E.IsInflation i'), e.hom ≫ p' = p → e.hom ≫ i' = i →
        F M p hp i hi = F M' p' hp' i' hi') :
    homLift F hF (𝟙 (mk E X)) = F X (𝟙 X) (E.isDeflation_id X) (𝟙 X) (E.isInflation_id X) := by
  rw [← homMk_id, homLift_homMk]

/-- A span whose two legs are the same isomorphism represents an identity Q-morphism. -/
@[simp]
theorem homMk_self {X M : C} (e : M ⟶ X) [IsIso e] {hp : E.IsDeflation e}
    {hi : E.IsInflation e} : homMk e hp e hi = 𝟙 (mk E X) :=
  CorrespondenceCat.homMk_self e

/-- **Composition in the Q-construction.** The composite of `X ↞ M ↣ Y` and `Y ↞ N ↣ Z` is
represented by the outer span of any pullback `P` of `M ↣ Y ↞ N`. -/
@[reassoc]
theorem homMk_comp_homMk {X Y Z M N P : C} {p : M ⟶ X} (hp : E.IsDeflation p) {i : M ⟶ Y}
    (hi : E.IsInflation i) {q : N ⟶ Y} (hq : E.IsDeflation q) {j : N ⟶ Z}
    (hj : E.IsInflation j) {a : P ⟶ M} {b : P ⟶ N} (sq : IsPullback a b i q) :
    homMk p hp i hi ≫ homMk q hq j hj =
      homMk (a ≫ p) (E.isDeflation_comp a p
          (E.isStableUnderBaseChange_deflations.of_isPullback sq.flip hq) hp)
        (b ≫ j) (E.isInflation_comp b j (E.isInflation_of_isPullback sq.flip hi hq) hj) :=
  CorrespondenceCat.homMk_comp_homMk (Wₗ := E.deflations) (Wᵣ := E.inflations) hp hi hq hj sq

/-- The Q-morphism `X ⟶ Y` of an inflation `i : X ↣ Y`, represented by the span `X ↞ X ↣ Y`. -/
noncomputable def ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) : mk E X ⟶ mk E Y :=
  CorrespondenceCat.ofHom i hi

/-- The reversed Q-morphism `Y ⟶ X` of a deflation `p : X ↠ Y`, represented by the span
`Y ↞ X ↣ X`. -/
noncomputable def ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) : mk E Y ⟶ mk E X :=
  CorrespondenceCat.ofHomRev p hp

/-- The Q-morphism of the identity inflation is the identity. -/
@[simp]
theorem ofInflation_id (X : C) : ofInflation (𝟙 X) (E.isInflation_id X) = 𝟙 (mk E X) :=
  CorrespondenceCat.ofHom_id X

/-- The reversed Q-morphism of the identity deflation is the identity. -/
@[simp]
theorem ofDeflation_id (X : C) : ofDeflation (𝟙 X) (E.isDeflation_id X) = 𝟙 (mk E X) :=
  CorrespondenceCat.ofHomRev_id X

/-- The Q-morphism of a composite of inflations is the composite of their Q-morphisms. -/
@[simp]
theorem ofInflation_comp {X Y Z : C} {i : X ⟶ Y} (hi : E.IsInflation i) {j : Y ⟶ Z}
    (hj : E.IsInflation j) :
    ofInflation (i ≫ j) (E.isInflation_comp i j hi hj) = ofInflation i hi ≫ ofInflation j hj :=
  CorrespondenceCat.ofHom_comp (Wₗ := E.deflations) (Wᵣ := E.inflations) hi hj

/-- The reversed Q-morphism of a composite of deflations is the composite of their reversed
Q-morphisms, in the opposite order. -/
@[simp]
theorem ofDeflation_comp {X Y Z : C} {p : X ⟶ Y} (hp : E.IsDeflation p) {q : Y ⟶ Z}
    (hq : E.IsDeflation q) :
    ofDeflation (p ≫ q) (E.isDeflation_comp p q hp hq) = ofDeflation q hq ≫ ofDeflation p hp :=
  CorrespondenceCat.ofHomRev_comp (Wₗ := E.deflations) (Wᵣ := E.inflations) hp hq

/-- **Normal form of a Q-morphism.** The Q-morphism of a span `X ↞ M ↣ Y` is the reversed
deflation `X ⟶ M` followed by the inflation `M ⟶ Y`. -/
@[reassoc (attr := simp)]
theorem ofDeflation_comp_ofInflation {X Y M : C} {p : M ⟶ X} (hp : E.IsDeflation p)
    {i : M ⟶ Y} (hi : E.IsInflation i) : ofDeflation p hp ≫ ofInflation i hi = homMk p hp i hi :=
  CorrespondenceCat.ofHomRev_comp_ofHom (Wₗ := E.deflations) (Wᵣ := E.inflations) hp hi

/-- An inflation followed by a reversed deflation is the reversed deflation followed by the
inflation of any pullback square of the two. -/
@[reassoc]
theorem ofInflation_comp_ofDeflation {X Y N P : C} {i : X ⟶ Y} (hi : E.IsInflation i)
    {q : N ⟶ Y} (hq : E.IsDeflation q) {a : P ⟶ X} {b : P ⟶ N} (sq : IsPullback a b i q) :
    ofInflation i hi ≫ ofDeflation q hq =
      ofDeflation a (E.isStableUnderBaseChange_deflations.of_isPullback sq.flip hq) ≫
        ofInflation b (E.isInflation_of_isPullback sq.flip hi hq) := by
  rw [ofDeflation_comp_ofInflation]
  exact CorrespondenceCat.ofHom_comp_ofHomRev (Wₗ := E.deflations) (Wᵣ := E.inflations) hi hq sq

/-- The Q-morphism of a span followed by a reversed deflation is the Q-morphism of the span obtained
from any pullback square of the inflation leg and the deflation. -/
@[reassoc]
theorem homMk_comp_ofDeflation {X Y M N P : C} {p : M ⟶ X} (hp : E.IsDeflation p) {i : M ⟶ Y}
    (hi : E.IsInflation i) {q : N ⟶ Y} (hq : E.IsDeflation q) {a : P ⟶ M} {b : P ⟶ N}
    (sq : IsPullback a b i q) :
    homMk p hp i hi ≫ ofDeflation q hq =
      homMk (a ≫ p) (E.isDeflation_comp a p
          (E.isStableUnderBaseChange_deflations.of_isPullback sq.flip hq) hp)
        b (E.isInflation_of_isPullback sq.flip hi hq) := by
  rw [← ofDeflation_comp_ofInflation, Category.assoc, ofInflation_comp_ofDeflation hi hq sq,
    ← Category.assoc, ← ofDeflation_comp, ofDeflation_comp_ofInflation]

/-- A span whose deflation leg is an identity represents the Q-morphism of its inflation leg. -/
@[simp]
theorem homMk_id_left {X Y : C} (hp : E.IsDeflation (𝟙 X)) (i : X ⟶ Y) (hi : E.IsInflation i) :
    homMk (𝟙 X) hp i hi = ofInflation i hi :=
  CorrespondenceCat.homMk_id_left (Wₗ := E.deflations) (Wᵣ := E.inflations) hp i hi

/-- A span whose inflation leg is an identity represents the reversed Q-morphism of its deflation
leg. -/
@[simp]
theorem homMk_id_right {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) (hi : E.IsInflation (𝟙 X)) :
    homMk p hp (𝟙 X) hi = ofDeflation p hp :=
  CorrespondenceCat.homMk_id_right (Wₗ := E.deflations) (Wᵣ := E.inflations) p hp hi

/-- On the Q-morphism of an inflation `i : X ↣ Y`, `homLift F hF` takes the value of
`F` on the span `X ↞ X ↣ Y`. -/
@[simp]
theorem homLift_ofInflation {X Y : C} {α : Sort*}
    (F : ∀ (M : C) (p : M ⟶ X), E.IsDeflation p → ∀ i : M ⟶ Y, E.IsInflation i → α)
    (hF : ∀ ⦃M M' : C⦄ (e : M ≅ M') ⦃p : M ⟶ X⦄ (hp : E.IsDeflation p) ⦃i : M ⟶ Y⦄
      (hi : E.IsInflation i) ⦃p' : M' ⟶ X⦄ (hp' : E.IsDeflation p') ⦃i' : M' ⟶ Y⦄
      (hi' : E.IsInflation i'), e.hom ≫ p' = p → e.hom ≫ i' = i →
        F M p hp i hi = F M' p' hp' i' hi')
    (i : X ⟶ Y) (hi : E.IsInflation i) :
    homLift F hF (ofInflation i hi) = F X (𝟙 X) (E.isDeflation_id X) i hi := by
  rw [← homMk_id_left (E.isDeflation_id X), homLift_homMk]

/-- On the reversed Q-morphism of a deflation `p : Y ↠ X`, `homLift F hF` takes the
value of `F` on the span `X ↞ Y ↣ Y`. -/
@[simp]
theorem homLift_ofDeflation {X Y : C} {α : Sort*}
    (F : ∀ (M : C) (p : M ⟶ X), E.IsDeflation p → ∀ i : M ⟶ Y, E.IsInflation i → α)
    (hF : ∀ ⦃M M' : C⦄ (e : M ≅ M') ⦃p : M ⟶ X⦄ (hp : E.IsDeflation p) ⦃i : M ⟶ Y⦄
      (hi : E.IsInflation i) ⦃p' : M' ⟶ X⦄ (hp' : E.IsDeflation p') ⦃i' : M' ⟶ Y⦄
      (hi' : E.IsInflation i'), e.hom ≫ p' = p → e.hom ≫ i' = i →
        F M p hp i hi = F M' p' hp' i' hi')
    (p : Y ⟶ X) (hp : E.IsDeflation p) :
    homLift F hF (ofDeflation p hp) = F Y p hp (𝟙 Y) (E.isInflation_id Y) := by
  rw [← homMk_id_right _ _ (E.isInflation_id Y), homLift_homMk]

/-- Distinct inflations give distinct Q-morphisms. -/
@[simp]
theorem ofInflation_inj {X Y : C} {i i' : X ⟶ Y} {hi : E.IsInflation i}
    {hi' : E.IsInflation i'} : ofInflation i hi = ofInflation i' hi' ↔ i = i' :=
  CorrespondenceCat.ofHom_inj

/-- Distinct deflations give distinct reversed Q-morphisms. -/
@[simp]
theorem ofDeflation_inj {X Y : C} {p p' : X ⟶ Y} {hp : E.IsDeflation p}
    {hp' : E.IsDeflation p'} : ofDeflation p hp = ofDeflation p' hp' ↔ p = p' :=
  CorrespondenceCat.ofHomRev_inj

/-- A reversed deflation followed by the Q-morphism of a span is the Q-morphism of the span whose
deflation leg is the composite deflation. -/
@[reassoc (attr := simp)]
theorem ofDeflation_comp_homMk {X X' Y M : C} {q : X' ⟶ X} (hq : E.IsDeflation q) {p : M ⟶ X'}
    (hp : E.IsDeflation p) {i : M ⟶ Y} (hi : E.IsInflation i) :
    ofDeflation q hq ≫ homMk p hp i hi = homMk (p ≫ q) (E.isDeflation_comp p q hp hq) i hi :=
  CorrespondenceCat.ofHomRev_comp_homMk (Wₗ := E.deflations) (Wᵣ := E.inflations) hq hp hi

/-- The Q-morphism of a span followed by an inflation is the Q-morphism of the span whose
inflation leg is the composite inflation. -/
@[reassoc (attr := simp)]
theorem homMk_comp_ofInflation {X Y Y' M : C} {p : M ⟶ X} (hp : E.IsDeflation p) {i : M ⟶ Y}
    (hi : E.IsInflation i) {j : Y ⟶ Y'} (hj : E.IsInflation j) :
    homMk p hp i hi ≫ ofInflation j hj = homMk p hp (i ≫ j) (E.isInflation_comp i j hi hj) :=
  CorrespondenceCat.homMk_comp_ofHom (Wₗ := E.deflations) (Wᵣ := E.inflations) hp hi hj

/-- If a reversed deflation `X ↞ V` followed by a Q-morphism `k` is the Q-morphism of a span
`X ↞ M ↣ Y`, then `k` is the Q-morphism of a span `V ↞ M ↣ Y` with the same inflation. -/
theorem exists_homMk_of_ofDeflation_comp_eq {X M V Y : C} {p : M ⟶ X}
    {hp : E.IsDeflation p} {i : M ⟶ Y} {hi : E.IsInflation i} {q : V ⟶ X} {hq : E.IsDeflation q}
    (k : mk E V ⟶ mk E Y) (hk : ofDeflation q hq ≫ k = homMk p hp i hi) :
    ∃ (r : M ⟶ V) (hr : E.IsDeflation r), r ≫ q = p ∧ homMk r hr i hi = k := by
  obtain ⟨N, r, hr, j, hj, rfl⟩ := homMk_surjective k
  rw [ofDeflation_comp_homMk, homMk_eq_homMk_iff] at hk
  obtain ⟨e, h₁, h₂⟩ := hk
  exact ⟨e.inv ≫ r, E.isDeflation_comp _ _ (E.isDeflation_of_isIso _) hr, by simp [← h₁],
    homMk_eq_homMk_iff.2 ⟨e.symm, by simp, by simp [← h₂]⟩⟩

/-- The Q-morphism of an inflation is a monomorphism. -/
instance mono_ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    Mono (ofInflation i hi) where
  right_cancellation {Z} f g h := by
    obtain ⟨M, p, hp, j, hj, rfl⟩ := homMk_surjective (X := Z.obj) f
    obtain ⟨N, q, hq, k, hk, rfl⟩ := homMk_surjective (X := Z.obj) g
    obtain ⟨e, h₁, h₂⟩ := homMk_eq_homMk_iff.1 ((homMk_comp_ofInflation hp hj hi).symm.trans
      (h.trans (homMk_comp_ofInflation hq hk hi)))
    have := hi.mono
    exact homMk_eq_homMk_iff.2 ⟨e, h₁, (cancel_mono i).1 (by simpa using h₂)⟩

/-- A span represents an identity Q-morphism exactly when its two legs are one and the same
isomorphism. -/
theorem homMk_eq_id_iff {X M : C} {p i : M ⟶ X} {hp : E.IsDeflation p} {hi : E.IsInflation i} :
    homMk p hp i hi = 𝟙 (mk E X) ↔ IsIso p ∧ p = i :=
  CorrespondenceCat.homMk_eq_id_iff

/-- **Isomorphisms of the Q-construction come from isomorphisms of `C`.** The Q-morphism of a
span is invertible exactly when both legs of the span are isomorphisms. -/
@[simp]
theorem isIso_homMk_iff {X Y M : C} {p : M ⟶ X} {hp : E.IsDeflation p} {i : M ⟶ Y}
    {hi : E.IsInflation i} : IsIso (homMk p hp i hi) ↔ IsIso p ∧ IsIso i :=
  CorrespondenceCat.isIso_homMk_iff

/-- The Q-morphism of an inflation is invertible exactly when the inflation is. -/
@[simp]
theorem isIso_ofInflation_iff {X Y : C} {i : X ⟶ Y} {hi : E.IsInflation i} :
    IsIso (ofInflation i hi) ↔ IsIso i :=
  CorrespondenceCat.isIso_ofHom_iff

/-- The reversed Q-morphism of a deflation is invertible exactly when the deflation is. -/
@[simp]
theorem isIso_ofDeflation_iff {X Y : C} {p : X ⟶ Y} {hp : E.IsDeflation p} :
    IsIso (ofDeflation p hp) ↔ IsIso p :=
  CorrespondenceCat.isIso_ofHomRev_iff

/-- The isomorphism of the Q-construction attached to an isomorphism `e` of `C`: the Q-morphism
of the inflation `e.hom`, with inverse the Q-morphism of the inflation `e.inv`. -/
noncomputable def ofIso {X Y : C} (e : X ≅ Y) : mk E X ≅ mk E Y :=
  CorrespondenceCat.ofIso e

@[simp]
theorem ofIso_hom {X Y : C} (e : X ≅ Y) :
    (ofIso e : mk E X ≅ mk E Y).hom = ofInflation e.hom (E.isInflation_of_isIso _) :=
  CorrespondenceCat.ofIso_hom e

@[simp]
theorem ofIso_inv {X Y : C} (e : X ≅ Y) :
    (ofIso e : mk E X ≅ mk E Y).inv = ofInflation e.inv (E.isInflation_of_isIso _) :=
  CorrespondenceCat.ofIso_inv e

/-- `ofIso` sends the identity isomorphism to the identity. -/
@[simp]
theorem ofIso_refl (X : C) : ofIso (Iso.refl X) = Iso.refl (mk E X) :=
  CorrespondenceCat.ofIso_refl X

/-- `ofIso` is compatible with composition of isomorphisms. -/
@[simp]
theorem ofIso_trans {X Y Z : C} (e : X ≅ Y) (f : Y ≅ Z) :
    ofIso (e ≪≫ f) = (ofIso e ≪≫ ofIso f : mk E X ≅ mk E Z) :=
  CorrespondenceCat.ofIso_trans e f

/-- `ofIso` is compatible with inverses of isomorphisms. -/
@[simp]
theorem ofIso_symm {X Y : C} (e : X ≅ Y) :
    ofIso e.symm = (ofIso e : mk E X ≅ mk E Y).symm :=
  CorrespondenceCat.ofIso_symm e

/-- For an isomorphism `e` of `C`, the reversed deflation `e.hom` is the inverse of `ofIso e`. -/
@[simp]
theorem ofDeflation_hom {X Y : C} (e : X ≅ Y) :
    ofDeflation e.hom (E.isDeflation_of_isIso _) = (ofIso e : mk E X ≅ mk E Y).inv :=
  CorrespondenceCat.ofHomRev_hom e

/-- For an isomorphism `e` of `C`, the reversed deflation `e.inv` is `ofIso e`. -/
@[simp]
theorem ofDeflation_inv {X Y : C} (e : X ≅ Y) :
    ofDeflation e.inv (E.isDeflation_of_isIso _) = (ofIso e : mk E X ≅ mk E Y).hom :=
  CorrespondenceCat.ofHomRev_inv e

/-- **The isomorphisms of the Q-construction are those of `C`.** A Q-morphism is an isomorphism
exactly when it is `ofIso e` for an isomorphism `e` of `C`. -/
theorem isIso_iff_exists_iso {X Y : C} (f : mk E X ⟶ mk E Y) :
    IsIso f ↔ ∃ e : X ≅ Y, f = (ofIso e).hom :=
  CorrespondenceCat.isIso_iff_exists_iso f

variable (E) in
/-- The functor from the groupoid of isomorphisms of `C` to the Q-construction which is the identity
on objects and sends an isomorphism `e` to the Q-isomorphism `ofIso e`. By `isIso_iff_exists_iso`,
its morphisms are all the isomorphisms of the Q-construction. -/
@[expose]
-- Exposed since the type of `coreFunctor_map` is only correct up to unfolding objects.
noncomputable def coreFunctor : Core C ⥤ E.QConstruction :=
  CorrespondenceCat.ofHomFunctor (Wₗ := E.deflations) (Wᵣ := E.inflations)
    (Core.inclusion C) fun _ _ f ↦ E.isInflation_of_isIso f.iso.hom

@[simp] theorem coreFunctor_obj (X : Core C) :
    (coreFunctor E).obj X = mk E X.of := rfl

@[simp] theorem coreFunctor_map {X Y : Core C} (f : X ⟶ Y) :
    (coreFunctor E).map f = (ofIso f.iso).hom := by
  simp only [coreFunctor, CorrespondenceCat.ofHomFunctor_map, Core.inclusion_map,
    ofIso_hom, ofInflation]
  -- The source and target of Core.inclusion are X.of and Y.of.
  exact CorrespondenceCat.ofHom_inj.2 rfl

/-- Distinct isomorphisms of `C` give distinct Q-morphisms. -/
instance : (coreFunctor E).Faithful :=
  inferInstanceAs (CorrespondenceCat.ofHomFunctor (Wₗ := E.deflations)
    (Wᵣ := E.inflations) (Core.inclusion C)
    (fun _ _ f ↦ E.isInflation_of_isIso f.iso.hom)).Faithful

open ZeroObject

/-- The admissible subobject of `Y` attached to a Q-morphism `0 ⟶ Y`: the image of the right
leg of any span representing it. -/
private noncomputable def toAdmissibleSubobject {Y : C} :
    (mk E 0 ⟶ mk E Y) → {P : Subobject Y // E.IsInflation P.arrow} :=
  homLift
    (fun _ _ _ i hi =>
      have := hi.mono
      ⟨Subobject.mk i, by
        rw [← Subobject.underlyingIso_hom_comp_eq_mk]
        exact E.isInflation_comp _ _ (E.isInflation_of_isIso _) hi⟩)
    fun _ _ e _ _ _ hi _ _ _ hi' _ he => by
      have := hi.mono
      have := hi'.mono
      exact Subtype.ext (Subobject.mk_eq_mk_of_comm _ _ e he)

private theorem toAdmissibleSubobject_homMk {Y M : C} {p : M ⟶ 0} {hp : E.IsDeflation p}
    {i : M ⟶ Y} {hi : E.IsInflation i} :
    haveI := hi.mono
    (toAdmissibleSubobject (homMk p hp i hi) : Subobject Y) = Subobject.mk i := by
  rw [toAdmissibleSubobject, homLift_homMk]

/-- **Q-morphisms out of zero are admissible subobjects.** A Q-morphism `0 ⟶ Y` is the same as a
subobject of `Y` whose inclusion is an inflation: the span `0 ↞ M ↣ Y` corresponds to the
subobject `M ↣ Y`. -/
noncomputable def homFromZeroEquiv (Y : C) :
    (mk E 0 ⟶ mk E Y) ≃ {P : Subobject Y // E.IsInflation P.arrow} where
  toFun := toAdmissibleSubobject
  invFun P :=
    homMk (0 : (P.val : C) ⟶ 0) (E.isDeflation_zero _) P.val.arrow P.property
  left_inv f := by
    obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
    have := hi.mono
    refine homMk_eq_homMk_iff.2 ⟨eqToIso (congrArg Subobject.underlying.obj
      toAdmissibleSubobject_homMk) ≪≫ Subobject.underlyingIso i, ?_, ?_⟩
    · exact (isZero_zero C).eq_of_tgt _ _
    · rw [Iso.trans_hom, eqToIso.hom, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
      exact Subobject.arrow_congr _ _ toAdmissibleSubobject_homMk
  right_inv P := Subtype.ext <| by
    rw [toAdmissibleSubobject_homMk]
    exact Subobject.mk_arrow P.val

/-- The equivalence `homFromZeroEquiv` sends the Q-morphism of a span `0 ↞ M ↣ Y` to the
subobject of `Y` cut out by its inflation leg `M ↣ Y`. -/
@[simp]
theorem homFromZeroEquiv_homMk {Y M : C} {p : M ⟶ 0} {hp : E.IsDeflation p} {i : M ⟶ Y}
    {hi : E.IsInflation i} :
    haveI := hi.mono
    (homFromZeroEquiv Y (homMk p hp i hi) : Subobject Y) = Subobject.mk i :=
  toAdmissibleSubobject_homMk

/-- The inverse of `homFromZeroEquiv` sends an admissible subobject `P ↣ Y` to the Q-morphism of
the span `0 ↞ P ↣ Y`. -/
@[simp]
theorem homFromZeroEquiv_symm_apply {Y : C} (P : {P : Subobject Y // E.IsInflation P.arrow}) :
    (homFromZeroEquiv Y).symm P =
      homMk (0 : (P.val : C) ⟶ 0) (E.isDeflation_zero _) P.val.arrow
        P.property :=
  (rfl)

/-- `homFromZeroEquiv` sends the Q-morphism of an inflation `0 ↣ Y` to the zero subobject `⊥` of
`Y`. -/
@[simp]
theorem homFromZeroEquiv_ofInflation {Y : C} {i : 0 ⟶ Y} {hi : E.IsInflation i} :
    (homFromZeroEquiv Y (ofInflation i hi) : Subobject Y) = ⊥ := by
  have := hi.mono
  rw [← homMk_id_left (E.isDeflation_id 0), homFromZeroEquiv_homMk]
  exact Subobject.mk_eq_bot_iff_zero.2 ((isZero_zero C).eq_of_src _ _)

/-- `homFromZeroEquiv` sends the reversed Q-morphism of a deflation `Y ↠ 0` to the whole
subobject `⊤` of `Y`. -/
@[simp]
theorem homFromZeroEquiv_ofDeflation {Y : C} {p : Y ⟶ 0} {hp : E.IsDeflation p} :
    (homFromZeroEquiv Y (ofDeflation p hp) : Subobject Y) = ⊤ := by
  rw [← homMk_id_right p hp (E.isInflation_id Y), homFromZeroEquiv_homMk]
  exact (Subobject.top_eq_id Y).symm

/-- The two Q-morphisms `0 ⟶ Y` given by the zero subobject `0 ↣ Y` and by the whole subobject
`Y ↣ Y` agree only when `Y` is a zero object. -/
theorem ofInflation_zero_eq_ofDeflation_zero_iff (Y : C) :
    ofInflation (0 : 0 ⟶ Y) (E.isInflation_zero Y) = ofDeflation (0 : Y ⟶ 0) (E.isDeflation_zero Y)
      ↔ IsZero Y := by
  rw [← homMk_id_left (E.isDeflation_id _), ← homMk_id_right _ _ (E.isInflation_id _),
    homMk_eq_homMk_iff]
  constructor
  · rintro ⟨e, -, he⟩
    simpa [IsZero.iff_id_eq_zero] using congrArg (e.inv ≫ ·) he
  · intro hY
    exact ⟨(isZero_zero C).iso hY, (isZero_zero C).eq_of_src _ _, hY.eq_of_tgt _ _⟩

/-- The Q-morphism of the inflation `0 ↣ Y`, the zero subobject of `Y`, factors through the
Q-morphism of every inflation `X ↣ Y`. -/
@[reassoc (attr := simp)]
theorem ofInflation_zero_comp_ofInflation {X Y : C} {i : X ⟶ Y} (hi : E.IsInflation i) :
    ofInflation (0 : 0 ⟶ X) (E.isInflation_zero X) ≫ ofInflation i hi =
      ofInflation (0 : 0 ⟶ Y) (E.isInflation_zero Y) := by
  rw [← ofInflation_comp, ofInflation_inj, zero_comp]

/-- The reversed Q-morphism of the deflation `X ↠ 0`, the whole subobject of `X`, factors through
the reversed Q-morphism of every deflation `X ↠ Y`. -/
@[reassoc (attr := simp)]
theorem ofDeflation_zero_comp_ofDeflation {X Y : C} {p : X ⟶ Y} (hp : E.IsDeflation p) :
    ofDeflation (0 : Y ⟶ 0) (E.isDeflation_zero Y) ≫ ofDeflation p hp =
      ofDeflation (0 : X ⟶ 0) (E.isDeflation_zero X) := by
  rw [← ofDeflation_comp, ofDeflation_inj, comp_zero]

/-- For a conflation `X₁ ↣ X₂ ↠ X₃`, the zero subobject of `X₃` followed by the reversed deflation
`X₂ ↠ X₃` is the Q-morphism `0 ⟶ X₂` of the admissible subobject `X₁ ↣ X₂`, because `X₁` is the
kernel of the deflation. By `ofDeflation_comp_ofInflation`, the whole subobject of `X₁` followed by
the inflation `X₁ ↣ X₂` is the same Q-morphism. -/
theorem ofInflation_zero_comp_ofDeflation {S : ShortComplex C} (hS : E.Conflation S) :
    ofInflation (0 : 0 ⟶ S.X₃) (E.isInflation_zero _) ≫ ofDeflation S.g (E.isDeflation_g hS) =
      homMk (0 : S.X₁ ⟶ 0) (E.isDeflation_zero _) S.f (E.isInflation_f hS) := by
  have sq : IsPullback S.f (0 : S.X₁ ⟶ 0) S.g (0 : 0 ⟶ S.X₃) :=
    IsPullback.of_isLimit_kernelFork (E.isKernelCokernelPair S hS).fIsKernel
  rw [ofInflation_comp_ofDeflation _ _ sq.flip, ofDeflation_comp_ofInflation]

/-- There is at most one Q-morphism into a zero object `Z`: in a span `X ↞ M ↣ Z` the inflation
`M ↣ Z` is a monomorphism, so `M` is a zero object too, and any two such spans are isomorphic. -/
theorem subsingleton_hom_of_isZero (X : C) {Z : C} (hZ : IsZero Z) :
    Subsingleton (mk E X ⟶ mk E Z) := ⟨fun f g ↦ by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  obtain ⟨M', p', hp', i', hi', rfl⟩ := homMk_surjective g
  have := hi.mono
  have := hi'.mono
  have hM : IsZero M := IsZero.of_mono i hZ
  exact homMk_eq_homMk_iff.2 ⟨hM.iso (IsZero.of_mono i' hZ), hM.eq_of_src _ _, hM.eq_of_src _ _⟩⟩

/-- The source of a Q-morphism into a zero object is a zero object: in a span `X ↞ M ↣ Z` with `Z`
zero, `M` is zero because `M ↣ Z` is a monomorphism, and so is `X` because `M ↠ X` is an
epimorphism. -/
theorem isZero_of_hom_of_isZero {X Z : C} (hZ : IsZero Z) (f : mk E X ⟶ mk E Z) : IsZero X := by
  obtain ⟨M, p, hp, i, hi, -⟩ := homMk_surjective f
  have := hp.epi
  have := hi.mono
  exact IsZero.of_epi p (IsZero.of_mono i hZ)

/-- A Q-morphism `Z ⟶ 0`, which exists only for a zero object `Z`, followed by the zero subobject
of `X` is the Q-morphism of any inflation `Z ↣ X`. -/
theorem comp_ofInflation_zero {X Z : C} (f : mk E Z ⟶ mk E 0) {i : Z ⟶ X}
    (hi : E.IsInflation i) :
    f ≫ ofInflation (0 : 0 ⟶ X) (E.isInflation_zero X) = ofInflation i hi := by
  have hZ := isZero_of_hom_of_isZero (isZero_zero C) f
  rw [(subsingleton_hom_of_isZero Z (isZero_zero C)).elim f (ofIso hZ.isoZero).hom, ofIso_hom,
    ← ofInflation_comp, ofInflation_inj]
  exact hZ.eq_of_src _ _

/-- A Q-morphism `Z ⟶ 0`, which exists only for a zero object `Z`, followed by the whole subobject
of `X` is the reversed Q-morphism of any deflation `X ↠ Z`. -/
theorem comp_ofDeflation_zero {X Z : C} (f : mk E Z ⟶ mk E 0) {p : X ⟶ Z}
    (hp : E.IsDeflation p) :
    f ≫ ofDeflation (0 : X ⟶ 0) (E.isDeflation_zero X) = ofDeflation p hp := by
  have hZ := isZero_of_hom_of_isZero (isZero_zero C) f
  rw [(subsingleton_hom_of_isZero Z (isZero_zero C)).elim f (ofIso hZ.isoZero).hom,
    ← ofDeflation_inv, ← ofDeflation_comp, ofDeflation_inj]
  exact hZ.eq_of_tgt _ _

/-- **The Q-construction is connected.** Every object `X` receives the Q-morphism of the inflation
`0 ↣ X`, so any two objects are joined through the zero object. -/
instance isConnected : IsConnected E.QConstruction :=
  have : Nonempty E.QConstruction := ⟨mk E 0⟩
  zigzag_isConnected fun X Y =>
    Zigzag.of_inv_hom (ofInflation (0 : (0 : C) ⟶ X.obj) (E.isInflation_zero X.obj))
      (ofInflation (0 : (0 : C) ⟶ Y.obj) (E.isInflation_zero Y.obj))

end QConstruction

end ExactStructure

end TauCeti
