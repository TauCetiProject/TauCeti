/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import TauCeti.CategoryTheory.Monoidal.Action.Prod
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import TauCeti.CategoryTheory.EpiMono

/-!
# The action category of a monoidal left action

Let a monoidal category `S` act on the left on a category `X`. The action category `⟨S, X⟩`
(`TauCeti.MonoidalActionCategory S X`) has the objects of `X`. A morphism `x ⟶ y` is represented
by a translation arrow: an object `s` of `S` together with a morphism `φ : s ⊙ₗ x ⟶ y` of `X`.
Two translation arrows `(s, φ)` and `(t, ψ)` represent the same morphism when some isomorphism
`e : s ≅ t` satisfies `e.hom ⊵ₗ x ≫ ψ = φ`. The identity of `x` is represented by
`(𝟙_ S, λₗ x)`, and `(s, φ)` followed by `(t, ψ)` is represented by
`(t ⊗ s, αₗ t s x ≫ t ⊴ₗ φ ≫ ψ)`; the coherence axioms of the action make this a category.

* Translating by the unit sends a morphism `f` of `X` to the morphism represented by
  `(𝟙_ S, λₗ x ≫ f)`. This is a functor `X ⥤ ⟨S, X⟩` which is the identity on objects. Every
  morphism of `⟨S, X⟩` is a translation morphism `x ⟶ s ⊙ₗ x` followed by the image of a
  morphism of `X`. If every object of `S` is isomorphic to the unit and the unit has no
  nontrivial automorphisms, as for the trivial monoidal category, then `X ⥤ ⟨S, X⟩` is an
  equivalence.
* A lax left-linear functor `F : X ⥤ Y` (Mathlib's `CategoryTheory.Functor.LaxLeftLinear`)
  induces a functor `F.mapMonoidalActionCategory : ⟨S, X⟩ ⥤ ⟨S, Y⟩`, sending `(s, φ)` to
  `(s, μₗ F s x ≫ F.map φ)`.
* If `S` acts on `X` and on `Y`, then it acts diagonally on `Y × X`. The projection `(y, x) ↦ y`
  from `⟨S, Y × X⟩` to `⟨S, Y⟩` is induced by the left-linear first projection, and each object
  `y` of `Y` gives a functor `x ↦ (y, x)` from `X` to `⟨S, Y × X⟩`.
* Quillen's category `S⁻¹X` is the action category `⟨S, S × X⟩` of the diagonal action of `S` on
  `S × X`, where `S` acts on itself by tensoring. A morphism `(s, x) ⟶ (s', x')` of `S⁻¹X` is
  represented by an object `t` of `S` with morphisms `t ⊗ s ⟶ s'` and `t ⊙ₗ x ⟶ x'`, up to
  isomorphism of `t`. It has the projection `(s, x) ↦ s` to `⟨S, S⟩` and the functors
  `x ↦ (s, x)` from `X`; for the unit this is the inclusion of `X` in `S⁻¹X`.
* If `S` is a groupoid, then the unit `𝟙_ S` is an initial object of `⟨S, S⟩`, so that `⟨S, S⟩`
  has a contractible classifying space (by
  `CategoryTheory.Limits.IsInitial.contractibleSpace_classifyingSpace`). Without the groupoid
  hypothesis the unit need not be initial: if `S` is the poset `ℕ` with addition as tensor
  product, then the morphisms `0 ⟶ y` of `⟨S, S⟩` correspond to the `s ≤ y`.

## Main definitions

* `TauCeti.MonoidalActionCategory S X`: the action category `⟨S, X⟩`.
* `TauCeti.MonoidalActionCategory.homMk`: the morphism represented by a translation arrow.
* `TauCeti.MonoidalActionCategory.homLift`: a function on morphisms defined on translation
  arrows.
* `TauCeti.MonoidalActionCategory.inclusion S X : X ⥤ ⟨S, X⟩`: translation by the unit.
* `TauCeti.MonoidalActionCategory.translationHom s x : x ⟶ s ⊙ₗ x`: the translation morphism.
* `CategoryTheory.Functor.mapMonoidalActionCategory F : ⟨S, X⟩ ⥤ ⟨S, Y⟩` for a lax left-linear
  `F : X ⥤ Y`.
* `TauCeti.MonoidalActionCategory.prodProj S Y X : ⟨S, Y × X⟩ ⥤ ⟨S, Y⟩`: the projection
  `(y, x) ↦ y`.
* `TauCeti.MonoidalActionCategory.toProd S X y : X ⥤ ⟨S, Y × X⟩`: the functor `x ↦ (y, x)`.
* `TauCeti.MonoidalActionCategory.Loc S X`: Quillen's category `S⁻¹X = ⟨S, S × X⟩`.
* `TauCeti.MonoidalActionCategory.locProj S X : S⁻¹X ⥤ ⟨S, S⟩`: the projection `(s, x) ↦ s`.
* `TauCeti.MonoidalActionCategory.toLoc X s : X ⥤ S⁻¹X`: the functor `x ↦ (s, x)`.

## Main results

* `TauCeti.MonoidalActionCategory.homMk_eq_homMk_iff`: when two translation arrows represent the
  same morphism.
* `TauCeti.MonoidalActionCategory.homMk_comp_homMk`: composition of represented morphisms.
* `TauCeti.MonoidalActionCategory.prod_homMk_eq_homMk_iff`,
  `TauCeti.MonoidalActionCategory.loc_homMk_eq_homMk_iff`: when two translation arrows represent
  the same morphism of `⟨S, Y × X⟩`, or of `S⁻¹X`, factor by factor.
* `TauCeti.MonoidalActionCategory.translationHom_comp_inclusion_map`: every morphism is a
  translation morphism followed by the image of a morphism of `X`.
* `TauCeti.MonoidalActionCategory.isEquivalence_inclusion`: the inclusion `X ⥤ ⟨S, X⟩` is an
  equivalence when every object of `S` is isomorphic to the unit and the unit has no nontrivial
  automorphisms.
* `TauCeti.MonoidalActionCategory.isIso_homMk_iff`: a translation arrow `(s, φ)` represents an
  isomorphism exactly when `s` is invertible and `φ` is an isomorphism.
* `TauCeti.MonoidalActionCategory.isInitialUnit`: for a groupoid `S`, the unit is initial in
  `⟨S, S⟩`.

## Implementation notes

The morphisms of `⟨S, X⟩` are a quotient of translation arrows. `homMk` and `homLift` do not
expose their definitions in terms of it: they are used through `homMk_surjective`,
`hom_induction`, `homMk_eq_homMk_iff`, `id_eq_homMk`, `homMk_comp_homMk` and `homLift_homMk`.

The functors `inclusion`, `CategoryTheory.Functor.mapMonoidalActionCategory`, `prodProj` and
`toProd` expose their definitions: the statements of their map lemmas, such as `inclusion_map`
and `translationHom_comp_inclusion_map`, use that their object maps are definitionally
`x ↦ ⟨x⟩`, `x ↦ ⟨F.obj x.of⟩`, `x ↦ ⟨x.of.1⟩` and `x ↦ ⟨(y, x)⟩`. With hidden definitions
these statements would only hold up to `eqToHom`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definitions 4.2, 4.7 and 4.7.1, pp. IV.37 and IV.41.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits

namespace TauCeti

/-- The action category `⟨S, X⟩` of a left action of a monoidal category `S` on a category `X`.
Its objects are those of `X`, and a morphism `x ⟶ y` is represented by an object `s` of `S`
together with a morphism `s ⊙ₗ x ⟶ y`, up to isomorphism of `s`
(`TauCeti.MonoidalActionCategory.homMk`). -/
@[ext]
structure MonoidalActionCategory (S : Type u₁) [Category.{v₁} S] [MonoidalCategory S]
    (X : Type u₂) [Category.{v₂} X] [MonoidalLeftAction S X] where
  /-- The object of `X` underlying an object of the action category. -/
  of : X

namespace MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {X : Type u₂} [Category.{v₂} X] [MonoidalLeftAction S X]

/-- The relation on translation arrows `s ⊙ₗ x ⟶ y` defining the morphisms of the action
category: `(s, φ)` and `(t, ψ)` are related when an isomorphism `e : s ≅ t` satisfies
`e.hom ⊵ₗ x ≫ ψ = φ`. -/
def homSetoid (x y : X) : Setoid (Σ s : S, s ⊙ₗ x ⟶ y) where
  r f g := ∃ e : f.1 ≅ g.1, e.hom ⊵ₗ x ≫ g.2 = f.2
  iseqv :=
    { refl _ := ⟨Iso.refl _, by simp⟩
      symm := fun ⟨e, he⟩ ↦ ⟨e.symm, by simp [← he]⟩
      trans := fun ⟨e, he⟩ ⟨e', he'⟩ ↦ ⟨e ≪≫ e', by simp [he', he]⟩ }

/-- The action category: a morphism `x ⟶ y` is a class of translation arrows `s ⊙ₗ x ⟶ y`; the
identity is represented by `λₗ x`, and `(s, φ)` followed by `(t, ψ)` is represented by
`(t ⊗ s, αₗ t s x ≫ t ⊴ₗ φ ≫ ψ)`. -/
instance : Category.{max u₁ v₂} (MonoidalActionCategory S X) where
  Hom x y := Quotient (homSetoid x.of y.of)
  id x := ⟦⟨𝟙_ S, (λₗ x.of).hom⟩⟧
  comp {x _ _} := Quotient.map₂ (fun f g ↦ ⟨g.1 ⊗ f.1, (αₗ g.1 f.1 x.of).hom ≫ g.1 ⊴ₗ f.2 ≫ g.2⟩)
    fun _ _ hf _ _ hg ↦ by
      obtain ⟨e, he⟩ := hf
      obtain ⟨e', he'⟩ := hg
      refine Exists.intro (e' ⊗ᵢ e) ?_
      have h := actionAssocIso_hom_naturality e'.hom e.hom (𝟙 x.of)
      simp only [actionHom_id] at h
      simp only [tensorIso_hom, reassoc_of% h, ← he, ← he', actionHom_def', actionHomRight_comp,
        Category.assoc, action_exchange_assoc]
  id_comp f := by
    induction f using Quotient.ind
    exact Quotient.sound ⟨ρ_ _, by simp⟩
  comp_id f := by
    induction f using Quotient.ind
    exact Quotient.sound ⟨λ_ _, by simp⟩
  assoc f g h := by
    induction f using Quotient.ind
    induction g using Quotient.ind
    induction h using Quotient.ind
    refine Quotient.sound ⟨(α_ _ _ _).symm, ?_⟩
    simp only [Iso.symm_hom, actionHomRight_comp, tensor_actionHomRight, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← associator_actionHom_assoc, inv_hom_actionHomLeft_assoc]

/-- The morphism of the action category represented by the translation arrow
`φ : s ⊙ₗ x ⟶ y`. -/
def homMk {x y : MonoidalActionCategory S X} (s : S) (φ : s ⊙ₗ x.of ⟶ y.of) : x ⟶ y :=
  ⟦⟨s, φ⟩⟧

/-- Every morphism of the action category is represented by a translation arrow. -/
lemma homMk_surjective {x y : MonoidalActionCategory S X} (f : x ⟶ y) :
    ∃ (s : S) (φ : s ⊙ₗ x.of ⟶ y.of), homMk s φ = f := by
  induction f using Quotient.ind with | _ f => exact ⟨f.1, f.2, rfl⟩

/-- Induction principle for morphisms of the action category: it suffices to prove a property
for the morphisms represented by translation arrows. -/
@[elab_as_elim]
lemma hom_induction {x y : MonoidalActionCategory S X} {motive : (x ⟶ y) → Prop}
    (homMk : ∀ (s : S) (φ : s ⊙ₗ x.of ⟶ y.of), motive (homMk s φ)) (f : x ⟶ y) : motive f := by
  obtain ⟨s, φ, rfl⟩ := homMk_surjective f
  exact homMk s φ

/-- Two translation arrows represent the same morphism exactly when an isomorphism `e : s ≅ t`
carries one to the other. -/
lemma homMk_eq_homMk_iff {x y : MonoidalActionCategory S X} {s t : S} (φ : s ⊙ₗ x.of ⟶ y.of)
    (ψ : t ⊙ₗ x.of ⟶ y.of) : homMk s φ = homMk t ψ ↔ ∃ e : s ≅ t, e.hom ⊵ₗ x.of ≫ ψ = φ :=
  Quotient.eq

/-- A function on the morphisms `x ⟶ y` of the action category, given by its values on translation
arrows, provided that these values do not change under reindexing along isomorphisms. -/
def homLift {x y : MonoidalActionCategory S X} {β : Sort*} (f : ∀ s : S, (s ⊙ₗ x.of ⟶ y.of) → β)
    (hf : ∀ (s t : S) (e : s ≅ t) (ψ : t ⊙ₗ x.of ⟶ y.of), f s (e.hom ⊵ₗ x.of ≫ ψ) = f t ψ) :
    (x ⟶ y) → β :=
  Quotient.lift (fun g ↦ f g.1 g.2) fun _ _ h ↦ by
    obtain ⟨e, he⟩ := h
    exact he ▸ hf _ _ e _

/-- The function `homLift f hf` takes the value `f s φ` on the morphism represented by `(s, φ)`. -/
@[simp]
lemma homLift_homMk {x y : MonoidalActionCategory S X} {β : Sort*}
    (f : ∀ s : S, (s ⊙ₗ x.of ⟶ y.of) → β)
    (hf : ∀ (s t : S) (e : s ≅ t) (ψ : t ⊙ₗ x.of ⟶ y.of), f s (e.hom ⊵ₗ x.of ≫ ψ) = f t ψ)
    (s : S) (φ : s ⊙ₗ x.of ⟶ y.of) : homLift f hf (homMk s φ) = f s φ :=
  (rfl)

end MonoidalActionCategory

end TauCeti

namespace CategoryTheory.Iso

open TauCeti TauCeti.MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {X : Type u₂} [Category.{v₂} X] [MonoidalLeftAction S X]

/-- Reindexing a translation arrow along an isomorphism `e : s ≅ t` does not change the morphism
of the action category that it represents. -/
@[simp]
lemma homMk_hom_actionHomLeft_comp {x y : MonoidalActionCategory S X} {s t : S} (e : s ≅ t)
    (ψ : t ⊙ₗ x.of ⟶ y.of) : homMk s (e.hom ⊵ₗ x.of ≫ ψ) = homMk t ψ :=
  (homMk_eq_homMk_iff _ _).2 ⟨e, rfl⟩

end CategoryTheory.Iso

namespace TauCeti.MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {X : Type u₂} [Category.{v₂} X] [MonoidalLeftAction S X]

/-- The identity of `x` is represented by the unit isomorphism `λₗ x : 𝟙_ S ⊙ₗ x ≅ x`. -/
lemma id_eq_homMk (x : MonoidalActionCategory S X) : 𝟙 x = homMk (𝟙_ S) (λₗ x.of).hom :=
  (rfl)

/-- The composite of the morphisms represented by `(s, φ)` and `(t, ψ)` is represented by
`(t ⊗ s, αₗ t s x ≫ t ⊴ₗ φ ≫ ψ)`. -/
@[reassoc (attr := simp)]
lemma homMk_comp_homMk {x y z : MonoidalActionCategory S X} (s : S) (φ : s ⊙ₗ x.of ⟶ y.of)
    (t : S) (ψ : t ⊙ₗ y.of ⟶ z.of) :
    homMk s φ ≫ homMk t ψ = homMk (t ⊗ s) ((αₗ t s x.of).hom ≫ t ⊴ₗ φ ≫ ψ) :=
  (rfl)

variable (S X) in
/-- The functor `X ⥤ ⟨S, X⟩` which is the identity on objects and sends a morphism `f` to its
translation by the unit, represented by `(𝟙_ S, λₗ x ≫ f)`. -/
@[expose, implicit_reducible, simps obj]
def inclusion : X ⥤ MonoidalActionCategory S X where
  obj x := ⟨x⟩
  map {x y} f := homMk (X := X) (x := ⟨x⟩) (y := ⟨y⟩) (𝟙_ S) ((λₗ x).hom ≫ f)
  map_id x := by simp [id_eq_homMk]
  map_comp f g := by
    rw [homMk_comp_homMk, ← (λ_ (𝟙_ S)).homMk_hom_actionHomLeft_comp]
    simp

/-- The translation of a morphism `f : x ⟶ y` of `X` by the unit is represented by
`(𝟙_ S, λₗ x ≫ f)`. -/
lemma inclusion_map {x y : X} (f : x ⟶ y) :
    (inclusion S X).map f = homMk (x := ⟨x⟩) (y := ⟨y⟩) (𝟙_ S) ((λₗ x).hom ≫ f) :=
  rfl

/-- The identity of `x` is the translation by the unit of the identity of `x.of`. -/
lemma id_eq_inclusion_map (x : MonoidalActionCategory S X) :
    𝟙 x = (inclusion S X).map (𝟙 x.of) :=
  ((inclusion S X).map_id x.of).symm

/-- The morphism represented by `φ : s ⊙ₗ x ⟶ y`, followed by the translation of `g : y ⟶ z` by
the unit, is represented by `φ ≫ g`. -/
@[reassoc (attr := simp)]
lemma homMk_comp_inclusion_map {x : MonoidalActionCategory S X} {y z : X} (s : S)
    (φ : s ⊙ₗ x.of ⟶ y) (g : y ⟶ z) :
    homMk (y := ⟨y⟩) s φ ≫ (inclusion S X).map g = homMk (y := ⟨z⟩) s (φ ≫ g) :=
  (homMk_comp_homMk s φ (𝟙_ S) ((λₗ y).hom ≫ g)).trans <|
    (homMk_eq_homMk_iff _ _).2 ⟨λ_ s, by simp⟩

/-- The translation of `g : x ⟶ y` by the unit, followed by the morphism represented by
`φ : s ⊙ₗ y ⟶ z`, is represented by `s ⊴ₗ g ≫ φ`. -/
@[reassoc (attr := simp)]
lemma inclusion_map_comp_homMk {x y : X} {z : MonoidalActionCategory S X} (g : x ⟶ y) (s : S)
    (φ : s ⊙ₗ y ⟶ z.of) :
    (inclusion S X).map g ≫ homMk (x := ⟨y⟩) s φ = homMk (x := ⟨x⟩) s (s ⊴ₗ g ≫ φ) :=
  (homMk_comp_homMk (𝟙_ S) ((λₗ x).hom ≫ g) s φ).trans <|
    (homMk_eq_homMk_iff _ _).2 ⟨ρ_ s, by simp⟩

/-- The translation morphism `x ⟶ s ⊙ₗ x` of the action category, represented by the identity
of `s ⊙ₗ x`. -/
def translationHom (s : S) (x : X) : (⟨x⟩ : MonoidalActionCategory S X) ⟶ ⟨s ⊙ₗ x⟩ :=
  homMk s (𝟙 _)

/-- The translation morphism `x ⟶ s ⊙ₗ x` is represented by the identity of `s ⊙ₗ x`. -/
lemma translationHom_def (s : S) (x : X) :
    translationHom s x = homMk (x := ⟨x⟩) (y := ⟨s ⊙ₗ x⟩) s (𝟙 _) :=
  (rfl)

/-- The morphism represented by `φ : s ⊙ₗ x ⟶ y` is the translation morphism `x ⟶ s ⊙ₗ x`
followed by the translation of `φ` by the unit. -/
@[reassoc (attr := simp)]
lemma translationHom_comp_inclusion_map (s : S) {x y : X} (φ : s ⊙ₗ x ⟶ y) :
    translationHom s x ≫ (inclusion S X).map φ = homMk (x := ⟨x⟩) (y := ⟨y⟩) s φ := by
  rw [translationHom_def, homMk_comp_inclusion_map, Category.id_comp]

section Invertible

open MonoidalCategory (IsInvertible)

/-- If `t ⊗ s` is isomorphic to the unit, the translation morphism by `s` followed by the one by `t`
is an isomorphism. -/
private lemma isIso_translationHom_comp_translationHom {s t : S} (e : t ⊗ s ≅ 𝟙_ S) (x : X) :
    IsIso (translationHom s x ≫ translationHom t (s ⊙ₗ x)) := by
  have h : (translationHom s x ≫ translationHom t (s ⊙ₗ x)) ≫
      (inclusion S X).map ((αₗ t s x).inv ≫ e.hom ⊵ₗ x ≫ (λₗ x).hom) = 𝟙 _ := by
    rw [Category.assoc, translationHom_comp_inclusion_map, translationHom_def, homMk_comp_homMk,
      id_eq_homMk]
    exact (homMk_eq_homMk_iff _ _).2 ⟨e, by simp⟩
  have : IsIso ((translationHom s x ≫ translationHom t (s ⊙ₗ x)) ≫
      (inclusion S X).map ((αₗ t s x).inv ≫ e.hom ⊵ₗ x ≫ (λₗ x).hom)) := h ▸ inferInstance
  exact .of_isIso_comp_right _ ((inclusion S X).map ((αₗ t s x).inv ≫ e.hom ⊵ₗ x ≫ (λₗ x).hom))

/-- The translation morphism `x ⟶ s ⊙ₗ x` by an invertible object `s` is an isomorphism. -/
instance isIso_translationHom (s : S) [IsInvertible s] (x : X) : IsIso (translationHom s x) := by
  obtain ⟨t, ⟨e⟩, ⟨e'⟩⟩ := IsInvertible.exists_tensorIso s
  have h₁ := isIso_translationHom_comp_translationHom e' x
  have h₂ := isIso_translationHom_comp_translationHom e (s ⊙ₗ x)
  have := IsIso.of_isIso_comp_of_isIso_comp h₁ h₂
  exact .of_isIso_comp_right _ (translationHom t (s ⊙ₗ x))

/-- The morphism represented by `φ : s ⊙ₗ x ⟶ y` is an isomorphism exactly when `s` is invertible
and `φ` is an isomorphism. -/
lemma isIso_homMk_iff {x y : MonoidalActionCategory S X} {s : S} (φ : s ⊙ₗ x.of ⟶ y.of) :
    IsIso (homMk s φ) ↔ IsInvertible s ∧ IsIso φ := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · obtain ⟨t, ψ, h⟩ := homMk_surjective (inv (homMk s φ))
    have h₁ := IsIso.hom_inv_id (homMk s φ)
    have h₂ := IsIso.inv_hom_id (homMk s φ)
    rw [← h, homMk_comp_homMk, id_eq_homMk, homMk_eq_homMk_iff] at h₁ h₂
    obtain ⟨e, he⟩ := h₁
    obtain ⟨e', he'⟩ := h₂
    have hs : IsInvertible s := .of_tensorIso e' e
    have : (actionLeft X t).IsEquivalence :=
      actionLeftEquivOfIso_functor X e' e ▸ (actionLeftEquivOfIso X e' e).isEquivalence_functor
    have : IsIso (t ⊴ₗ φ ≫ ψ) := .of_isIso_fac_left (f := (αₗ t s x.of).hom) he.symm
    have : IsIso (s ⊴ₗ ψ ≫ φ) := .of_isIso_fac_left (f := (αₗ s t y.of).hom) he'.symm
    have : IsIso (t ⊴ₗ s ⊴ₗ ψ ≫ t ⊴ₗ φ) := by
      rw [← actionHomRight_comp]
      infer_instance
    have : IsIso ((actionLeft X t).map φ) := IsIso.of_isIso_comp_of_isIso_comp this ‹_›
    exact ⟨hs, isIso_of_reflects_iso φ (actionLeft X t)⟩
  · rw [← translationHom_comp_inclusion_map]
    infer_instance

/-- Two objects `x` and `y` are isomorphic in the action category exactly when `s ⊙ₗ x ≅ y` for an
invertible object `s`. -/
lemma nonempty_iso_iff {x y : MonoidalActionCategory S X} :
    Nonempty (x ≅ y) ↔ ∃ s : S, IsInvertible s ∧ Nonempty (s ⊙ₗ x.of ≅ y.of) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨s, hs, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨s, φ, h⟩ := homMk_surjective e.hom
    obtain ⟨hs, _⟩ := (isIso_homMk_iff φ).1 (h ▸ inferInstance)
    exact ⟨s, hs, ⟨asIso φ⟩⟩
  · have := (isIso_homMk_iff (x := x) (y := y) e.hom).2 ⟨hs, inferInstance⟩
    exact ⟨asIso (homMk s e.hom)⟩

end Invertible

section Groupoid

variable (S) in
/-- If `S` is a groupoid, the unit `𝟙_ S` is an initial object of the action category `⟨S, S⟩`:
the morphism `𝟙_ S ⟶ y` represented by `ρ_ y` is the only one, since a translation arrow
`s ⊗ 𝟙_ S ⟶ y` is an isomorphism. -/
def isInitialUnit [IsGroupoid S] : IsInitial (⟨𝟙_ S⟩ : MonoidalActionCategory S S) :=
  IsInitial.ofUniqueHom (fun y ↦ homMk y.of (ρ_ y.of).hom) fun y f ↦ by
    induction f using hom_induction with
    | homMk s φ => exact (homMk_eq_homMk_iff _ _).2 ⟨(ρ_ s).symm ≪≫ asIso φ, by simp⟩

/-- If `S` is a groupoid, the action category `⟨S, S⟩` has an initial object, so that its
classifying space is contractible. -/
instance [IsGroupoid S] : HasInitial (MonoidalActionCategory S S) :=
  (isInitialUnit S).hasInitial

end Groupoid

section Trivial

/-- Two morphisms of `X` become equal in the action category exactly when they differ by an
automorphism of the unit of `S`. -/
lemma inclusion_map_eq_inclusion_map_iff {x y : X} (f g : x ⟶ y) :
    (inclusion S X).map f = (inclusion S X).map g ↔
      ∃ e : 𝟙_ S ≅ 𝟙_ S, e.hom ⊵ₗ x ≫ (λₗ x).hom ≫ g = (λₗ x).hom ≫ f :=
  homMk_eq_homMk_iff _ _

/-- If the unit of `S` has no nontrivial automorphisms, then the inclusion `X ⥤ ⟨S, X⟩` is
faithful. -/
lemma faithful_inclusion [Subsingleton (𝟙_ S ≅ 𝟙_ S)] : (inclusion S X).Faithful where
  map_injective {x y} f g h := by
    obtain ⟨e, he⟩ := (inclusion_map_eq_inclusion_map_iff f g).1 h
    rw [Subsingleton.elim e (Iso.refl _), Iso.refl_hom, id_actionHomLeft, Category.id_comp] at he
    exact ((cancel_epi _).1 he).symm

/-- If every object of `S` is isomorphic to the unit, then the inclusion `X ⥤ ⟨S, X⟩` is
full. -/
lemma full_inclusion (h : ∀ s : S, Nonempty (s ≅ 𝟙_ S)) : (inclusion S X).Full where
  map_surjective {x y} f := by
    induction f using hom_induction with
    | homMk s φ =>
      obtain ⟨e⟩ := h s
      exact ⟨(λₗ x).inv ≫ e.inv ⊵ₗ x ≫ φ,
        (homMk_eq_homMk_iff _ _).2 ⟨e.symm, (Iso.hom_inv_id_assoc _ _).symm⟩⟩

/-- The inclusion `X ⥤ ⟨S, X⟩` is the identity on objects, so it is essentially surjective. -/
instance : (inclusion S X).EssSurj where
  mem_essImage x := ⟨x.of, ⟨Iso.refl _⟩⟩

/-- If every object of `S` is isomorphic to the unit and the unit has no nontrivial
automorphisms, for instance if `S` is the trivial monoidal category, then the inclusion
`X ⥤ ⟨S, X⟩` is an equivalence of categories. -/
lemma isEquivalence_inclusion [Subsingleton (𝟙_ S ≅ 𝟙_ S)] (h : ∀ s : S, Nonempty (s ≅ 𝟙_ S)) :
    (inclusion S X).IsEquivalence :=
  have := faithful_inclusion (S := S) (X := X)
  have := full_inclusion (X := X) h
  { }

end Trivial

end TauCeti.MonoidalActionCategory

namespace CategoryTheory.Functor

open TauCeti TauCeti.MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {X : Type u₂} [Category.{v₂} X] [MonoidalLeftAction S X]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalLeftAction S Y]

/-- A lax left-linear functor `F : X ⥤ Y` induces a functor `⟨S, X⟩ ⥤ ⟨S, Y⟩` of action
categories, sending the morphism represented by `(s, φ)` to the morphism represented by
`(s, μₗ F s x ≫ F.map φ)`. -/
@[expose, implicit_reducible, simps obj]
def mapMonoidalActionCategory (F : X ⥤ Y) [F.LaxLeftLinear S] :
    MonoidalActionCategory S X ⥤ MonoidalActionCategory S Y where
  obj x := ⟨F.obj x.of⟩
  map {x y} := homLift (fun s φ ↦ homMk (x := ⟨F.obj x.of⟩) (y := ⟨F.obj y.of⟩) s
      (LaxLeftLinear.μₗ F s x.of ≫ F.map φ))
    fun _ _ e _ ↦ (homMk_eq_homMk_iff _ _).2 ⟨e, by simp⟩
  map_id x := by
    simp only [id_eq_homMk, homLift_homMk]
    exact (homMk_eq_homMk_iff _ _).2 ⟨Iso.refl _, by simp⟩
  map_comp f g := by
    induction f using hom_induction with | homMk s φ => ?_
    induction g using hom_induction with | homMk t ψ => ?_
    simp only [homMk_comp_homMk, homLift_homMk]
    exact (homMk_eq_homMk_iff _ _).2 ⟨Iso.refl _, by simp⟩

variable (F : X ⥤ Y) [F.LaxLeftLinear S]

/-- The functor induced by a lax left-linear functor `F` sends the morphism represented by
`(s, φ)` to the morphism represented by `(s, μₗ F s x ≫ F.map φ)`. -/
@[simp]
lemma mapMonoidalActionCategory_map_homMk {x y : MonoidalActionCategory S X} (s : S)
    (φ : s ⊙ₗ x.of ⟶ y.of) :
    F.mapMonoidalActionCategory.map (homMk s φ) =
      homMk (x := ⟨F.obj x.of⟩) (y := ⟨F.obj y.of⟩) s (LaxLeftLinear.μₗ F s x.of ≫ F.map φ) :=
  (rfl)

/-- The functor induced by a lax left-linear functor `F` sends the translation of a morphism `f`
of `X` by the unit to the translation of `F.map f`. -/
@[simp]
lemma mapMonoidalActionCategory_map_inclusion_map {x y : X} (f : x ⟶ y) :
    F.mapMonoidalActionCategory.map ((inclusion S X).map f) = (inclusion S Y).map (F.map f) := by
  simp [inclusion_map]

/-- The functor induced by a lax left-linear functor `F` is compatible with the inclusions:
`inclusion S X ⋙ F.mapMonoidalActionCategory ≅ F ⋙ inclusion S Y`, with identity components. -/
def inclusionCompMapMonoidalActionCategoryIso :
    inclusion S X ⋙ F.mapMonoidalActionCategory ≅ F ⋙ inclusion S Y :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by simp

/-- The components of `F.inclusionCompMapMonoidalActionCategoryIso` are identities. -/
@[simp]
lemma inclusionCompMapMonoidalActionCategoryIso_hom_app (x : X) :
    (F.inclusionCompMapMonoidalActionCategoryIso (S := S)).hom.app x = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `F.inclusionCompMapMonoidalActionCategoryIso` are
identities. -/
@[simp]
lemma inclusionCompMapMonoidalActionCategoryIso_inv_app (x : X) :
    (F.inclusionCompMapMonoidalActionCategoryIso (S := S)).inv.app x = 𝟙 _ :=
  (rfl)

end CategoryTheory.Functor

namespace TauCeti.MonoidalActionCategory

section Prod

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalLeftAction S Y]
  {X : Type u₃} [Category.{v₃} X] [MonoidalLeftAction S X]

/-- Two translation arrows of `⟨S, Y × X⟩` represent the same morphism exactly when an isomorphism
`e : s ≅ t` carries one to the other in both factors. -/
lemma prod_homMk_eq_homMk_iff {x y : MonoidalActionCategory S (Y × X)} {s t : S}
    (φ : s ⊙ₗ x.of ⟶ y.of) (ψ : t ⊙ₗ x.of ⟶ y.of) :
    homMk s φ = homMk t ψ ↔
      ∃ e : s ≅ t, e.hom ⊵ₗ x.of.1 ≫ ψ.1 = φ.1 ∧ e.hom ⊵ₗ x.of.2 ≫ ψ.2 = φ.2 := by
  rw [homMk_eq_homMk_iff]
  exact exists_congr fun e ↦ ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h ↦ Prod.hom_ext h.1 h.2⟩

variable (S Y X) in
/-- The projection `⟨S, Y × X⟩ ⥤ ⟨S, Y⟩`, `(y, x) ↦ y`, for the diagonal action of `S` on `Y × X`,
induced by the left-linear first projection `Y × X ⥤ Y`. -/
@[expose, implicit_reducible]
def prodProj : MonoidalActionCategory S (Y × X) ⥤ MonoidalActionCategory S Y :=
  (CategoryTheory.Prod.fst Y X).mapMonoidalActionCategory

/-- The projection `⟨S, Y × X⟩ ⥤ ⟨S, Y⟩` sends `(y, x)` to `y`. -/
@[simp]
lemma prodProj_obj (x : MonoidalActionCategory S (Y × X)) :
    (prodProj S Y X).obj x = ⟨x.of.1⟩ :=
  rfl

/-- The projection `⟨S, Y × X⟩ ⥤ ⟨S, Y⟩` sends the morphism represented by `(t, φ)` to the
morphism represented by `(t, φ.1)`. -/
@[simp]
lemma prodProj_map_homMk {x y : MonoidalActionCategory S (Y × X)} (t : S)
    (φ : t ⊙ₗ x.of ⟶ y.of) :
    (prodProj S Y X).map (homMk t φ) = homMk (x := ⟨x.of.1⟩) (y := ⟨y.of.1⟩) t φ.1 :=
  congrArg (homMk t) (Category.id_comp φ.1)

/-- The projection `⟨S, Y × X⟩ ⥤ ⟨S, Y⟩` sends the translation of a morphism `f` of `Y × X` by the
unit to the translation of `f.1`. -/
@[simp]
lemma prodProj_map_inclusion_map {p q : Y × X} (f : p ⟶ q) :
    (prodProj S Y X).map ((inclusion S (Y × X)).map f) = (inclusion S Y).map f.1 :=
  (CategoryTheory.Prod.fst Y X).mapMonoidalActionCategory_map_inclusion_map f

variable (S X) in
/-- For an object `y` of `Y`, the functor `X ⥤ ⟨S, Y × X⟩` sending `x` to `(y, x)` and a morphism
to its translation by the unit. -/
@[expose, implicit_reducible]
def toProd (y : Y) : X ⥤ MonoidalActionCategory S (Y × X) :=
  ((Functor.const X).obj y).prod' (𝟭 X) ⋙ inclusion S (Y × X)

/-- The functor `X ⥤ ⟨S, Y × X⟩` for `y` sends `x` to `(y, x)`. -/
@[simp]
lemma toProd_obj (y : Y) (x : X) : (toProd S X y).obj x = ⟨(y, x)⟩ :=
  rfl

/-- The functor `X ⥤ ⟨S, Y × X⟩` for `y` sends a morphism `f` to the translation by the unit of the
morphism `(𝟙 y, f)` of `Y × X`. -/
lemma toProd_map (y : Y) {x x' : X} (f : x ⟶ x') :
    (toProd S X y).map f = (inclusion S (Y × X)).map (Prod.mkHom (𝟙 y) f) :=
  rfl

/-- The functor `X ⥤ ⟨S, Y × X⟩` for `y`, followed by the projection to `⟨S, Y⟩`, is constant
at `y`. -/
lemma toProd_comp_prodProj (y : Y) :
    toProd S X y ⋙ prodProj S Y X = (Functor.const X).obj ⟨y⟩ :=
  Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by simp [toProd_map]

end Prod

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {X : Type u₂} [Category.{v₂} X] [MonoidalLeftAction S X]

section Loc

variable (S X) in
/-- Quillen's category `S⁻¹X`: the action category `⟨S, S × X⟩` of the diagonal action of `S`
on `S × X`, where `S` acts on itself by tensoring. A morphism `(s, x) ⟶ (s', x')` is represented
by an object `t` of `S` with morphisms `t ⊗ s ⟶ s'` and `t ⊙ₗ x ⟶ x'`, up to isomorphism of
`t`. -/
abbrev Loc : Type (max u₁ u₂) := MonoidalActionCategory S (S × X)

variable (S X) in
/-- The projection `S⁻¹X ⥤ ⟨S, S⟩`, `(s, x) ↦ s`: the case `Y = S` of
`TauCeti.MonoidalActionCategory.prodProj`. -/
abbrev locProj : Loc S X ⥤ MonoidalActionCategory S S :=
  prodProj S S X

/-- Two translation arrows of `S⁻¹X` represent the same morphism exactly when an isomorphism
`e : s ≅ t` carries one to the other in both factors. -/
lemma loc_homMk_eq_homMk_iff {x y : Loc S X} {s t : S} (φ : s ⊙ₗ x.of ⟶ y.of)
    (ψ : t ⊙ₗ x.of ⟶ y.of) :
    homMk s φ = homMk t ψ ↔
      ∃ e : s ≅ t, e.hom ▷ x.of.1 ≫ ψ.1 = φ.1 ∧ e.hom ⊵ₗ x.of.2 ≫ ψ.2 = φ.2 :=
  prod_homMk_eq_homMk_iff φ ψ

variable (X) in
/-- For an object `s` of `S`, the functor `X ⥤ S⁻¹X` sending `x` to `(s, x)` and a morphism to
its translation by the unit: the case `Y = S` of `TauCeti.MonoidalActionCategory.toProd`. For
`s = 𝟙_ S` this is the inclusion of `X` in `S⁻¹X`. -/
abbrev toLoc (s : S) : X ⥤ Loc S X :=
  toProd S X s

end Loc

end TauCeti.MonoidalActionCategory
