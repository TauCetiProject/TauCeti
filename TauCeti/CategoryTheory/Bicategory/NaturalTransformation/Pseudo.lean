/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import Mathlib.CategoryTheory.Groupoid
public import TauCeti.CategoryTheory.Bicategory.Basic
public import TauCeti.CategoryTheory.Category.Cat

/-!
# Whiskering strong transformations by a pseudofunctor

For a pseudofunctor `P : B ⥤ᵖ B'` and a strong transformation `η : F ⟶ G` between pseudofunctors
`F G : B' ⥤ᵖ C`, the strong transformation `P.whiskerLeft η : P.comp F ⟶ P.comp G` has
components `η.app (P.obj a)` and naturality isomorphisms `η.naturality (P.map f)`. This is the
bicategorical analogue of `Functor.whiskerLeft`. Restricting a strong transformation along an
inclusion of bicategories, for instance to a fiber of a product of locally discrete
bicategories, is an instance of this construction. Extensionality for strong transformations and
invertible modifications (`StrongTrans.ext`, `StrongTrans.hext`,
`StrongTrans.hext_of_naturality_hom`, `StrongTrans.iso_hext`)
supports reasoning across equal pseudofunctors.

Whiskering preserves identities and composites up to the invertible modifications
`Pseudofunctor.whiskerLeftId` and `Pseudofunctor.whiskerLeftComp`, whose components are
identities. The file also records `Pseudofunctor.StrongTrans.isoApp`, the component
`η.app a ≅ θ.app a` of an invertible modification `η ≅ θ`, analogous to `Iso.app` for natural
isomorphisms, and, for values in `Cat`, the components of a pasting of invertible modifications
(`Pseudofunctor.StrongTrans.pasteIso_hom_as_app_toNatTrans_app`). Conversely,
`StrongTrans.isIso_of_isIso_app` proves that a modification is
invertible whenever all its components are invertible. Consequently, strong transformations into
a `Cat`-valued pseudofunctor whose fibres are groupoids form a groupoid
(`Pseudofunctor.isGroupoid_hom`).

The last section restates the unit and composition conditions of a strong transformation for the
comparisons `F.mapId'` and `F.mapComp'` at `1`-morphisms that are only propositionally identities
or composites (`StrongTrans.naturality_id'_inv`, `StrongTrans.naturality_comp'_hom`,
`StrongTrans.naturality_comp'_inv`). Over a strict bicategory, it deduces that a strong
transformation is compatible with the isomorphisms `F t ≫ F r ≅ F l ≫ F b` of a commutative
square (`StrongTrans.naturality_isoMapOfCommSq`). It also records the naturality condition of a
strong transformation at an identity `2`-cell for arbitrary `1`-morphisms
(`Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id`), which applies by unification to goals
whose `1`-morphisms are values of composite pseudofunctors. For a locally discrete source,
`Pseudofunctor.naturality_naturality_of_locallyDiscrete` shows that any family of naturality
isomorphisms satisfies naturality with respect to `2`-cells. For values in `Cat`, this gives the
constructor `Pseudofunctor.StrongTrans.ofComponents` of a strong transformation from functors
between the fibres, natural isomorphisms comparing them with the pullback functors, and the unit and
composition coherences of these isomorphisms stated on objects, as equations between morphisms in
the fibres of the target. When the naturality isomorphisms are identities, the composition coherence
follows from `CategoryTheory.Category.comp_eq_comp_comp_of_eq_id`.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- The whiskering `P.whiskerLeft η : P.comp F ⟶ P.comp G` of a strong transformation
`η : F ⟶ G` by a pseudofunctor `P`. Its component at `a` is `η.app (P.obj a)` and its
naturality isomorphism at `f` is `η.naturality (P.map f)`. -/
-- The body is exposed so that the components and naturality isomorphisms of the whiskering are
-- definitionally those of `η`; otherwise `whiskerLeft_naturality` cannot even be stated.
@[expose, simps]
def whiskerLeft (P : B ⥤ᵖ B') {F G : B' ⥤ᵖ C} (η : F ⟶ G) : P.comp F ⟶ P.comp G where
  app a := η.app (P.obj a)
  naturality f := η.naturality (P.map f)
  naturality_naturality θ := η.naturality_naturality (P.map₂ θ)
  -- The coherence conditions are stated for `F` and `G` at the images under `P`, where they follow
  -- from those of `η`; the goals agree with these statements up to unfolding `Pseudofunctor.comp`.
  naturality_id a := by
    have h : (η.naturality (P.map (𝟙 a))).hom ≫
        η.app (P.obj a) ◁ (G.map₂ (P.mapId a).hom ≫ (G.mapId (P.obj a)).hom) =
          (F.map₂ (P.mapId a).hom ≫ (F.mapId (P.obj a)).hom) ▷ η.app (P.obj a) ≫
            (λ_ (η.app (P.obj a))).hom ≫ (ρ_ (η.app (P.obj a))).inv := by
      rw [whiskerLeft_comp, comp_whiskerRight, ← η.naturality_naturality_assoc, η.naturality_id,
        Category.assoc]
    exact h
  naturality_comp f g := by
    have h : (η.naturality (P.map (f ≫ g))).hom ≫ η.app (P.obj _) ◁
        (G.map₂ (P.mapComp f g).hom ≫ (G.mapComp (P.map f) (P.map g)).hom) =
          (F.map₂ (P.mapComp f g).hom ≫ (F.mapComp (P.map f) (P.map g)).hom) ▷ η.app (P.obj _) ≫
            (α_ _ _ _).hom ≫ F.map (P.map f) ◁ (η.naturality (P.map g)).hom ≫
              (α_ _ _ _).inv ≫ (η.naturality (P.map f)).hom ▷ G.map (P.map g) ≫
                (α_ _ _ _).hom := by
      rw [whiskerLeft_comp, comp_whiskerRight, ← η.naturality_naturality_assoc, η.naturality_comp,
        Category.assoc]
    exact h

/-- The component `η.app a ≅ θ.app a` at `a` of an invertible modification `e : η ≅ θ`. -/
def StrongTrans.isoApp {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (e : η ≅ θ) (a : B) : η.app a ≅ θ.app a where
  hom := e.hom.as.app a
  inv := e.inv.as.app a
  hom_inv_id := congrArg (fun m => m.as.app a) e.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app a) e.inv_hom_id

@[simp]
lemma StrongTrans.isoApp_hom {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (e : η ≅ θ) (a : B) :
    (isoApp e a).hom = e.hom.as.app a :=
  (rfl)

@[simp]
lemma StrongTrans.isoApp_inv {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (e : η ≅ θ) (a : B) :
    (isoApp e a).inv = e.inv.as.app a :=
  (rfl)

/-- For pseudofunctors to `Cat`, the components of an invertible modification at an object `x` of
`F a` are isomorphisms, inverse to those of its inverse. -/
@[reassoc (attr := simp)]
lemma StrongTrans.hom_inv_id_as_app_toNatTrans_app {F G : B ⥤ᵖ Cat.{v₃, u₃}} {η θ : F ⟶ G}
    (e : η ≅ θ) (a : B) (x : F.obj a) :
    (e.hom.as.app a).toNatTrans.app x ≫ (e.inv.as.app a).toNatTrans.app x = 𝟙 _ :=
  -- By `isoApp_hom` and `isoApp_inv`, `isoApp e a` consists of these components.
  Cat.Hom.hom_inv_id_toNatTrans_app (isoApp e a) x

/-- For pseudofunctors to `Cat`, the components of the inverse of an invertible modification at an
object `x` of `F a` are inverse to those of the modification. -/
@[reassoc (attr := simp)]
lemma StrongTrans.inv_hom_id_as_app_toNatTrans_app {F G : B ⥤ᵖ Cat.{v₃, u₃}} {η θ : F ⟶ G}
    (e : η ≅ θ) (a : B) (x : F.obj a) :
    (e.inv.as.app a).toNatTrans.app x ≫ (e.hom.as.app a).toNatTrans.app x = 𝟙 _ :=
  -- As for `hom_inv_id_as_app_toNatTrans_app`.
  Cat.Hom.inv_hom_id_toNatTrans_app (isoApp e a) x

section pasteIso

variable {K M₀ M₁ M₀' M₁' R R' : B ⥤ᵖ Cat.{v₃, u₃}} {a₀ : K ⟶ M₀} {a₁ : K ⟶ M₁} {r₀ : M₀ ⟶ R}
  {r₁ : M₁ ⟶ R} {r₀' : M₀' ⟶ R'} {r₁' : M₁' ⟶ R'} (e : a₀ ≫ r₀ ≅ a₁ ≫ r₁) {a : M₀ ⟶ M₀'}
  {a' : M₁ ⟶ M₁'} {b : R ⟶ R'} (κ₀ : r₀ ≫ b ≅ a ≫ r₀') (κ₁ : r₁ ≫ b ≅ a' ≫ r₁')

/-- For pseudofunctors to `Cat`, the components of `pasteIso e κ₀ κ₁` are the images under `b` of
the components of `e`, conjugated by the components of `κ₀` and `κ₁`. -/
@[simp]
lemma StrongTrans.pasteIso_hom_as_app_toNatTrans_app (X : B) (x : K.obj X) :
    ((pasteIso e κ₀ κ₁).hom.as.app X).toNatTrans.app x =
      (κ₀.inv.as.app X).toNatTrans.app ((a₀.app X).toFunctor.obj x) ≫
        (b.app X).toFunctor.map ((e.hom.as.app X).toNatTrans.app x) ≫
          (κ₁.hom.as.app X).toNatTrans.app ((a₁.app X).toFunctor.obj x) := by
  rw [pasteIso_hom]
  -- `change` evaluates the associators and the whiskerings. Rewriting does not suffice:
  -- `Cat.whiskerLeft_app` and `Cat.whiskerRight_app` do not apply, because the functors between
  -- which `κ₀`, `κ₁` and `e` have their components, such as `(r₀ ≫ b).app X`, are composites of
  -- functors only by definition.
  change 𝟙 _ ≫ (κ₀.inv.as.app X).toNatTrans.app ((a₀.app X).toFunctor.obj x) ≫ 𝟙 _ ≫
    (b.app X).toFunctor.map ((e.hom.as.app X).toNatTrans.app x) ≫ 𝟙 _ ≫
      (κ₁.hom.as.app X).toNatTrans.app ((a₁.app X).toFunctor.obj x) ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  -- The last identity lives over an object that is only definitionally the target of `κ₁`.
  exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _)

/-- The components of the inverse of `pasteIso e κ₀ κ₁`, as in
`StrongTrans.pasteIso_hom_as_app_toNatTrans_app`. -/
@[simp]
lemma StrongTrans.pasteIso_inv_as_app_toNatTrans_app (X : B) (x : K.obj X) :
    ((pasteIso e κ₀ κ₁).inv.as.app X).toNatTrans.app x =
      (κ₁.inv.as.app X).toNatTrans.app ((a₁.app X).toFunctor.obj x) ≫
        (b.app X).toFunctor.map ((e.inv.as.app X).toNatTrans.app x) ≫
          (κ₀.hom.as.app X).toNatTrans.app ((a₀.app X).toFunctor.obj x) := by
  rw [← Iso.symm_hom, pasteIso_symm]
  exact StrongTrans.pasteIso_hom_as_app_toNatTrans_app e.symm κ₁ κ₀ X x

end pasteIso

/-- A modification of strong transformations is invertible if all its components are. -/
lemma StrongTrans.isIso_of_isIso_app {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (Θ : η ⟶ θ)
    [∀ a, IsIso (Θ.as.app a)] : IsIso Θ := by
  let e : η ≅ θ := isoMk (fun a => asIso (Θ.as.app a)) (fun f => Θ.as.naturality f)
  have he : e.hom = Θ := homCategory.ext (fun a => by simp [e])
  rw [← he]
  infer_instance

/-- Strong transformations into a `Cat`-valued pseudofunctor whose fibres are groupoids form a
groupoid, with modifications as morphisms: the components of a modification are natural
transformations between functors into groupoids, hence invertible. -/
instance isGroupoid_hom {F G : B ⥤ᵖ Cat.{v₃, w₃}} [∀ a, IsGroupoid (G.obj a)] :
    IsGroupoid (F ⟶ G) where
  all_isIso Θ := by
    have (a : B) : IsIso (Θ.as.app a) := Cat.Hom₂.isIso_of_isIso_app _
    exact StrongTrans.isIso_of_isIso_app Θ

/-- The components of the modification `eqToHom e` between equal strong transformations are the
`eqToHom` of the equality of their components. -/
@[simp]
lemma StrongTrans.eqToHom_as_app {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (e : η = θ) (a : B) :
    (eqToHom e).as.app a = eqToHom (congrArg (fun η ↦ η.app a) e) := by
  subst e
  rfl

variable (P : B ⥤ᵖ B')

/-- Whiskering the identity strong transformation gives the identity, up to the invertible
modification with identity components. -/
def whiskerLeftId (F : B' ⥤ᵖ C) : P.whiskerLeft (𝟙 F) ≅ 𝟙 (P.comp F) :=
  -- The naturality condition is stated for `F` at the images under `P`; the goal agrees with it
  -- up to unfolding `Pseudofunctor.comp` and `whiskerLeft`.
  isoMk (fun a => Iso.refl _) (fun {a b} f => by
    have h : F.map (P.map f) ◁ 𝟙 (𝟙 (F.obj (P.obj b))) ≫
        ((ρ_ (F.map (P.map f))).hom ≫ (λ_ (F.map (P.map f))).inv) =
          ((ρ_ (F.map (P.map f))).hom ≫ (λ_ (F.map (P.map f))).inv) ≫
            𝟙 (𝟙 (F.obj (P.obj a))) ▷ F.map (P.map f) := by
      simp
    exact h)

@[simp]
lemma whiskerLeftId_hom_as_app (F : B' ⥤ᵖ C) (a : B) :
    (P.whiskerLeftId F).hom.as.app a = 𝟙 _ :=
  (rfl)

@[simp]
lemma whiskerLeftId_inv_as_app (F : B' ⥤ᵖ C) (a : B) :
    (P.whiskerLeftId F).inv.as.app a = 𝟙 _ :=
  (rfl)

/-- Whiskering a composite of strong transformations gives the composite of the whiskerings, up to
the invertible modification with identity components. -/
def whiskerLeftComp {F G H : B' ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) :
    P.whiskerLeft (η ≫ θ) ≅ P.whiskerLeft η ≫ P.whiskerLeft θ :=
  -- The naturality condition is stated for `η ≫ θ` at the images under `P`; the goal agrees with
  -- it up to unfolding `Pseudofunctor.comp` and `whiskerLeft`.
  isoMk (fun a => Iso.refl _) (fun {a b} f => by
    have h : F.map (P.map f) ◁ 𝟙 (η.app (P.obj b) ≫ θ.app (P.obj b)) ≫
        ((η ≫ θ).naturality (P.map f)).hom =
          ((η ≫ θ).naturality (P.map f)).hom ≫
            𝟙 (η.app (P.obj a) ≫ θ.app (P.obj a)) ▷ H.map (P.map f) := by
      rw [Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    exact h)

@[simp]
lemma whiskerLeftComp_hom_as_app {F G H : B' ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) (a : B) :
    (P.whiskerLeftComp η θ).hom.as.app a = 𝟙 _ :=
  (rfl)

@[simp]
lemma whiskerLeftComp_inv_as_app {F G H : B' ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) (a : B) :
    (P.whiskerLeftComp η θ).inv.as.app a = 𝟙 _ :=
  (rfl)

/-! ### Naturality at identities and composites up to equality -/

namespace StrongTrans

variable {F G : B ⥤ᵖ C}

/-- Vertical composition of strong transformations is composition in the bicategory of
pseudofunctors. -/
lemma vcomp_eq_comp {H : B ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) : vcomp η θ = η ≫ θ :=
  rfl

/-- Two strong transformations between the same pseudofunctors are equal when their object
components agree and their naturality isomorphisms agree heterogeneously. -/
@[ext]
theorem ext {η θ : F ⟶ G} (happ : ∀ a : B, η.app a = θ.app a)
    (hnat : ∀ {a b : B} (f : a ⟶ b), HEq (η.naturality f) (θ.naturality f)) : η = θ := by
  cases η
  cases θ
  have h : _ := funext happ
  subst h
  congr
  funext a b f
  exact eq_of_heq (hnat f)

/-- Two strong transformations between equal pseudofunctors are heterogeneously equal when their
object components and naturality isomorphisms agree heterogeneously. -/
theorem hext {F₁ F₂ G₁ G₂ : B ⥤ᵖ C} (hF : F₁ = F₂) (hG : G₁ = G₂)
    {η : F₁ ⟶ G₁} {θ : F₂ ⟶ G₂} (happ : ∀ a : B, HEq (η.app a) (θ.app a))
    (hnat : ∀ {a b : B} (f : a ⟶ b), HEq (η.naturality f) (θ.naturality f)) : HEq η θ := by
  subst hF hG
  exact heq_of_eq (ext (fun a ↦ eq_of_heq (happ a)) hnat)

/-- Two strong transformations between equal pseudofunctors are heterogeneously equal when their
object components and the forward 2-cells of their naturality isomorphisms agree heterogeneously.
This weakens the naturality hypothesis of `StrongTrans.hext` from isomorphisms to their forward
2-cells. -/
theorem hext_of_naturality_hom {F₁ F₂ G₁ G₂ : B ⥤ᵖ C} (hF : F₁ = F₂) (hG : G₁ = G₂)
    {η : F₁ ⟶ G₁} {θ : F₂ ⟶ G₂} (happ : ∀ a : B, HEq (η.app a) (θ.app a))
    (hnat : ∀ {a b : B} (f : a ⟶ b), HEq (η.naturality f).hom (θ.naturality f).hom) :
    HEq η θ := by
  subst hF hG
  cases η with | mk ηapp ηnat =>
  cases θ with | mk θapp θnat =>
  have ha : ηapp = θapp := funext fun a ↦ eq_of_heq (happ a)
  subst ha
  have hn : @ηnat = @θnat := by
    funext a b f
    exact Iso.ext (eq_of_heq (hnat f))
  subst hn
  rfl

/-- Modifications between heterogeneously equal strong transformations are determined
by their components after identifying the source and target pseudofunctors. -/
theorem modification_hext {F₁ F₂ G₁ G₂ : B ⥤ᵖ C} (hF : F₁ = F₂) (hG : G₁ = G₂)
    {η₁ θ₁ : F₁ ⟶ G₁} {η₂ θ₂ : F₂ ⟶ G₂} (hη : HEq η₁ η₂) (hθ : HEq θ₁ θ₂)
    {m₁ : η₁ ⟶ θ₁} {m₂ : η₂ ⟶ θ₂}
    (happ : ∀ a : B, HEq (m₁.as.app a) (m₂.as.app a)) : HEq m₁ m₂ := by
  subst hF hG
  cases eq_of_heq hη
  cases eq_of_heq hθ
  exact heq_of_eq (homCategory.ext fun a ↦ eq_of_heq (happ a))

/-- Two invertible modifications between equal pseudofunctors and heterogeneously equal strong
transformations are heterogeneously equal when their component morphisms agree heterogeneously. -/
theorem iso_hext {F₁ F₂ G₁ G₂ : B ⥤ᵖ C} (hF : F₁ = F₂) (hG : G₁ = G₂)
    {η₁ θ₁ : F₁ ⟶ G₁} {η₂ θ₂ : F₂ ⟶ G₂} (hη : HEq η₁ η₂) (hθ : HEq θ₁ θ₂)
    {e₁ : η₁ ≅ θ₁} {e₂ : η₂ ≅ θ₂}
    (happ : ∀ a : B, HEq (e₁.hom.as.app a) (e₂.hom.as.app a)) : HEq e₁ e₂ := by
  subst hF hG
  cases eq_of_heq hη
  cases eq_of_heq hθ
  exact heq_of_eq (Iso.ext (homCategory.ext fun a ↦ eq_of_heq (happ a)))

/-- The unit condition of a strong transformation, for a `1`-morphism `f` equal to an identity:
the inverse naturality isomorphism at `f` is determined by the comparisons `F.mapId' f` and
`G.mapId' f`. This generalizes `StrongTrans.naturality_id_inv`. -/
@[to_app]
lemma naturality_id'_inv (η : F ⟶ G) {a : B} (f : a ⟶ a) (hf : f = 𝟙 a) :
    (η.naturality f).inv = η.app a ◁ (G.mapId' f hf).hom ≫ (ρ_ (η.app a)).hom ≫
      (λ_ (η.app a)).inv ≫ (F.mapId' f hf).inv ▷ η.app a := by
  subst hf
  simp [mapId'_eq_mapId, naturality_id_inv]

/-- The composition condition of a strong transformation, for a `1`-morphism `fg` equal to a
composite `f ≫ g`, stated with the comparisons `F.mapComp' f g fg` and `G.mapComp' f g fg`. This
generalizes `StrongTrans.naturality_comp_hom`. -/
@[to_app]
lemma naturality_comp'_hom (η : F ⟶ G) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c)
    (h : f ≫ g = fg) :
    (η.naturality fg).hom =
      (F.mapComp' f g fg h).hom ▷ η.app c ≫ (α_ _ _ _).hom ≫ F.map f ◁ (η.naturality g).hom ≫
        (α_ _ _ _).inv ≫ (η.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom ≫
          η.app a ◁ (G.mapComp' f g fg h).inv := by
  subst h
  simp [mapComp'_eq_mapComp, naturality_comp_hom]

/-- The inverse form of `StrongTrans.naturality_comp'_hom`, generalizing
`StrongTrans.naturality_comp_inv`. -/
@[to_app]
lemma naturality_comp'_inv (η : F ⟶ G) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c)
    (h : f ≫ g = fg) :
    (η.naturality fg).inv =
      η.app a ◁ (G.mapComp' f g fg h).hom ≫ (α_ _ _ _).inv ≫ (η.naturality f).inv ▷ G.map g ≫
        (α_ _ _ _).hom ≫ F.map f ◁ (η.naturality g).inv ≫ (α_ _ _ _).inv ≫
          (F.mapComp' f g fg h).inv ▷ η.app c := by
  subst h
  simp [mapComp'_eq_mapComp, naturality_comp_inv]

/-- A strong transformation `η` is compatible with the isomorphisms
`F t ≫ F r ≅ F l ≫ F b` of a commutative square `t ≫ r = l ≫ b` in a strict bicategory: the
naturality isomorphisms of `η` along the two sides of the square, composed with the square
isomorphisms of `F` and of `G`, agree. The two sides are arranged as the naturality isomorphisms
of the composites of `η` with strong transformations whose naturality isomorphisms are the square
isomorphisms, as in `CategoryTheory.Pseudofunctor.mapNatTrans`. -/
@[to_app]
lemma naturality_isoMapOfCommSq [Strict B] (η : F ⟶ G) {X₁ X₂ Y₁ Y₂ : B} {t : X₁ ⟶ Y₁}
    {l : X₁ ⟶ X₂} {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t l r b) :
    F.map t ◁ (η.naturality r).hom ≫ (α_ _ _ _).inv ≫ (η.naturality t).hom ▷ G.map r ≫
      (α_ _ _ _).hom ≫ η.app X₁ ◁ (G.isoMapOfCommSq sq).hom ≫ (α_ _ _ _).inv =
    ((α_ _ _ _).inv ≫ (F.isoMapOfCommSq sq).hom ▷ η.app Y₂ ≫ (α_ _ _ _).hom ≫
      F.map l ◁ (η.naturality b).hom ≫ (α_ _ _ _).inv) ≫ (η.naturality l).hom ▷ G.map b := by
  -- Both sides are the naturality isomorphism of `η` at `t ≫ r = l ≫ b`, factored in two ways.
  have key {Z : B} (f : X₁ ⟶ Z) (g : Z ⟶ Y₂) (h : f ≫ g = t ≫ r) :
      (α_ _ _ _).hom ≫ F.map f ◁ (η.naturality g).hom ≫ (α_ _ _ _).inv ≫
        (η.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom =
      (F.mapComp' f g (t ≫ r) h).inv ▷ η.app Y₂ ≫ (η.naturality (t ≫ r)).hom ≫
        η.app X₁ ◁ (G.mapComp' f g (t ≫ r) h).hom := by
    simp [η.naturality_comp'_hom f g (t ≫ r) h]
  have h₁ := key t r rfl
  rw [← Iso.eq_inv_comp] at h₁
  rw [← cancel_mono (α_ _ _ _).hom, isoMapOfCommSq_eq _ sq (t ≫ r) rfl,
    isoMapOfCommSq_eq _ sq (t ≫ r) rfl]
  simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [key l b sq.w.symm, reassoc_of% h₁]
  simp

/-- The inverse form of `StrongTrans.naturality_isoMapOfCommSq_app`, for pseudofunctors into `Cat`:
the inverse naturality isomorphisms of `η` along the two sides of a commutative square, composed
with the square isomorphisms of `F` and of `G`, agree on every object. -/
@[reassoc]
lemma naturality_inv_isoMapOfCommSq_app [Strict B] {F G : B ⥤ᵖ Cat.{v₃, u₃}} (η : F ⟶ G)
    {X₁ X₂ Y₁ Y₂ : B} {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂} {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂}
    (sq : CommSq t l r b) (X : F.obj X₁) :
    (G.map r).toFunctor.map ((η.naturality t).inv.toNatTrans.app X) ≫
      (η.naturality r).inv.toNatTrans.app ((F.map t).toFunctor.obj X) ≫
        (η.app Y₂).toFunctor.map ((F.isoMapOfCommSq sq).hom.toNatTrans.app X) =
      (G.isoMapOfCommSq sq).hom.toNatTrans.app ((η.app X₁).toFunctor.obj X) ≫
        (G.map b).toFunctor.map ((η.naturality l).inv.toNatTrans.app X) ≫
          (η.naturality b).inv.toNatTrans.app ((F.map l).toFunctor.obj X) := by
  -- Precompose with the forward naturality isomorphisms along `t` and `r` and use the
  -- forward form.
  rw [← cancel_epi ((G.map r).toFunctor.map ((η.naturality t).hom.toNatTrans.app X)),
    ← cancel_epi ((η.naturality r).hom.toNatTrans.app _)]
  simp only [← Functor.map_comp_assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Functor.map_id,
    Category.id_comp]
  rw [reassoc_of% (η.naturality_isoMapOfCommSq_app sq X)]
  simp [← Functor.map_comp_assoc]

end StrongTrans

/-- Naturality with respect to `2`-cells is automatic for a family of naturality
isomorphisms between pseudofunctors out of a locally discrete bicategory, such as
`LocallyDiscrete B₀` for a category `B₀`. -/
lemma naturality_naturality_of_locallyDiscrete
    [IsLocallyDiscrete B] (F G : B ⥤ᵖ C)
    (app : ∀ a, F.obj a ⟶ G.obj a)
    (naturality : ∀ {a b} (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f)
    {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ▷ app b ≫ (naturality g).hom =
      (naturality f).hom ≫ app a ◁ G.map₂ η := by
  obtain rfl := obj_ext_of_isDiscrete η
  rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
  simp

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory

/-- The naturality condition of a strong transformation at an identity `2`-cell. -/
lemma id_whiskerRight_comp_eq_comp_whiskerLeft_id {B : Type*} [Bicategory B] {a b b' c : B}
    (u : a ⟶ b) (v : b ⟶ c) (u' : a ⟶ b') (v' : b' ⟶ c) (θ : u ≫ v ⟶ u' ≫ v') :
    𝟙 u ▷ v ≫ θ = θ ≫ u' ◁ 𝟙 v' := by
  simp

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

universe w u

open Bicategory

variable {B : Type*} [Bicategory B] [IsLocallyDiscrete B] {F H : B ⥤ᵖ Cat.{w, u}}

/-- A strong transformation between pseudofunctors on a locally discrete bicategory with values in
`Cat`, from its functors `φ a` on the fibres, its naturality isomorphisms `e f` and their unit and
composition coherences, stated on objects. Local discreteness makes the coherence for
`2`-cells automatic. The generality in the source bicategory follows the GromovWitten
contributors' [StrongTransOfDiscrete.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Stacks/StrongTransOfDiscrete.lean#L56-L106)
(Apache 2.0). -/
-- The body is exposed so that the components and the naturality isomorphisms are `φ` and `e` by
-- definition.
@[expose] def ofComponents (φ : ∀ a, F.obj a ⥤ H.obj a)
    (e : ∀ {a b} (f : a ⟶ b), (F.map f).toFunctor ⋙ φ b ≅ φ a ⋙ (H.map f).toFunctor)
    (hid : ∀ a x, (e (𝟙 a)).hom.app x ≫ (H.mapId a).hom.toNatTrans.app ((φ a).obj x) =
      (φ a).map ((F.mapId a).hom.toNatTrans.app x))
    (hcomp : ∀ {a b c} (f : a ⟶ b) (g : b ⟶ c) x,
      (e (f ≫ g)).hom.app x ≫ (H.mapComp f g).hom.toNatTrans.app ((φ a).obj x) =
        (φ c).map ((F.mapComp f g).hom.toNatTrans.app x) ≫
          (e g).hom.app ((F.map f).toFunctor.obj x) ≫ (H.map g).toFunctor.map ((e f).hom.app x)) :
    F ⟶ H where
  app a := (φ a).toCatHom
  naturality f := Cat.Hom.isoMk (e f)
  naturality_naturality η := naturality_naturality_of_locallyDiscrete F H
    (fun a ↦ (φ a).toCatHom) (fun f ↦ Cat.Hom.isoMk (e f)) η
  naturality_id a :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ (hid a)
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ (hcomp f g)

section

variable (φ : ∀ a, F.obj a ⥤ H.obj a)
  (e : ∀ {a b} (f : a ⟶ b), (F.map f).toFunctor ⋙ φ b ≅ φ a ⋙ (H.map f).toFunctor)
  (hid : ∀ a x, (e (𝟙 a)).hom.app x ≫ (H.mapId a).hom.toNatTrans.app ((φ a).obj x) =
    (φ a).map ((F.mapId a).hom.toNatTrans.app x))
  (hcomp : ∀ {a b c} (f : a ⟶ b) (g : b ⟶ c) x,
    (e (f ≫ g)).hom.app x ≫ (H.mapComp f g).hom.toNatTrans.app ((φ a).obj x) =
      (φ c).map ((F.mapComp f g).hom.toNatTrans.app x) ≫
        (e g).hom.app ((F.map f).toFunctor.obj x) ≫ (H.map g).toFunctor.map ((e f).hom.app x))

/-- The components of `ofComponents` are the given functors. -/
@[simp]
lemma ofComponents_app_toFunctor (a : B) :
    ((ofComponents φ e hid hcomp).app a).toFunctor = φ a :=
  rfl

/-- The naturality isomorphisms of `ofComponents` are the given natural isomorphisms. -/
@[simp]
lemma ofComponents_naturality_hom_toNatTrans_app {a b : B} (f : a ⟶ b)
    (x : F.obj a) :
    ((ofComponents φ e hid hcomp).naturality f).hom.toNatTrans.app x = (e f).hom.app x :=
  rfl

/-- The inverses of the naturality isomorphisms of `ofComponents` are those of the given natural
isomorphisms. -/
@[simp]
lemma ofComponents_naturality_inv_toNatTrans_app {a b : B} (f : a ⟶ b)
    (x : F.obj a) :
    ((ofComponents φ e hid hcomp).naturality f).inv.toNatTrans.app x = (e f).inv.app x :=
  rfl

end

end CategoryTheory.Pseudofunctor.StrongTrans
