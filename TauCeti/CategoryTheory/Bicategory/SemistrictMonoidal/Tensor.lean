/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Functor.Currying
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Basic

/-!
# Tensoring two morphisms in a Gray monoid

The two-variable tensor sends a pair `f : a ⟶ b`, `g : c ⟶ d` to
`tensorLeftMap a g ≫ tensorRightMap f d`. Its action on parallel 2-morphisms is a functor:
it is built from the existing left/right tensoring hom-functors and Mathlib's uncurried
horizontal-composition functor.

The comparison for two successive pairs interchanges the first pair's first morphism with
the second pair's second morphism. Its tensorator has the forward direction prescribed by
the semistrict axioms. These data are the local functors and composition comparisons for the
cubical tensor presentation. This module proves joint tensorator naturality, both cubical
identity cases, both unitor equations, and the naturality and whiskering equations for the
binary comparison. The associator equation requires a separate proof.

## References

* M. M. Kapranov, V. A. Voevodsky, *2-Categories and Zamolodchikov Tetrahedra Equations*,
  Proc. Symp. Pure Math. 56 (1994), Part 2, Definition 4.1, pp. 213–214 and 221–222.

* C. Schommer-Pries, *The classification of two-dimensional extended topological field
  theories*, arXiv:1112.1000v2, Definitions 2.26–2.27.
* F. Goertz, L. Marino, P. Wedrich, *Monoidal 2-categories from foam evaluation*,
  arXiv:2602.11120v1, Construction 4.28.
-/

public section

universe w v u

namespace TauCeti.SemistrictMonoidal

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SemistrictMonoidal B]

/-- Tensoring a pair of 1-morphisms and their parallel 2-morphisms. -/
@[simps! obj map]
def tensorHomFunctor (a b c d : B) : (a ⟶ b) × (c ⟶ d) ⥤ (a ⊠ c ⟶ b ⊠ d) :=
  CategoryTheory.Prod.swap (a ⟶ b) (c ⟶ d) ⋙
    ((tensorLeft a).mapFunctor c d).prod ((tensorRight d).mapFunctor a b) ⋙
      Functor.uncurry.obj (precomposing (a ⊠ c) (a ⊠ d) (b ⊠ d))

/-- The other order of tensoring two morphisms, with right tensoring followed by left tensoring. -/
@[simps! obj map]
def tensorHomFunctorReverse (a b c d : B) : (a ⟶ b) × (c ⟶ d) ⥤ (a ⊠ c ⟶ b ⊠ d) :=
  ((tensorRight c).mapFunctor a b).prod ((tensorLeft b).mapFunctor c d) ⋙
    Functor.uncurry.obj (precomposing (a ⊠ c) (b ⊠ c) (b ⊠ d))

/-- The tensorator is natural in the pair of morphisms simultaneously. -/
def tensoratorNatIso (a b c d : B) :
    tensorHomFunctor a b c d ≅ tensorHomFunctorReverse a b c d :=
  NatIso.ofComponents (fun fg => tensorator fg.1 fg.2) (by
    intro X Y η
    simp only [tensorHomFunctor_map, tensorHomFunctorReverse_map]
    -- Uncurrying the horizontal-composition map gives the two whisker words below.
    change (tensorLeftMap₂ a η.2 ▷ tensorRightMap X.1 d ≫
      tensorLeftMap a Y.2 ◁ tensorRightMap₂ η.1 d) ≫ (tensorator Y.1 Y.2).hom =
        (tensorator X.1 X.2).hom ≫ (tensorRightMap₂ η.1 c ▷ tensorLeftMap b X.2 ≫
          tensorRightMap Y.1 c ◁ tensorLeftMap₂ b η.2)
    rw [Category.assoc, tensorator_hom_naturality_left, ← Category.assoc,
      tensorator_hom_naturality_right, Category.assoc, whisker_exchange])

/-- The joint natural isomorphism has the prescribed tensorator as each component. -/
@[simp]
theorem tensoratorNatIso_app (a b c d : B) (fg : (a ⟶ b) × (c ⟶ d)) :
    (tensoratorNatIso a b c d).app fg ≍ tensorator fg.1 fg.2 := by
  unfold tensoratorNatIso
  rfl

/-- The forward component of joint tensorator naturality. -/
@[simp]
theorem tensoratorNatIso_hom_app (a b c d : B) (fg : (a ⟶ b) × (c ⟶ d)) :
    (tensoratorNatIso a b c d).hom.app fg ≍ (tensorator fg.1 fg.2).hom := by
  unfold tensoratorNatIso
  rfl

/-- The inverse component of joint tensorator naturality. -/
@[simp]
theorem tensoratorNatIso_inv_app (a b c d : B) (fg : (a ⟶ b) × (c ⟶ d)) :
    (tensoratorNatIso a b c d).inv.app fg ≍ (tensorator fg.1 fg.2).inv := by
  unfold tensoratorNatIso
  rfl

/-- The object and local-functor data of the two-variable tensor. -/
def tensorPrelaxFunctor : PrelaxFunctor (B × B) B :=
  PrelaxFunctor.mkOfHomFunctors (fun a => a.1 ⊠ a.2)
    (fun a b => tensorHomFunctor a.1 b.1 a.2 b.2)

/-- The object map of the two-variable tensor. -/
@[simp]
theorem tensorPrelaxFunctor_obj (a : B × B) :
    (tensorPrelaxFunctor (B := B)).obj a = a.1 ⊠ a.2 := (rfl)

/-- The morphism map of the two-variable tensor is the prescribed tensoring word. -/
@[simp]
theorem tensorPrelaxFunctor_map {a b : B × B} (f : a ⟶ b) :
    (tensorPrelaxFunctor (B := B)).map f ≍
      tensorLeftMap a.1 f.2 ≫ tensorRightMap f.1 b.2 := by
  unfold tensorPrelaxFunctor tensorHomFunctor
  rfl

/-- Each local hom-functor is the prescribed two-variable tensor hom-functor. -/
@[simp]
theorem tensorPrelaxFunctor_mapFunctor (a b : B × B) :
    (tensorPrelaxFunctor (B := B)).mapFunctor a b ≍
      tensorHomFunctor a.1 b.1 a.2 b.2 := by
  unfold tensorPrelaxFunctor
  rfl

/-- The action on 2-morphisms agrees with the local tensor hom-functor. -/
theorem tensorPrelaxFunctor_map₂_eq_map {a b : B × B} {f g : a ⟶ b} (η : f ⟶ g) :
    (tensorPrelaxFunctor (B := B)).map₂ η ≍
      (tensorHomFunctor a.1 b.1 a.2 b.2).map η := by
  unfold tensorPrelaxFunctor
  rfl

/-- The two-variable tensor maps a pair of 2-morphisms to its whisker word. -/
@[simp]
theorem tensorPrelaxFunctor_map₂ {a b : B × B} {f g : a ⟶ b} (η : f ⟶ g) :
    (tensorPrelaxFunctor (B := B)).map₂ η ≍
      tensorLeftMap₂ a.1 η.2 ▷ tensorRightMap f.1 b.2 ≫
        tensorLeftMap a.1 g.2 ◁ tensorRightMap₂ η.1 b.2 := by
  unfold tensorPrelaxFunctor tensorHomFunctor
  rfl

/-- The identity comparison determined by the strict tensoring identity equations. -/
def tensorMapId (a b : B) :
    tensorLeftMap a (𝟙 b) ≫ tensorRightMap (𝟙 a) b ≅ 𝟙 (a ⊠ b) :=
  eqToIso (by rw [tensorLeftMap_id, tensorRightMap_id, Strict.id_comp])

/-- The binary identity comparison is the strict identity equality transport. -/
@[simp]
theorem tensorMapId_eq_eqToIso (a b : B) :
    tensorMapId a b =
      eqToIso (by rw [tensorLeftMap_id, tensorRightMap_id, Strict.id_comp]) := (rfl)

/-- The forward binary identity comparison. -/
theorem tensorMapId_hom (a b : B) :
    (tensorMapId a b).hom =
      eqToHom (by rw [tensorLeftMap_id, tensorRightMap_id, Strict.id_comp]) := (rfl)

/-- The inverse binary identity comparison. -/
theorem tensorMapId_inv (a b : B) :
    (tensorMapId a b).inv =
      eqToHom (by rw [tensorLeftMap_id, tensorRightMap_id, Strict.id_comp]) := (rfl)

/-- The composition comparison for two successive pairs, using the forward tensorator. -/
def tensorMapComp {a b c d e h : B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    tensorLeftMap a (g₁ ≫ g₂) ≫ tensorRightMap (f₁ ≫ f₂) h ≅
      (tensorLeftMap a g₁ ≫ tensorRightMap f₁ e) ≫
        (tensorLeftMap b g₂ ≫ tensorRightMap f₂ h) :=
  whiskerRightIso (B := B) ((tensorLeft a).mapComp g₁ g₂)
    (tensorRightMap (f₁ ≫ f₂) h) ≪≫
    whiskerLeftIso (B := B) (tensorLeftMap a g₁ ≫ tensorLeftMap a g₂)
      ((tensorRight h).mapComp f₁ f₂) ≪≫
    (associator (B := B) (tensorLeftMap a g₁) (tensorLeftMap a g₂)
      (tensorRightMap f₁ h ≫ tensorRightMap f₂ h)) ≪≫
    whiskerLeftIso (B := B) (tensorLeftMap a g₁)
      (associator (B := B) (tensorLeftMap a g₂) (tensorRightMap f₁ h)
        (tensorRightMap f₂ h)).symm ≪≫
    whiskerLeftIso (B := B) (tensorLeftMap a g₁)
      (whiskerRightIso (B := B) (tensorator f₁ g₂) (tensorRightMap f₂ h)) ≪≫
    whiskerLeftIso (B := B) (tensorLeftMap a g₁)
      (associator (B := B) (tensorRightMap f₁ e) (tensorLeftMap b g₂)
        (tensorRightMap f₂ h)) ≪≫
    (associator (B := B) (tensorLeftMap a g₁) (tensorRightMap f₁ e)
      (tensorLeftMap b g₂ ≫ tensorRightMap f₂ h)).symm

/-- The seven component 2-morphisms of the binary tensor's composition comparison. -/
theorem tensorMapComp_hom {a b c d e h : B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    (tensorMapComp f₁ f₂ g₁ g₂).hom =
      eqToHom (tensorLeftMap_comp a g₁ g₂) ▷ tensorRightMap (f₁ ≫ f₂) h ≫
        (tensorLeftMap a g₁ ≫ tensorLeftMap a g₂) ◁
          eqToHom (tensorRightMap_comp f₁ f₂ h) ≫
        (α_ (tensorLeftMap a g₁) (tensorLeftMap a g₂)
          (tensorRightMap f₁ h ≫ tensorRightMap f₂ h)).hom ≫
        tensorLeftMap a g₁ ◁ (α_ (tensorLeftMap a g₂) (tensorRightMap f₁ h)
          (tensorRightMap f₂ h)).inv ≫
        tensorLeftMap a g₁ ◁ ((tensorator f₁ g₂).hom ▷ tensorRightMap f₂ h) ≫
        tensorLeftMap a g₁ ◁ (α_ (tensorRightMap f₁ e) (tensorLeftMap b g₂)
          (tensorRightMap f₂ h)).hom ≫
        (α_ (tensorLeftMap a g₁) (tensorRightMap f₁ e)
          (tensorLeftMap b g₂ ≫ tensorRightMap f₂ h)).inv := (rfl)

/-- The inverse composition comparison reverses the seven comparison cells. -/
theorem tensorMapComp_inv {a b c d e h : B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    (tensorMapComp f₁ f₂ g₁ g₂).inv =
      (α_ (tensorLeftMap a g₁) (tensorRightMap f₁ e)
        (tensorLeftMap b g₂ ≫ tensorRightMap f₂ h)).hom ≫
        tensorLeftMap a g₁ ◁ (α_ (tensorRightMap f₁ e) (tensorLeftMap b g₂)
          (tensorRightMap f₂ h)).inv ≫
        tensorLeftMap a g₁ ◁ ((tensorator f₁ g₂).inv ▷ tensorRightMap f₂ h) ≫
        tensorLeftMap a g₁ ◁ (α_ (tensorLeftMap a g₂) (tensorRightMap f₁ h)
          (tensorRightMap f₂ h)).hom ≫
        (α_ (tensorLeftMap a g₁) (tensorLeftMap a g₂)
          (tensorRightMap f₁ h ≫ tensorRightMap f₂ h)).inv ≫
        (tensorLeftMap a g₁ ≫ tensorLeftMap a g₂) ◁
          eqToHom (tensorRightMap_comp f₁ f₂ h).symm ≫
        eqToHom (tensorLeftMap_comp a g₁ g₂).symm ▷ tensorRightMap (f₁ ≫ f₂) h := by
  -- Express both strict factor comparisons in the canonical hom-categories first.
  change (eqToIso (tensorLeftMap_comp a g₁ g₂) ▷ᵢ tensorRightMap (f₁ ≫ f₂) h ≪≫
    (tensorLeftMap a g₁ ≫ tensorLeftMap a g₂) ◁ᵢ
      eqToIso (tensorRightMap_comp f₁ f₂ h) ≪≫
    α_ (tensorLeftMap a g₁) (tensorLeftMap a g₂)
      (tensorRightMap f₁ h ≫ tensorRightMap f₂ h) ≪≫
    tensorLeftMap a g₁ ◁ᵢ (α_ (tensorLeftMap a g₂) (tensorRightMap f₁ h)
      (tensorRightMap f₂ h)).symm ≪≫
    tensorLeftMap a g₁ ◁ᵢ ((tensorator f₁ g₂) ▷ᵢ tensorRightMap f₂ h) ≪≫
    tensorLeftMap a g₁ ◁ᵢ α_ (tensorRightMap f₁ e) (tensorLeftMap b g₂)
      (tensorRightMap f₂ h) ≪≫
    (α_ (tensorLeftMap a g₁) (tensorRightMap f₁ e)
      (tensorLeftMap b g₂ ≫ tensorRightMap f₂ h)).symm).inv = _
  dsimp only [Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso, eqToIso]
  simp only [Category.assoc]

/-- Up to its boundary transports, the comparison is the whiskered middle tensorator. -/
theorem tensorMapComp_hom_heq {a b c d e h : B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    (tensorMapComp f₁ f₂ g₁ g₂).hom ≍
      tensorLeftMap a g₁ ◁ ((tensorator f₁ g₂).hom ▷ tensorRightMap f₂ h) := by
  rw [tensorMapComp_hom]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  -- Only the whiskered middle tensorator remains; the outside equality transports are gone.
  rfl

/-- A transport-valued middle tensorator makes the entire comparison an equality transport. -/
theorem tensorMapComp_eqToIso_of_tensorator_hom {a b c d e h : B}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g₁ : d ⟶ e) (g₂ : e ⟶ h)
    (p : tensorLeftMap a g₂ ≫ tensorRightMap f₁ h =
      tensorRightMap f₁ e ≫ tensorLeftMap b g₂)
    (q : tensorLeftMap a (g₁ ≫ g₂) ≫ tensorRightMap (f₁ ≫ f₂) h =
      (tensorLeftMap a g₁ ≫ tensorRightMap f₁ e) ≫
        (tensorLeftMap b g₂ ≫ tensorRightMap f₂ h))
    (hp : (tensorator f₁ g₂).hom = eqToHom p) :
    tensorMapComp f₁ f₂ g₁ g₂ = eqToIso q := by
  apply Iso.ext
  have comparison := tensorMapComp_hom_heq f₁ f₂ g₁ g₂
  rw [hp, eqToHom_whiskerRight, whiskerLeft_eqToHom] at comparison
  have boundary :
      tensorLeftMap a (g₁ ≫ g₂) ≫ tensorRightMap (f₁ ≫ f₂) h =
        tensorLeftMap a g₁ ≫
          ((tensorLeftMap a g₂ ≫ tensorRightMap f₁ h) ≫ tensorRightMap f₂ h) := by
    simp only [tensorLeftMap_comp, tensorRightMap_comp, Strict.assoc]
  have transport := eqToHom_heq_id_dom _ _
    (congrArg (fun k => tensorLeftMap a g₁ ≫ (k ≫ tensorRightMap f₂ h)) p)
  exact eq_of_heq (((comparison.trans transport).trans
    (congr_arg_heq (fun k : a ⊠ d ⟶ c ⊠ h => 𝟙 k) boundary.symm)).trans
      (eqToHom_heq_id_dom _ _ q).symm)

/-- The cubical comparison is equality transport when the first left morphism is an identity. -/
@[simp]
theorem tensorMapComp_id_fst_left {a b d e h : B} (f : a ⟶ b)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    tensorMapComp (𝟙 a) f g₁ g₂ = eqToIso (by
      simp only [tensorLeftMap_comp, tensorRightMap_id,
        Strict.id_comp, Strict.comp_id, Strict.assoc]) := by
  exact tensorMapComp_eqToIso_of_tensorator_hom (𝟙 a) f g₁ g₂
    (by simp only [tensorRightMap_id, Strict.id_comp, Strict.comp_id])
    (by simp only [tensorLeftMap_comp, tensorRightMap_id,
      Strict.id_comp, Strict.comp_id, Strict.assoc])
    (tensorator_hom_id_left a g₂)

/-- The cubical comparison is equality transport when the second right morphism is an identity. -/
@[simp]
theorem tensorMapComp_id_snd_right {a b c d e : B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g : d ⟶ e) :
    tensorMapComp f₁ f₂ g (𝟙 e) = eqToIso (by
      simp only [tensorRightMap_comp, tensorLeftMap_id,
        Strict.id_comp, Strict.comp_id, Strict.assoc]) := by
  exact tensorMapComp_eqToIso_of_tensorator_hom f₁ f₂ g (𝟙 e)
    (by simp only [tensorLeftMap_id, Strict.id_comp, Strict.comp_id])
    (by simp only [tensorRightMap_comp, tensorLeftMap_id,
      Strict.id_comp, Strict.comp_id, Strict.assoc])
    (tensorator_hom_id_right f₁ e)

/-- The identity comparison with endpoints expressed using the bundled tensor's own maps.
This lets coherence statements use the opaque prelax functor without implicit boundary casts. -/
def tensorPrelaxFunctorMapId (a : B × B) :
    (tensorPrelaxFunctor (B := B)).map (𝟙 a) ≅
      𝟙 ((tensorPrelaxFunctor (B := B)).obj a) :=
  tensorMapId a.1 a.2

/-- The bundled identity comparison is the prescribed comparison, with its boundaries retained. -/
theorem tensorPrelaxFunctorMapId_heq (a : B × B) :
    tensorPrelaxFunctorMapId a ≍ tensorMapId a.1 a.2 := by
  unfold tensorPrelaxFunctorMapId
  rfl

/-- The composition comparison with endpoints expressed using the bundled tensor's own maps. -/
def tensorPrelaxFunctorMapComp {a b c : B × B} (f : a ⟶ b) (g : b ⟶ c) :
    (tensorPrelaxFunctor (B := B)).map (f ≫ g) ≅
      (tensorPrelaxFunctor (B := B)).map f ≫ (tensorPrelaxFunctor (B := B)).map g :=
  tensorMapComp f.1 g.1 f.2 g.2

/-- The bundled composition comparison is the prescribed seven-cell comparison. -/
theorem tensorPrelaxFunctorMapComp_heq {a b c : B × B} (f : a ⟶ b) (g : b ⟶ c) :
    tensorPrelaxFunctorMapComp f g ≍ tensorMapComp f.1 g.1 f.2 g.2 := by
  unfold tensorPrelaxFunctorMapComp
  rfl

private def horizontalCompose {D : Type*} [Category D] {a b c : B}
    (F : D ⥤ (a ⟶ b)) (G : D ⥤ (b ⟶ c)) : D ⥤ (a ⟶ c) :=
  F.prod' G ⋙ Functor.uncurry.obj (precomposing a b c)

private def horizontalComposeIso {D : Type*} [Category D] {a b c : B}
    {F F' : D ⥤ (a ⟶ b)} {G G' : D ⥤ (b ⟶ c)}
    (η : F ≅ F') (θ : G ≅ G') : horizontalCompose F G ≅ horizontalCompose F' G' :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (Functor.diag D) (NatIso.prod η θ))
    (Functor.uncurry.obj (precomposing a b c))

private def horizontalAssociatorIso {D : Type*} [Category D] {a b c d : B}
    (F : D ⥤ (a ⟶ b)) (G : D ⥤ (b ⟶ c)) (H : D ⥤ (c ⟶ d)) :
    horizontalCompose (horizontalCompose F G) H ≅ horizontalCompose F (horizontalCompose G H) :=
  Functor.isoWhiskerLeft ((F.prod' G).prod' H) (associatorNatIso a b c d)

private def pseudofunctorMapCompIso (F : Pseudofunctor B B) (a b c : B) :
    Functor.uncurry.obj (precomposing a b c) ⋙ F.mapFunctor a c ≅
      (F.mapFunctor a b).prod (F.mapFunctor b c) ⋙
        Functor.uncurry.obj (precomposing (F.obj a) (F.obj b) (F.obj c)) :=
  NatIso.ofComponents (fun fg => F.mapComp fg.1 fg.2) (by
    intro X Y η
    change F.map₂ (η.1 ▷ X.2 ≫ Y.1 ◁ η.2) ≫ (F.mapComp Y.1 Y.2).hom =
      (F.mapComp X.1 X.2).hom ≫ (F.map₂ η.1 ▷ F.map X.2 ≫ F.map Y.1 ◁ F.map₂ η.2)
    rw [F.map₂_comp, F.map₂_whisker_right, F.map₂_whisker_left]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id])

omit [SemistrictMonoidal B] in
private theorem horizontalComposeIso_hom_app {D : Type*} [Category D] {a b c : B}
    {F F' : D ⥤ (a ⟶ b)} {G G' : D ⥤ (b ⟶ c)}
    (η : F ≅ F') (θ : G ≅ G') (X : D) :
    (horizontalComposeIso η θ).hom.app X =
      η.hom.app X ▷ G.obj X ≫ F'.obj X ◁ θ.hom.app X := rfl

omit [SemistrictMonoidal B] in
private theorem horizontalAssociatorIso_hom_app {D : Type*} [Category D] {a b c d : B}
    (F : D ⥤ (a ⟶ b)) (G : D ⥤ (b ⟶ c)) (H : D ⥤ (c ⟶ d)) (X : D) :
    (horizontalAssociatorIso F G H).hom.app X = (α_ (F.obj X) (G.obj X) (H.obj X)).hom := by
  exact associatorNatIso_hom_app a b c d ((F.obj X, G.obj X), H.obj X)

omit [SemistrictMonoidal B] in
private theorem horizontalAssociatorIso_inv_app {D : Type*} [Category D] {a b c d : B}
    (F : D ⥤ (a ⟶ b)) (G : D ⥤ (b ⟶ c)) (H : D ⥤ (c ⟶ d)) (X : D) :
    (horizontalAssociatorIso F G H).inv.app X = (α_ (F.obj X) (G.obj X) (H.obj X)).inv := by
  exact associatorNatIso_inv_app a b c d ((F.obj X, G.obj X), H.obj X)

omit [SemistrictMonoidal B] in
private def compositorIso {D : Type*} [Category D] {a b c d e k : B}
    (L₁ : D ⥤ (a ⟶ b)) (L₂ : D ⥤ (b ⟶ c)) (R₁ : D ⥤ (c ⟶ d))
    (R₂ : D ⥤ (d ⟶ e)) (R₁e : D ⥤ (b ⟶ k)) (L₂b : D ⥤ (k ⟶ d))
    (L₁₂ : D ⥤ (a ⟶ c)) (R₁₂ : D ⥤ (c ⟶ e))
    (NL : L₁₂ ≅ horizontalCompose L₁ L₂) (NR : R₁₂ ≅ horizontalCompose R₁ R₂)
    (T : horizontalCompose L₂ R₁ ≅ horizontalCompose R₁e L₂b) :
    horizontalCompose L₁₂ R₁₂ ≅
      horizontalCompose (horizontalCompose L₁ R₁e) (horizontalCompose L₂b R₂) :=
  horizontalComposeIso NL (Iso.refl _) ≪≫ horizontalComposeIso (Iso.refl _) NR ≪≫
    horizontalAssociatorIso L₁ L₂ (horizontalCompose R₁ R₂) ≪≫
    horizontalComposeIso (Iso.refl _) (horizontalAssociatorIso L₂ R₁ R₂).symm ≪≫
    horizontalComposeIso (Iso.refl _) (horizontalComposeIso T (Iso.refl _)) ≪≫
    horizontalComposeIso (Iso.refl _) (horizontalAssociatorIso R₁e L₂b R₂) ≪≫
    (horizontalAssociatorIso L₁ R₁e (horizontalCompose L₂b R₂)).symm

omit [SemistrictMonoidal B] in
private theorem compositorIso_hom_app {D : Type*} [Category D] {a b c d e k : B}
    (L₁ : D ⥤ (a ⟶ b)) (L₂ : D ⥤ (b ⟶ c)) (R₁ : D ⥤ (c ⟶ d))
    (R₂ : D ⥤ (d ⟶ e)) (R₁e : D ⥤ (b ⟶ k)) (L₂b : D ⥤ (k ⟶ d))
    (L₁₂ : D ⥤ (a ⟶ c)) (R₁₂ : D ⥤ (c ⟶ e))
    (NL : L₁₂ ≅ horizontalCompose L₁ L₂) (NR : R₁₂ ≅ horizontalCompose R₁ R₂)
    (T : horizontalCompose L₂ R₁ ≅ horizontalCompose R₁e L₂b) (X : D) :
    (compositorIso L₁ L₂ R₁ R₂ R₁e L₂b L₁₂ R₁₂ NL NR T).hom.app X =
      NL.hom.app X ▷ R₁₂.obj X ≫ (L₁.obj X ≫ L₂.obj X) ◁ NR.hom.app X ≫
      (α_ (L₁.obj X) (L₂.obj X) (R₁.obj X ≫ R₂.obj X)).hom ≫
      L₁.obj X ◁ (α_ (L₂.obj X) (R₁.obj X) (R₂.obj X)).inv ≫
      L₁.obj X ◁ (T.hom.app X ▷ R₂.obj X) ≫
      L₁.obj X ◁ (α_ (R₁e.obj X) (L₂b.obj X) (R₂.obj X)).hom ≫
      (α_ (L₁.obj X) (R₁e.obj X) (L₂b.obj X ≫ R₂.obj X)).inv := by
  simp only [compositorIso, Iso.trans_hom, NatTrans.comp_app,
    horizontalComposeIso_hom_app, horizontalAssociatorIso_hom_app,
    horizontalAssociatorIso_inv_app, Iso.symm_hom, Iso.refl_hom, NatTrans.id_app]
  dsimp only [horizontalCompose, Functor.comp_obj, Functor.prod', Functor.uncurry,
    precomposing, precomp]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

private abbrev tensorCompositorDomain (a b c : B × B) :=
  ((a.1 ⟶ b.1) × (b.1 ⟶ c.1)) × ((a.2 ⟶ b.2) × (b.2 ⟶ c.2))

private def tensorCompositorSource (a b c : B × B) :
    tensorCompositorDomain a b c ⥤ (a.1 ⊠ a.2 ⟶ c.1 ⊠ c.2) :=
  horizontalCompose (CategoryTheory.Prod.snd _ _ ⋙ Functor.uncurry.obj (precomposing a.2 b.2 c.2) ⋙
    (tensorLeft a.1).mapFunctor a.2 c.2)
    (CategoryTheory.Prod.fst _ _ ⋙ Functor.uncurry.obj (precomposing a.1 b.1 c.1) ⋙
    (tensorRight c.2).mapFunctor a.1 c.1)

private def tensorCompositorTarget (a b c : B × B) :
    tensorCompositorDomain a b c ⥤ (a.1 ⊠ a.2 ⟶ c.1 ⊠ c.2) :=
  horizontalCompose (horizontalCompose (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙
    (tensorLeft a.1).mapFunctor a.2 b.2)
    (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙
    (tensorRight b.2).mapFunctor a.1 b.1))
    (horizontalCompose (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _ ⋙
    (tensorLeft b.1).mapFunctor b.2 c.2)
    (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _ ⋙
    (tensorRight c.2).mapFunctor b.1 c.1))

private def tensorCompositorNatIso (a b c : B × B) :
    tensorCompositorSource a b c ≅ tensorCompositorTarget a b c := by
  let D := tensorCompositorDomain a b c
  let pf : D ⥤ (a.1 ⟶ b.1) × (b.1 ⟶ c.1) := CategoryTheory.Prod.fst _ _
  let pg : D ⥤ (a.2 ⟶ b.2) × (b.2 ⟶ c.2) := CategoryTheory.Prod.snd _ _
  let f₁ := pf ⋙ CategoryTheory.Prod.fst _ _
  let f₂ := pf ⋙ CategoryTheory.Prod.snd _ _
  let g₁ := pg ⋙ CategoryTheory.Prod.fst _ _
  let g₂ := pg ⋙ CategoryTheory.Prod.snd _ _
  let L₁ := g₁ ⋙ (tensorLeft a.1).mapFunctor a.2 b.2
  let L₂ := g₂ ⋙ (tensorLeft a.1).mapFunctor b.2 c.2
  let R₁ := f₁ ⋙ (tensorRight c.2).mapFunctor a.1 b.1
  let R₂ := f₂ ⋙ (tensorRight c.2).mapFunctor b.1 c.1
  let R₁e := f₁ ⋙ (tensorRight b.2).mapFunctor a.1 b.1
  let L₂b := g₂ ⋙ (tensorLeft b.1).mapFunctor b.2 c.2
  let L₁₂ := pg ⋙ Functor.uncurry.obj (precomposing a.2 b.2 c.2) ⋙
    (tensorLeft a.1).mapFunctor a.2 c.2
  let R₁₂ := pf ⋙ Functor.uncurry.obj (precomposing a.1 b.1 c.1) ⋙
    (tensorRight c.2).mapFunctor a.1 c.1
  let NL : L₁₂ ≅ horizontalCompose L₁ L₂ := Functor.isoWhiskerLeft pg
    (pseudofunctorMapCompIso (tensorLeft a.1).toPseudofunctor a.2 b.2 c.2)
  let NR : R₁₂ ≅ horizontalCompose R₁ R₂ := Functor.isoWhiskerLeft pf
    (pseudofunctorMapCompIso (tensorRight c.2).toPseudofunctor a.1 b.1 c.1)
  let T : horizontalCompose L₂ R₁ ≅ horizontalCompose R₁e L₂b :=
    Functor.isoWhiskerLeft (f₁.prod' g₂) (tensoratorNatIso a.1 b.1 b.2 c.2)
  exact compositorIso L₁ L₂ R₁ R₂ R₁e L₂b L₁₂ R₁₂ NL NR T

private theorem tensorCompositorNatIso_hom_app {a b c : B × B}
    (f : a ⟶ b) (g : b ⟶ c) :
    (tensorCompositorNatIso a b c).hom.app ((f.1, g.1), (f.2, g.2)) =
      (tensorMapComp f.1 g.1 f.2 g.2).hom := by
  dsimp only [tensorCompositorNatIso]
  exact compositorIso_hom_app _ _ _ _ _ _ _ _ _ _ _ _

/-- The seven-cell tensor comparison is natural in both composable 2-cells. -/
theorem tensorPrelaxFunctorMapComp_naturality {a b c : B × B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (α : f ⟶ f') (β : g ⟶ g') :
    (tensorPrelaxFunctor (B := B)).map₂ (α ▷ g ≫ f' ◁ β) ≫
      (tensorPrelaxFunctorMapComp f' g').hom =
    (tensorPrelaxFunctorMapComp f g).hom ≫
      ((tensorPrelaxFunctor (B := B)).map₂ α ▷ (tensorPrelaxFunctor (B := B)).map g ≫
        (tensorPrelaxFunctor (B := B)).map f' ◁ (tensorPrelaxFunctor (B := B)).map₂ β) := by
  have h := (tensorCompositorNatIso a b c).hom.naturality
    (X := ((f.1, g.1), (f.2, g.2))) (Y := ((f'.1, g'.1), (f'.2, g'.2)))
    ((α.1, β.1), (α.2, β.2))
  change (tensorLeftMap₂ a.1 (α.2 ▷ g.2 ≫ f'.2 ◁ β.2) ▷
      tensorRightMap (f.1 ≫ g.1) c.2 ≫ tensorLeftMap a.1 (f'.2 ≫ g'.2) ◁
      tensorRightMap₂ (α.1 ▷ g.1 ≫ f'.1 ◁ β.1) c.2) ≫ (tensorCompositorNatIso a b c).hom.app
        ((f'.1, g'.1), (f'.2, g'.2)) =
    (tensorCompositorNatIso a b c).hom.app ((f.1, g.1), (f.2, g.2)) ≫ ((tensorLeftMap₂ a.1 α.2 ▷
      tensorRightMap f.1 b.2 ≫
      tensorLeftMap a.1 f'.2 ◁ tensorRightMap₂ α.1 b.2) ▷
      (tensorLeftMap b.1 g.2 ≫ tensorRightMap g.1 c.2) ≫
      (tensorLeftMap a.1 f'.2 ≫ tensorRightMap f'.1 b.2) ◁
      (tensorLeftMap₂ b.1 β.2 ▷ tensorRightMap g.1 c.2 ≫
      tensorLeftMap b.1 g'.2 ◁ tensorRightMap₂ β.1 c.2)) at h
  rw [tensorCompositorNatIso_hom_app f' g', tensorCompositorNatIso_hom_app f g] at h
  exact h

/-- The binary tensor's left whiskering equation, with the inverse comparison on the right. -/
theorem tensorPrelaxFunctor_map₂_whisker_left {a b c : B × B} (f : a ⟶ b)
    {g g' : b ⟶ c} (β : g ⟶ g') :
    (tensorPrelaxFunctor (B := B)).map₂ (f ◁ β) =
      (tensorPrelaxFunctorMapComp f g).hom ≫
        (tensorPrelaxFunctor (B := B)).map f ◁ (tensorPrelaxFunctor (B := B)).map₂ β ≫
        (tensorPrelaxFunctorMapComp f g').inv := by
  have h := tensorPrelaxFunctorMapComp_naturality (𝟙 f) β
  simp only [id_whiskerRight, Category.id_comp, PrelaxFunctor.map₂_id] at h
  apply (cancel_mono (tensorPrelaxFunctorMapComp f g').hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- The binary tensor's right whiskering equation, with the inverse comparison on the right. -/
theorem tensorPrelaxFunctor_map₂_whisker_right {a b c : B × B} {f f' : a ⟶ b}
    (α : f ⟶ f') (g : b ⟶ c) :
    (tensorPrelaxFunctor (B := B)).map₂ (α ▷ g) =
      (tensorPrelaxFunctorMapComp f g).hom ≫
        (tensorPrelaxFunctor (B := B)).map₂ α ▷ (tensorPrelaxFunctor (B := B)).map g ≫
        (tensorPrelaxFunctorMapComp f' g).inv := by
  have h := tensorPrelaxFunctorMapComp_naturality α (𝟙 g)
  simp only [whiskerLeft_id, Category.comp_id, PrelaxFunctor.map₂_id] at h
  apply (cancel_mono (tensorPrelaxFunctorMapComp f' g).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h


/-- The binary tensor preserves the left unitor through its specified comparisons. -/
theorem tensorPrelaxFunctor_map₂_left_unitor {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorPrelaxFunctor (B := B)).map₂ (λ_ ((f, g) : (a, c) ⟶ (b, d))).hom =
      (tensorPrelaxFunctorMapComp (𝟙 (a, c)) ((f, g) : (a, c) ⟶ (b, d))).hom ≫
        (tensorPrelaxFunctorMapId (a, c)).hom ▷
          (tensorPrelaxFunctor (B := B)).map ((f, g) : (a, c) ⟶ (b, d)) ≫
        (λ_ ((tensorPrelaxFunctor (B := B)).map ((f, g) : (a, c) ⟶ (b, d)))).hom := by
  -- Normalize all boundaries together before applying the local functors' transport laws.
  change ((tensorLeft a).map₂ (λ_ g).hom ▷ tensorRightMap (𝟙 a ≫ f) d ≫
    tensorLeftMap a g ◁ (tensorRight d).map₂ (λ_ f).hom) =
      (tensorMapComp (𝟙 a) f (𝟙 c) g).hom ≫
        (tensorMapId a c).hom ▷ (tensorLeftMap a g ≫ tensorRightMap f d) ≫
        (λ_ (tensorLeftMap a g ≫ tensorRightMap f d)).hom
  simp only [tensorMapComp_id_fst_left, tensorMapId_hom, Strict.leftUnitor_eqToIso,
    eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
  let p := congrArg (fun k : c ⟶ d => tensorLeftMap a k) (Strict.id_comp g)
  let q := congrArg (fun k : a ⟶ b => tensorRightMap k d) (Strict.id_comp f)
  let comparison : tensorLeftMap a (𝟙 c ≫ g) ≫ tensorRightMap (𝟙 a ≫ f) d =
      (tensorLeftMap a (𝟙 c) ≫ tensorRightMap (𝟙 a) c) ≫
        (tensorLeftMap a g ≫ tensorRightMap f d) := by
    simp only [tensorLeftMap_id, tensorRightMap_id, Strict.id_comp]
  let unit : tensorLeftMap a (𝟙 c) ≫ tensorRightMap (𝟙 a) c = 𝟙 (a ⊠ c) := by
    rw [tensorLeftMap_id, tensorRightMap_id, Strict.id_comp]
  -- Retype the complete equation using only canonical tensor maps, including the RHS.
  change (eqToHom p ▷ tensorRightMap (𝟙 a ≫ f) d ≫
    tensorLeftMap a g ◁ eqToHom q) = eqToHom comparison ≫
      eqToHom unit ▷ (tensorLeftMap a g ≫ tensorRightMap f d) ≫
      eqToHom (Strict.id_comp (tensorLeftMap a g ≫ tensorRightMap f d))
  simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]

/-- The binary tensor preserves the right unitor through its specified comparisons. -/
theorem tensorPrelaxFunctor_map₂_right_unitor {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorPrelaxFunctor (B := B)).map₂ (ρ_ ((f, g) : (a, c) ⟶ (b, d))).hom =
      (tensorPrelaxFunctorMapComp ((f, g) : (a, c) ⟶ (b, d)) (𝟙 (b, d))).hom ≫
        (tensorPrelaxFunctor (B := B)).map ((f, g) : (a, c) ⟶ (b, d)) ◁
          (tensorPrelaxFunctorMapId (b, d)).hom ≫
        (ρ_ ((tensorPrelaxFunctor (B := B)).map ((f, g) : (a, c) ⟶ (b, d)))).hom := by
  -- Expand the local two-cell action while retaining the full comparison equation.
  change ((tensorLeft a).map₂ (ρ_ g).hom ▷ tensorRightMap (f ≫ 𝟙 b) d ≫
    tensorLeftMap a g ◁ (tensorRight d).map₂ (ρ_ f).hom) =
      (tensorMapComp f (𝟙 b) g (𝟙 d)).hom ≫
        (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorMapId b d).hom ≫
        (ρ_ (tensorLeftMap a g ≫ tensorRightMap f d)).hom
  simp only [tensorMapComp_id_snd_right, tensorMapId_hom, Strict.rightUnitor_eqToIso,
    eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
  let p := congrArg (fun k : c ⟶ d => tensorLeftMap a k) (Strict.comp_id g)
  let q := congrArg (fun k : a ⟶ b => tensorRightMap k d) (Strict.comp_id f)
  let comparison : tensorLeftMap a (g ≫ 𝟙 d) ≫ tensorRightMap (f ≫ 𝟙 b) d =
      (tensorLeftMap a g ≫ tensorRightMap f d) ≫
        (tensorLeftMap b (𝟙 d) ≫ tensorRightMap (𝟙 b) d) := by
    simp only [tensorLeftMap_id, tensorRightMap_id, Strict.comp_id]
  let unit : tensorLeftMap b (𝟙 d) ≫ tensorRightMap (𝟙 b) d = 𝟙 (b ⊠ d) := by
    rw [tensorLeftMap_id, tensorRightMap_id, Strict.id_comp]
  -- Both sides now use the canonical hom-categories, before any transport rewrites.
  change (eqToHom p ▷ tensorRightMap (f ≫ 𝟙 b) d ≫
    tensorLeftMap a g ◁ eqToHom q) = eqToHom comparison ≫
      (tensorLeftMap a g ≫ tensorRightMap f d) ◁ eqToHom unit ≫
      eqToHom (Strict.comp_id (tensorLeftMap a g ≫ tensorRightMap f d))
  simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]

end TauCeti.SemistrictMonoidal
