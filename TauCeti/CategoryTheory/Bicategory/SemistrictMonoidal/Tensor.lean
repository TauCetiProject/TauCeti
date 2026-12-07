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
cubical tensor presentation; the pseudofunctor coherence equations require separate proofs.

## References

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
@[expose, simps! obj map]
def tensorHomFunctor (a b c d : B) : (a ⟶ b) × (c ⟶ d) ⥤ (a ⊠ c ⟶ b ⊠ d) :=
  CategoryTheory.Prod.swap (a ⟶ b) (c ⟶ d) ⋙
    ((tensorLeft a).mapFunctor c d).prod ((tensorRight d).mapFunctor a b) ⋙
      Functor.uncurry.obj (precomposing (a ⊠ c) (a ⊠ d) (b ⊠ d))

/-- The other order of tensoring two morphisms, with right tensoring followed by left tensoring. -/
@[expose, simps! obj map]
def tensorHomFunctorReverse (a b c d : B) : (a ⟶ b) × (c ⟶ d) ⥤ (a ⊠ c ⟶ b ⊠ d) :=
  ((tensorRight c).mapFunctor a b).prod ((tensorLeft b).mapFunctor c d) ⋙
    Functor.uncurry.obj (precomposing (a ⊠ c) (b ⊠ c) (b ⊠ d))

/-- The tensorator is natural in the pair of morphisms simultaneously. -/
@[expose]
def tensoratorNatIso (a b c d : B) :
    tensorHomFunctor a b c d ≅ tensorHomFunctorReverse a b c d :=
  NatIso.ofComponents (fun fg => tensorator fg.1 fg.2) (by
    intro X Y η
    change (tensorLeftMap₂ a η.2 ▷ tensorRightMap X.1 d ≫
      tensorLeftMap a Y.2 ◁ tensorRightMap₂ η.1 d) ≫ (tensorator Y.1 Y.2).hom =
        (tensorator X.1 X.2).hom ≫ (tensorRightMap₂ η.1 c ▷ tensorLeftMap b X.2 ≫
          tensorRightMap Y.1 c ◁ tensorLeftMap₂ b η.2)
    rw [Category.assoc, tensorator_hom_naturality_left, ← Category.assoc,
      tensorator_hom_naturality_right, Category.assoc, whisker_exchange])

/-- The object and local-functor data of the two-variable tensor. -/
@[expose]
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
    (tensorPrelaxFunctor (B := B)).map f =
      tensorLeftMap a.1 f.2 ≫ tensorRightMap f.1 b.2 := (rfl)

/-- The identity comparison determined by the strict tensoring identity equations. -/
@[expose]
def tensorMapId (a b : B) :
    tensorLeftMap a (𝟙 b) ≫ tensorRightMap (𝟙 a) b ≅ 𝟙 (a ⊠ b) :=
  eqToIso (by rw [tensorLeftMap_id, tensorRightMap_id, Strict.id_comp])

/-- The composition comparison for two successive pairs, using the forward tensorator. -/
@[expose]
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

/-- Up to its boundary transports, the comparison is the whiskered middle tensorator. -/
theorem tensorMapComp_hom_heq {a b c d e h : B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    (tensorMapComp f₁ f₂ g₁ g₂).hom ≍
      tensorLeftMap a g₁ ◁ ((tensorator f₁ g₂).hom ▷ tensorRightMap f₂ h) := by
  rw [tensorMapComp_hom]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

/-- The cubical comparison is equality transport when the first left morphism is an identity. -/
theorem tensorMapComp_id_left {a b d e h : B} (f : a ⟶ b)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    tensorMapComp (𝟙 a) f g₁ g₂ = eqToIso (by
      simp only [tensorLeftMap_comp, tensorRightMap_id,
        Strict.id_comp, Strict.comp_id, Strict.assoc]) := by
  apply Iso.ext
  rw [tensorMapComp_hom]
  simp only [Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, tensorator_hom_id_left, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, eqToHom_trans]

/-- The cubical comparison is equality transport when the second right morphism is an identity. -/
theorem tensorMapComp_id_right {a b c d e : B} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g : d ⟶ e) :
    tensorMapComp f₁ f₂ g (𝟙 e) = eqToIso (by
      simp only [tensorRightMap_comp, tensorLeftMap_id,
        Strict.id_comp, Strict.comp_id, Strict.assoc]) := by
  apply Iso.ext
  rw [tensorMapComp_hom]
  simp only [Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, tensorator_hom_id_right, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, eqToHom_trans]

/-- The binary tensor preserves the left unitor through its specified comparisons. -/
theorem tensorMap₂_left_unitor {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorPrelaxFunctor (B := B)).map₂ (λ_ ((f, g) : (a, c) ⟶ (b, d))).hom =
      (tensorMapComp (𝟙 a) f (𝟙 c) g).hom ≫
        (tensorMapId a c).hom ▷ (tensorLeftMap a g ≫ tensorRightMap f d) ≫
        (λ_ (tensorLeftMap a g ≫ tensorRightMap f d)).hom := by
  simp only [tensorMapComp_id_left, tensorMapId, Strict.leftUnitor_eqToIso,
    eqToIso.hom, PrelaxFunctor.map₂_eqToHom, eqToHom_whiskerRight, eqToHom_trans]
  -- The remaining equality transports have definitionally identical endpoints; their
  -- equality witnesses agree by proof irrelevance.
  rfl

/-- The binary tensor preserves the right unitor through its specified comparisons. -/
theorem tensorMap₂_right_unitor {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorPrelaxFunctor (B := B)).map₂ (ρ_ ((f, g) : (a, c) ⟶ (b, d))).hom =
      (tensorMapComp f (𝟙 b) g (𝟙 d)).hom ≫
        (tensorLeftMap a g ≫ tensorRightMap f d) ◁ (tensorMapId b d).hom ≫
        (ρ_ (tensorLeftMap a g ≫ tensorRightMap f d)).hom := by
  simp only [tensorMapComp_id_right, tensorMapId, Strict.rightUnitor_eqToIso,
    eqToIso.hom, PrelaxFunctor.map₂_eqToHom, whiskerLeft_eqToHom, eqToHom_trans]
  -- As for the left unitor, only the equality witnesses of the same transport remain.
  rfl

end TauCeti.SemistrictMonoidal
