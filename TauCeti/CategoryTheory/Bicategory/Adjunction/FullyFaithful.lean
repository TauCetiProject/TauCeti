/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Specified adjunctions along locally fully faithful pseudofunctors

A pseudofunctor that is fully faithful on each hom-category reflects specified adjunctions.
Take preimages of the unit and counit after inserting the identity and composition constraints;
faithfulness reflects the triangle identities. This generalizes the transfer for locally
induced bicategories in `TauCeti.BicategoryInductionData.liftAdjunction`. It is inverse to Mathlib's
`CategoryTheory.Pseudofunctor.mapAdjunction` on the full specified data.

When a locally fully faithful pseudofunctor `F` has a left inverse `G` (`F.comp G = id`), the
lifted adjunction along `F` agrees heterogeneously with `G.mapAdjunction`
(`CategoryTheory.Pseudofunctor.liftAdjunction_heq_mapAdjunction`); the strict `2`-functor case
is `CategoryTheory.StrictPseudofunctor.liftAdjunction_heq_mapAdjunction`. In a strictly
commuting square of pseudofunctors `F₁.comp H = G.comp F₂` with locally fully faithful horizontal
legs `F₁` and `F₂`, mapping an adjunction lifted along `F₁` by the vertical leg `G` agrees with
lifting along `F₂` its image under the other vertical leg `H`
(`CategoryTheory.Pseudofunctor.mapAdjunction_liftAdjunction_of_comp_eq`).
-/

public section

open CategoryTheory Bicategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) (h : ∀ a b, (F.mapFunctor a b).FullyFaithful)
  {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Lift a specified adjunction along a locally fully faithful pseudofunctor, using the
chosen preimages on its hom-categories. -/
def liftAdjunction (adj : F.map f ⊣ F.map g) : f ⊣ g where
  unit := (h a a).preimage ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv)
  counit := (h b b).preimage ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv)
  left_triangle := by
    apply (h a b).map_injective
    -- Compute hom-functor endpoints before simplifying whiskering in C.
    dsimp only [PrelaxFunctor.mapFunctor]
    have hη := (h a a).map_preimage
      ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv)
    have hε := (h b b).map_preimage
      ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv)
    dsimp only [PrelaxFunctor.mapFunctor] at hη hε
    simp [leftZigzag, bicategoricalComp, hη, hε, F.map₂_iso_inv,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    simpa [leftZigzag, bicategoricalComp, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc] using congrArg
      (fun θ ↦ (F.mapComp (𝟙 a) f).hom ≫ (F.mapId a).hom ▷ F.map f ≫ θ ≫
        F.map f ◁ (F.mapId b).inv ≫ (F.mapComp f (𝟙 b)).inv) adj.left_triangle
  right_triangle := by
    apply (h b a).map_injective
    -- Compute hom-functor endpoints before simplifying whiskering in C.
    dsimp only [PrelaxFunctor.mapFunctor]
    have hη := (h a a).map_preimage
      ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv)
    have hε := (h b b).map_preimage
      ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv)
    dsimp only [PrelaxFunctor.mapFunctor] at hη hε
    simp [rightZigzag, bicategoricalComp, hη, hε, F.map₂_iso_inv,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    simpa [rightZigzag, bicategoricalComp, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc] using congrArg
      (fun θ ↦ (F.mapComp g (𝟙 a)).hom ≫ F.map g ◁ (F.mapId a).hom ≫ θ ≫
        (F.mapId b).inv ▷ F.map g ≫ (F.mapComp (𝟙 b) g).inv) adj.right_triangle

/-- The image of the lifted unit is the unit conjugated by the pseudofunctor constraints. -/
@[simp]
theorem map₂_liftAdjunction_unit (adj : F.map f ⊣ F.map g) :
    F.map₂ (F.liftAdjunction h adj).unit =
      (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv :=
  (h a a).map_preimage _

/-- The image of the lifted counit is the counit conjugated by the pseudofunctor constraints. -/
@[simp]
theorem map₂_liftAdjunction_counit (adj : F.map f ⊣ F.map g) :
    F.map₂ (F.liftAdjunction h adj).counit =
      (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv :=
  (h b b).map_preimage _

/-- Mapping a lifted adjunction recovers its full specified data. -/
@[simp]
theorem mapAdjunction_liftAdjunction (adj : F.map f ⊣ F.map g) :
    F.mapAdjunction (F.liftAdjunction h adj) = adj := by
  ext <;> simp [Category.assoc]

/-- Lifting a mapped adjunction recovers its full specified data. -/
@[simp]
theorem liftAdjunction_mapAdjunction (adj : f ⊣ g) :
    F.liftAdjunction h (F.mapAdjunction adj) = adj := by
  ext
  · apply (h a a).map_injective
    dsimp only [PrelaxFunctor.mapFunctor]
    simp [Category.assoc]
  · apply (h b b).map_injective
    dsimp only [PrelaxFunctor.mapFunctor]
    simp [Category.assoc]

/-- A locally fully faithful pseudofunctor gives an equivalence of specified adjunctions. -/
def adjunctionEquiv : (f ⊣ g) ≃ (F.map f ⊣ F.map g) where
  toFun := F.mapAdjunction
  invFun := F.liftAdjunction h
  left_inv := F.liftAdjunction_mapAdjunction h
  right_inv := F.mapAdjunction_liftAdjunction h

@[simp]
theorem adjunctionEquiv_apply (adj : f ⊣ g) :
    F.adjunctionEquiv h adj = F.mapAdjunction adj := (rfl)

@[simp]
theorem adjunctionEquiv_symm_apply (adj : F.map f ⊣ F.map g) :
    (F.adjunctionEquiv h).symm adj = F.liftAdjunction h adj := (rfl)

/-- If a locally fully faithful pseudofunctor `F` has a strict retraction `G`
(`F.comp G = Pseudofunctor.id B`), lifting a specified adjunction along `F` is heterogeneously
equal to mapping it along `G`. -/
theorem liftAdjunction_heq_mapAdjunction (G : C ⥤ᵖ B) (hFG : F.comp G = Pseudofunctor.id B)
    (adj : F.map f ⊣ F.map g) :
    HEq (F.liftAdjunction h adj) (G.mapAdjunction adj) := by
  have h1 : G.mapAdjunction adj = (F.comp G).mapAdjunction (F.liftAdjunction h adj) := by
    rw [Pseudofunctor.comp_mapAdjunction, F.mapAdjunction_liftAdjunction h adj]
  have h2 : HEq ((F.comp G).mapAdjunction (F.liftAdjunction h adj))
      ((Pseudofunctor.id B).mapAdjunction (F.liftAdjunction h adj)) :=
    congr_arg_heq (fun K : B ⥤ᵖ B ↦ K.mapAdjunction (F.liftAdjunction h adj)) hFG
  exact ((heq_of_eq h1).trans (h2.trans (heq_of_eq (Pseudofunctor.id_mapAdjunction _)))).symm

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor

/-- In a strictly commuting square of pseudofunctors `F₁.comp H = G.comp F₂` whose horizontal
legs `F₁` and `F₂` are locally fully faithful, mapping an adjunction lifted along `F₁` by `G`
agrees with lifting along `F₂` any adjunction heterogeneously equal to its image under `H`. -/
theorem mapAdjunction_liftAdjunction_of_comp_eq
    {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] {C₁ : Type u₂} [Bicategory.{w₂, v₂} C₁]
    {B₂ : Type u₃} [Bicategory.{w₃, v₃} B₂] {C₂ : Type u₄} [Bicategory.{w₄, v₄} C₂]
    (F₁ : B₁ ⥤ᵖ C₁) (F₂ : B₂ ⥤ᵖ C₂) (G : B₁ ⥤ᵖ B₂) (H : C₁ ⥤ᵖ C₂)
    (h₁ : ∀ a b, (F₁.mapFunctor a b).FullyFaithful)
    (h₂ : ∀ a b, (F₂.mapFunctor a b).FullyFaithful)
    (hsq : F₁.comp H = G.comp F₂)
    {a b : B₁} {f : a ⟶ b} {g : b ⟶ a}
    (adj₁ : F₁.map f ⊣ F₁.map g) (adj₂ : F₂.map (G.map f) ⊣ F₂.map (G.map g))
    (hadj : HEq (H.mapAdjunction adj₁) adj₂) :
    G.mapAdjunction (F₁.liftAdjunction h₁ adj₁) = F₂.liftAdjunction h₂ adj₂ := by
  apply (F₂.adjunctionEquiv h₂).injective
  rw [adjunctionEquiv_apply, adjunctionEquiv_apply, F₂.mapAdjunction_liftAdjunction h₂ adj₂]
  apply eq_of_heq
  refine (heq_of_eq (G.comp_mapAdjunction F₂ _).symm).trans ?_
  refine (congr_arg_heq
    (fun K : B₁ ⥤ᵖ C₂ ↦ K.mapAdjunction (F₁.liftAdjunction h₁ adj₁)) hsq.symm).trans ?_
  rw [F₁.comp_mapAdjunction H, F₁.mapAdjunction_liftAdjunction h₁ adj₁]
  exact hadj

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- For a locally fully faithful strict `2`-functor `F` with strict left inverse `G`
(`F.comp G = StrictPseudofunctor.id B`), lifting a specified adjunction along `F` agrees
heterogeneously with applying `G.mapAdjunction`. -/
theorem liftAdjunction_heq_mapAdjunction
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C B)
    (hF : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (hFG : F.comp G = StrictPseudofunctor.id B)
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : F.map f ⊣ F.map g) :
    HEq (F.toPseudofunctor.liftAdjunction hF adj) (G.mapAdjunction adj) :=
  F.toPseudofunctor.liftAdjunction_heq_mapAdjunction hF G.toPseudofunctor
    (congrArg (fun K : StrictPseudofunctor B B ↦ K.toPseudofunctor) hFG) adj

end CategoryTheory.StrictPseudofunctor
