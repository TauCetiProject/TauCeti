/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

/-!
# Specified adjunctions along locally fully faithful pseudofunctors

A pseudofunctor that is fully faithful on each hom-category reflects specified adjunctions.
Take preimages of the unit and counit after inserting the identity and composition constraints;
faithfulness reflects the triangle identities. This generalizes the transfer for locally
induced bicategories in `TauCeti.BicategoryInductionData.liftAdjunction`. It is inverse to Mathlib's
`CategoryTheory.Pseudofunctor.mapAdjunction` on the full specified data.

We also provide heterogeneous congruence (`CategoryTheory.Pseudofunctor.liftAdjunction_congr_heq`)
and, for a strict 2-functor with a strict two-sided inverse, a heterogeneous identification
(`CategoryTheory.StrictPseudofunctor.liftAdjunction_heq_mapAdjunction`) between lifting an
adjunction and mapping it along the inverse.
-/

public section

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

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

/-- Lifting heterogeneously equal specified adjunctions along a locally fully faithful
pseudofunctor yields heterogeneously equal lifted adjunctions when their endpoints and bounding
`1`-morphisms agree. -/
theorem liftAdjunction_congr_heq
    {a₁ a₂ b₁ b₂ : B} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {g₁ : b₁ ⟶ a₁} {g₂ : b₂ ⟶ a₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    {adj₁ : F.map f₁ ⊣ F.map g₁} {adj₂ : F.map f₂ ⊣ F.map g₂}
    (hadj : HEq adj₁ adj₂) :
    HEq (F.liftAdjunction h adj₁) (F.liftAdjunction h adj₂) := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  cases eq_of_heq hadj
  rfl

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- If a locally fully faithful strict 2-functor `F` has a strict two-sided inverse `G`,
lifting a specified adjunction along `F` is heterogeneously equal to mapping it along `G`. -/
theorem liftAdjunction_heq_mapAdjunction
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C B)
    (hF : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (hFG : F.comp G = StrictPseudofunctor.id B)
    (hGF : G.comp F = StrictPseudofunctor.id C)
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : F.map f ⊣ F.map g) :
    HEq (F.toPseudofunctor.liftAdjunction hF adj) (G.mapAdjunction adj) := by
  have ha : G.obj (F.obj a) = a :=
    congrArg (fun K : StrictPseudofunctor B B ↦ K.obj a) hFG
  have hb : G.obj (F.obj b) = b :=
    congrArg (fun K : StrictPseudofunctor B B ↦ K.obj b) hFG
  have hf : HEq (G.map (F.map f)) f :=
    congr_arg_heq (fun K : StrictPseudofunctor B B ↦ K.map f) hFG
  have hg : HEq (G.map (F.map g)) g :=
    congr_arg_heq (fun K : StrictPseudofunctor B B ↦ K.map g) hFG
  have hadj : HEq (F.mapAdjunction (G.mapAdjunction adj)) adj :=
    (heq_of_eq (StrictPseudofunctor.comp_mapAdjunction G F adj).symm).trans
      ((congr_arg_heq (fun K : StrictPseudofunctor C C ↦ K.mapAdjunction adj) hGF).trans
        (heq_of_eq (StrictPseudofunctor.id_mapAdjunction adj)))
  have hlift : HEq (F.toPseudofunctor.liftAdjunction hF (F.mapAdjunction (G.mapAdjunction adj)))
      (F.toPseudofunctor.liftAdjunction hF adj) :=
    F.toPseudofunctor.liftAdjunction_congr_heq hF ha hb hf hg hadj
  have hl : F.toPseudofunctor.liftAdjunction hF (F.mapAdjunction (G.mapAdjunction adj)) =
      G.mapAdjunction adj :=
    F.toPseudofunctor.liftAdjunction_mapAdjunction hF (G.mapAdjunction adj)
  exact hlift.symm.trans (heq_of_eq hl)

end CategoryTheory.StrictPseudofunctor
