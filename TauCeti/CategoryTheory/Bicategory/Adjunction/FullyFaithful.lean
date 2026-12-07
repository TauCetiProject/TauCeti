/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Specified adjunctions along locally fully faithful pseudofunctors

A pseudofunctor that is fully faithful on each hom-category reflects specified adjunctions.
Take preimages of the unit and counit after inserting the identity and composition constraints;
faithfulness reflects the triangle identities. This generalizes the transfer for locally
induced bicategories in `TauCeti.BicategoryInductionData.liftAdjunction`. It is inverse to Mathlib's
`CategoryTheory.Pseudofunctor.mapAdjunction` on the full specified data.

When a strict `2`-functor `F` has a strict right inverse `G` (`F.comp G = StrictPseudofunctor.id`),
the lifted adjunction along `F` agrees heterogeneously with `G.mapAdjunction`.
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

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- For a locally fully faithful strict `2`-functor `F` with strict right inverse `G`
(`F.comp G = StrictPseudofunctor.id B`), lifting a specified adjunction along `F` agrees
heterogeneously with applying `G.mapAdjunction`. -/
theorem liftAdjunction_heq_mapAdjunction
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C B)
    (hF : ∀ a b, (F.mapFunctor a b).FullyFaithful)
    (hFG : F.comp G = StrictPseudofunctor.id B)
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : F.map f ⊣ F.map g) :
    HEq (F.toPseudofunctor.liftAdjunction hF adj) (G.mapAdjunction adj) := by
  have ha : G.obj (F.obj a) = a :=
    congr_fun (congrArg (fun K : StrictPseudofunctor B B ↦ K.obj) hFG) a
  have hb : G.obj (F.obj b) = b :=
    congr_fun (congrArg (fun K : StrictPseudofunctor B B ↦ K.obj) hFG) b
  have hf : HEq (G.map (F.map f)) f :=
    congr_arg_heq (fun K : StrictPseudofunctor B B ↦ K.map f) hFG
  have hg : HEq (G.map (F.map g)) g :=
    congr_arg_heq (fun K : StrictPseudofunctor B B ↦ K.map g) hFG
  have hunit : HEq (F.toPseudofunctor.liftAdjunction hF adj).unit (G.mapAdjunction adj).unit := by
    have h₁ := congrArg G.map₂ (F.toPseudofunctor.map₂_liftAdjunction_unit hF adj)
    have h₂ : HEq (G.map₂ (F.toPseudofunctor.map₂ (F.toPseudofunctor.liftAdjunction hF adj).unit))
        (F.toPseudofunctor.liftAdjunction hF adj).unit :=
      congr_arg_heq (fun K : StrictPseudofunctor B B ↦
        K.map₂ (F.toPseudofunctor.liftAdjunction hF adj).unit) hFG
    refine h₂.symm.trans ((heq_of_eq h₁).trans ?_)
    rw [F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
      G.map₂_comp, G.map₂_comp, G.map₂_eqToHom, G.map₂_eqToHom, G.mapAdjunction_unit']
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  have hcounit :
      HEq (F.toPseudofunctor.liftAdjunction hF adj).counit (G.mapAdjunction adj).counit := by
    have h₁ := congrArg G.map₂ (F.toPseudofunctor.map₂_liftAdjunction_counit hF adj)
    have h₂ : HEq (G.map₂ (F.toPseudofunctor.map₂
          (F.toPseudofunctor.liftAdjunction hF adj).counit))
        (F.toPseudofunctor.liftAdjunction hF adj).counit :=
      congr_arg_heq (fun K : StrictPseudofunctor B B ↦
        K.map₂ (F.toPseudofunctor.liftAdjunction hF adj).counit) hFG
    refine h₂.symm.trans ((heq_of_eq h₁).trans ?_)
    rw [F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
      G.map₂_comp, G.map₂_comp, G.map₂_eqToHom, G.map₂_eqToHom, G.mapAdjunction_counit']
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  have hgen : ∀ {a' b' : B}, a = a' → b = b' →
      ∀ {f' : a' ⟶ b'} {g' : b' ⟶ a'}, HEq f f' → HEq g g' →
      ∀ (A₁ : f ⊣ g) (A₂ : f' ⊣ g'), HEq A₁.unit A₂.unit → HEq A₁.counit A₂.counit →
      HEq A₁ A₂ := by
    rintro a' b' rfl rfl f' g' hf' hg' A₁ A₂ hu hc
    cases eq_of_heq hf'
    cases eq_of_heq hg'
    exact heq_of_eq (Adjunction.ext (eq_of_heq hu) (eq_of_heq hc))
  exact hgen ha.symm hb.symm hf.symm hg.symm _ _ hunit hcounit

end CategoryTheory.StrictPseudofunctor
