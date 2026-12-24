/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Module endofunctors of the regular module

Let `C` be an `R`-linear monoidal category acting on itself on the left, `c ⊙ₗ m = c ⊗ m`. Right
tensoring by `X` is a module endofunctor (`TauCeti.ModuleFunctor.tensorRightModuleFunctor`), and
every module endofunctor `F` is right tensoring by `F 𝟙`, through `U ⊗ F 𝟙 ≅ F (U ⊗ 𝟙) ≅ F U`
built from the lineator of `F` at the unit (`TauCeti.ModuleFunctor.regularUnitIso`,
`TauCeti.ModuleFunctor.isoOfMopUnit`). Left-linear transformations between right tensorings are
right tensorings by morphisms (`TauCeti.ModuleFunctor.app_eq_whiskerLeft_of_isLeftLinear`).

The tensor product of module endofunctors is composition in the order `F ⊗ G = G ⋙ F`, so that
`tensorRight X ⊗ tensorRight Y ≅ tensorRight (Y ⊗ X)`: the module endofunctors form the monoidal
opposite. The functor `TauCeti.ModuleFunctor.ofMop R C : Cᴹᵒᵖ ⥤ ModuleFunctor R C C C`,
`mop X ↦ tensorRight X`, is monoidal, with tensorator the associator
`(m ⊗ Y) ⊗ X ≅ m ⊗ (Y ⊗ X)` and unit the inverse right unitor, and it is full, faithful and
essentially surjective, giving `TauCeti.ModuleFunctor.mopEquivalence R C`.

## Main declarations

* `TauCeti.ModuleFunctor.ofMop` and its monoidal structure
  `TauCeti.ModuleFunctor.ofMopCoreMonoidal`;
* `TauCeti.ModuleFunctor.isoOfMopUnit`: a module endofunctor is right tensoring by its value at
  the unit;
* `TauCeti.ModuleFunctor.mopEquivalence`: `Cᴹᵒᵖ ≌ ModuleFunctor R C C C`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

namespace TauCeti.ModuleFunctor

variable (R : Type*) [Semiring R] (C : Type*) [Category C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- Right tensoring by `X`, as a module endofunctor of the regular module. -/
noncomputable def tensorRightModuleFunctor (X : C) : ModuleFunctor R C C C where
  toFunctor := tensorRight X
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := inferInstance

variable {R C} in
/-- Whiskering by a morphism is left-linear between right tensorings. -/
instance isLeftLinear_tensoringRight_map {X Y : C} (g : X ⟶ Y) :
    NatTrans.IsLeftLinear ((tensoringRight C).map g) C :=
  ⟨fun c m ↦ by simp⟩

/-- Right tensoring as a functor from the monoidal opposite to the module endofunctors. -/
noncomputable def ofMop : Cᴹᵒᵖ ⥤ ModuleFunctor R C C C where
  obj X := tensorRightModuleFunctor R C X.unmop
  map f := ⟨(tensoringRight C).map f.unmop, isLeftLinear_tensoringRight_map f.unmop⟩
  map_id X := by ext; simp [tensorRightModuleFunctor]
  map_comp f g := by ext; simp [tensorRightModuleFunctor]; rfl

/-- The monoidal structure of `ofMop`: `(m ⊗ Y) ⊗ X ≅ m ⊗ (Y ⊗ X)` by the associator, and
`m ≅ m ⊗ 𝟙_ C` by the right unitor. -/
noncomputable def ofMopCoreMonoidal : (ofMop R C).CoreMonoidal where
  εIso := isoMk (NatIso.ofComponents (fun m ↦ (ρ_ m).symm) fun f ↦
      rightUnitor_inv_naturality f)
    ⟨fun c m ↦ by
      rw [tensorUnit_μₗ]
      have h : μₗ ((ofMop R C).obj (𝟙_ Cᴹᵒᵖ)).toFunctor c m = (α_ c m (𝟙_ C)).inv :=
        tensorRight_μₗ _ _ _
      rw [h]
      exact (show 𝟙 _ ≫ (ρ_ (c ⊗ m)).inv = c ◁ (ρ_ m).inv ≫ (α_ c m (𝟙_ C)).inv by simp)⟩
  μIso X Y := isoMk (NatIso.ofComponents (fun m ↦ α_ m Y.unmop X.unmop)
      fun f ↦ associator_naturality_left f _ _) ⟨fun c m ↦ by
      rw [tensorObj_μₗ]
      have hX : ∀ d, μₗ ((ofMop R C).obj X).toFunctor c d = (α_ c d X.unmop).inv :=
        fun d ↦ tensorRight_μₗ _ _ _
      have hY : μₗ ((ofMop R C).obj Y).toFunctor c m = (α_ c m Y.unmop).inv := tensorRight_μₗ _ _ _
      have hXY : μₗ ((ofMop R C).obj (X ⊗ Y)).toFunctor c m = (α_ c m (Y.unmop ⊗ X.unmop)).inv :=
        tensorRight_μₗ _ _ _
      rw [hX, hY, hXY]
      exact (show ((α_ c (m ⊗ Y.unmop) X.unmop).inv ≫ (α_ c m Y.unmop).inv ▷ X.unmop) ≫
          (α_ (c ⊗ m) Y.unmop X.unmop).hom =
        c ◁ (α_ m Y.unmop X.unmop).hom ≫ (α_ c m (Y.unmop ⊗ X.unmop)).inv by monoidal)⟩
  μIso_hom_natural_left f Z := by
    ext m
    exact (show (m ⊗ Z.unmop) ◁ f.unmop ≫ (α_ m Z.unmop _).hom =
      (α_ m Z.unmop _).hom ≫ m ◁ Z.unmop ◁ f.unmop by simp)
  μIso_hom_natural_right Z f := by
    ext m
    exact (show (m ◁ f.unmop) ▷ Z.unmop ≫ (α_ m _ Z.unmop).hom =
      (α_ m _ Z.unmop).hom ≫ m ◁ f.unmop ▷ Z.unmop by simp)
  associativity X Y Z := by
    ext m
    exact (show (α_ (m ⊗ Z.unmop) Y.unmop X.unmop).hom ≫ (α_ m Z.unmop (Y.unmop ⊗ X.unmop)).hom ≫
        m ◁ (α_ Z.unmop Y.unmop X.unmop).inv =
      𝟙 _ ≫ (α_ m Z.unmop Y.unmop).hom ▷ X.unmop ≫ (α_ m (Z.unmop ⊗ Y.unmop) X.unmop).hom by
        monoidal)
  left_unitality X := by
    ext m
    exact (show 𝟙 _ = (ρ_ (m ⊗ X.unmop)).inv ≫ (α_ m X.unmop (𝟙_ C)).hom ≫ m ◁ (ρ_ X.unmop).hom by
      monoidal)
  right_unitality X := by
    ext m
    exact (show 𝟙 _ = (ρ_ m).inv ▷ X.unmop ≫ (α_ m (𝟙_ C) X.unmop).hom ≫ m ◁ (λ_ X.unmop).hom by
      monoidal)

/-- `ofMop` is monoidal. -/
noncomputable instance : (ofMop R C).Monoidal := (ofMopCoreMonoidal R C).toMonoidal

section
omit [Preadditive C] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]
/-- For a left-linear endofunctor `F` of the regular module `C`, the comparison
`U ⊗ F 𝟙 ≅ F U` given by the lineator at `𝟙` and the right unitor. -/
noncomputable def regularUnitIso (F : C ⥤ C) [F.LeftLinear C] (U : C) :
    U ⊗ F.obj (𝟙_ C) ≅ F.obj U :=
  Functor.LeftLinear.μₗIso F U (𝟙_ C) ≪≫ F.mapIso (ρ_ U)

theorem regularUnitIso_isLeftLinear (F : C ⥤ C) [F.LeftLinear C] (c U : C) :
    μₗ (tensorRight (F.obj (𝟙_ C))) c U ≫ (regularUnitIso C F (c ⊗ U)).hom =
      c ◁ (regularUnitIso C F U).hom ≫ μₗ F c U := by
  have h := μₗ_associativity_inv F c U (𝟙_ C)
  simp only [regularUnitIso, Iso.trans_hom, Functor.LeftLinear.μₗIso, Functor.mapIso_hom,
    tensorRight_μₗ, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h' : (α_ c U (F.obj (𝟙_ C))).inv ≫ μₗ F (c ⊗ U) (𝟙_ C) =
      c ◁ μₗ F U (𝟙_ C) ≫ μₗ F c (U ⊗ 𝟙_ C) ≫ F.map (α_ c U (𝟙_ C)).inv := h.symm
  rw [reassoc_of% h', ← F.map_comp, ← whiskerLeft_rightUnitor]
  exact congrArg (_ ≫ ·) (μₗ_naturality_right F c (ρ_ U).hom).symm

theorem regularUnitIso_hom_naturality (F : C ⥤ C) [F.LeftLinear C] {U U' : C} (f : U ⟶ U') :
    f ▷ F.obj (𝟙_ C) ≫ (regularUnitIso C F U').hom = (regularUnitIso C F U).hom ≫ F.map f := by
  have h : f ▷ F.obj (𝟙_ C) ≫ μₗ F U' (𝟙_ C) = μₗ F U (𝟙_ C) ≫ F.map (f ▷ 𝟙_ C) :=
    μₗ_naturality_left F f (𝟙_ C)
  simp only [regularUnitIso, Iso.trans_hom, Functor.LeftLinear.μₗIso, Functor.mapIso_hom]
  rw [reassoc_of% h, ← F.map_comp, rightUnitor_naturality, F.map_comp, Category.assoc]

/-- A left-linear transformation between right tensorings is right tensoring by its value at the
unit, transported along the left unitors. -/
theorem app_eq_whiskerLeft_of_isLeftLinear {X Y : C} (τ : tensorRight X ⟶ tensorRight Y)
    (hτ : NatTrans.IsLeftLinear τ C) (m : C) :
    τ.app m = m ◁ ((λ_ X).inv ≫ τ.app (𝟙_ C) ≫ (λ_ Y).hom) := by
  have hl : (α_ m (𝟙_ C) X).inv ≫ τ.app (m ⊗ 𝟙_ C) = m ◁ τ.app (𝟙_ C) ≫ (α_ m (𝟙_ C) Y).inv := by
    have h := hτ.μₗ_comp_app m (𝟙_ C)
    rw [tensorRight_μₗ, tensorRight_μₗ] at h
    exact h
  have hn : (ρ_ m).hom ▷ X ≫ τ.app m = τ.app (m ⊗ 𝟙_ C) ≫ (ρ_ m).hom ▷ Y := τ.naturality _
  have h1 : τ.app m = (ρ_ m).inv ▷ X ≫ τ.app (m ⊗ 𝟙_ C) ≫ (ρ_ m).hom ▷ Y := by
    rw [← hn, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have h2 : τ.app (m ⊗ 𝟙_ C) = (α_ m (𝟙_ C) X).hom ≫ m ◁ τ.app (𝟙_ C) ≫ (α_ m (𝟙_ C) Y).inv := by
    rw [← hl, Iso.hom_inv_id_assoc]
  rw [h1, h2]
  monoidal

end

instance : (ofMop R C).Faithful where
  map_injective {X Y} f g h := by
    have h' := congrArg (fun τ : (ofMop R C).obj X ⟶ (ofMop R C).obj Y ↦ τ.val.app (𝟙_ C)) h
    change 𝟙_ C ◁ f.unmop = 𝟙_ C ◁ g.unmop at h'
    apply Quiver.Hom.unmop_inj
    exact (cancel_mono (λ_ Y.unmop).inv).1 ((leftUnitor_inv_naturality f.unmop).trans
      ((congrArg _ h').trans (leftUnitor_inv_naturality g.unmop).symm))

/-- Every module endofunctor of the regular module is right tensoring by its value at the unit. -/
noncomputable def isoOfMopUnit (F : ModuleFunctor R C C C) :
    (ofMop R C).obj (MonoidalOpposite.mop (F.toFunctor.obj (𝟙_ C))) ≅ F :=
  isoMk (NatIso.ofComponents (fun U ↦ regularUnitIso C F.toFunctor U) fun f ↦
      regularUnitIso_hom_naturality C F.toFunctor f)
    ⟨fun c U ↦ regularUnitIso_isLeftLinear C F.toFunctor c U⟩

instance : (ofMop R C).EssSurj where
  mem_essImage F := ⟨_, ⟨isoOfMopUnit R C F⟩⟩

instance : (ofMop R C).Full where
  map_surjective {X Y} τ := by
    refine ⟨((λ_ X.unmop).inv ≫ τ.val.app (𝟙_ C) ≫ (λ_ Y.unmop).hom).mop, ?_⟩
    ext m
    exact (app_eq_whiskerLeft_of_isLeftLinear C τ.val τ.property m).symm

noncomputable instance : (ofMop R C).IsEquivalence where

/-- The module endofunctors of the regular module are equivalent to the monoidal opposite. -/
noncomputable def mopEquivalence : Cᴹᵒᵖ ≌ ModuleFunctor R C C C := (ofMop R C).asEquivalence

end TauCeti.ModuleFunctor

end
