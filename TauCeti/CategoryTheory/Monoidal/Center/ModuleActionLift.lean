/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Action

/-!
# The central lift of the module action

The central action lifts to the Drinfeld centre of the category of module endofunctors.
The outward half-braiding with a module endofunctor is its forward lineator. Composition
as tensor product makes the source braiding the reverse of the ordinary centre braiding.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §7.16 and Proposition 8.5.3.
The formalization was aided by Muse Spark and Codex.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction TauCeti
open CategoryTheory.Functor.LaxLeftLinear
open CategoryTheory.Functor.OplaxLeftLinear

namespace CategoryTheory.Center

variable (R : Type*) [Semiring R] {C : Type*} [Category C] [MonoidalCategory C]
  {M : Type*} [Category M] [MonoidalLeftAction C M]

private theorem lineator_swap (F : M ⥤ M) [F.LaxLeftLinear C] {c z : C}
    (f : c ⊗ z ⟶ z ⊗ c) (m : M) :
    (((αₗ c z (F.obj m)).inv ≫ f ⊵ₗ F.obj m ≫
      (αₗ z c (F.obj m)).hom) ≫ z ⊴ₗ μₗ F c m) ≫
        μₗ F z (c ⊙ₗ m) =
    c ⊴ₗ μₗ F z m ≫ μₗ F c (z ⊙ₗ m) ≫
      F.map ((αₗ c z m).inv ≫ f ⊵ₗ m ≫ (αₗ z c m).hom) := by
  simp only [Category.assoc]
  have regroup := μₗ_associativity_assoc F c z m
    (F.map (αₗ c z m).inv)
  simp only [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.comp_id] at regroup
  rw [← μₗ_associativity F z c m, μₗ_naturality_left_assoc F f m, regroup]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]

variable [Preadditive M] [Linear R M]
  [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear R]

private theorem actionSwap_linear (Z : Center C) (F : ModuleFunctor R C M M) (c : C)
    (m : M) :
    μₗ ((actionModuleFunctor R M Z) ⊗ F).toFunctor c m ≫
        μₗ F.toFunctor Z.1 (c ⊙ₗ m) =
      c ⊴ₗ μₗ F.toFunctor Z.1 m ≫ μₗ (F ⊗ actionModuleFunctor R M Z).toFunctor c m := by
  simp only [ModuleFunctor.tensorObj_μₗ, actionModuleFunctor_μₗ]
  exact lineator_swap F.toFunctor (Z.2.β c).inv m

/-- The action of a central object commutes with a module endofunctor by its left lineator. -/
noncomputable def actionModuleSwap (Z : Center C) (F : ModuleFunctor R C M M) :
    actionModuleFunctor R M Z ⊗ F ≅ F ⊗ actionModuleFunctor R M Z :=
  ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m ↦ Functor.LeftLinear.μₗIso F.toFunctor Z.1 m)
      (fun f ↦ μₗ_naturality_right F.toFunctor Z.1 f))
    ⟨actionSwap_linear R Z F⟩

/-- The forward interchange is the lax lineator on each object. -/
@[simp]
theorem actionModuleSwap_hom_app (Z : Center C) (F : ModuleFunctor R C M M) (m : M) :
    (actionModuleSwap R Z F).hom.val.app m = μₗ F.toFunctor Z.1 m := by
  rfl

/-- The inverse interchange is the oplax lineator on each object. -/
@[simp]
theorem actionModuleSwap_inv_app (Z : Center C) (F : ModuleFunctor R C M M) (m : M) :
    (actionModuleSwap R Z F).inv.val.app m = δₗ F.toFunctor Z.1 m := by
  rfl

/-- The lineators give the central action its half-braiding with all module endofunctors. -/
noncomputable def actionModuleHalfBraiding (Z : Center C) :
    HalfBraiding (actionModuleFunctor R M Z) where
  β := actionModuleSwap R Z
  naturality {F G} τ := by
    apply ModuleFunctor.hom_ext
    ext m
    simp only [ModuleFunctor.comp_val, NatTrans.comp_app, ModuleFunctor.whiskerLeft_val,
      ModuleFunctor.whiskerRight_val, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      actionModuleSwap_hom_app]
    exact (τ.property.μₗ_comp_app Z.1 m).symm
  monoidal F G := by
    apply ModuleFunctor.hom_ext
    ext m
    simp only [ModuleFunctor.comp_val, NatTrans.comp_app, ModuleFunctor.whiskerLeft_val,
      ModuleFunctor.whiskerRight_val, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      ModuleFunctor.associator_hom_val, ModuleFunctor.associator_inv_val,
      Functor.associator_hom_app, Functor.associator_inv_app,
      actionModuleSwap_hom_app]
    change μₗ (F ⊗ G).toFunctor Z.1 m =
      𝟙 (Z.1 ⊙ₗ F.toFunctor.obj (G.toFunctor.obj m)) ≫
        μₗ F.toFunctor Z.1 (G.toFunctor.obj m) ≫
        𝟙 (F.toFunctor.obj (Z.1 ⊙ₗ G.toFunctor.obj m)) ≫
        F.toFunctor.map (μₗ G.toFunctor Z.1 m) ≫
        𝟙 (F.toFunctor.obj (G.toFunctor.obj (Z.1 ⊙ₗ m)))
    exact (ModuleFunctor.tensorObj_μₗ F G Z.1 m).trans
      (by simp only [Category.id_comp, Category.comp_id])

/-- The action of a centre object, equipped with its module-endofunctor half-braiding. -/
@[expose] noncomputable def actionModuleCentral (Z : Center C) : Center (ModuleFunctor R C M M) :=
  ⟨actionModuleFunctor R M Z, actionModuleHalfBraiding R Z⟩

/-- The underlying object of the central lift is the original central action. -/
@[simp] theorem actionModuleCentral_fst (Z : Center C) :
    (actionModuleCentral R (M := M) Z).1 = actionModuleFunctor R M Z := by
  rfl

/-- The lifted action's half-braiding is the module swap defined by the lineator. -/
@[simp] theorem actionModuleCentral_β (Z : Center C) (F : ModuleFunctor R C M M) :
    (actionModuleCentral R Z).2.β F = actionModuleSwap R Z F := by
  rfl

/-- The lifted action on a morphism of central objects. -/
noncomputable def actionModuleCentralMap {Z W : Center C} (f : Z ⟶ W) :
    actionModuleCentral R (M := M) Z ⟶ actionModuleCentral R (M := M) W where
  f := (actionFunctor R C M).map f
  comm F := by
    apply ModuleFunctor.hom_ext
    ext m
    simp only [ModuleFunctor.comp_val, NatTrans.comp_app, actionModuleCentral_β,
      actionModuleSwap_hom_app]
    have right := congrArg (fun t ↦ t.app m)
      (ModuleFunctor.whiskerRight_val (G := F) ((actionFunctor R C M).map f))
    have left := congrArg (fun t ↦ t.app m)
      (ModuleFunctor.whiskerLeft_val (F := F) ((actionFunctor R C M).map f))
    have middle :
        ((Functor.whiskerLeft F.toFunctor ((actionFunctor R C M).map f).val).app m) ≫
            μₗ F.toFunctor W.1 m =
          μₗ F.toFunctor Z.1 m ≫
            (Functor.whiskerRight ((actionFunctor R C M).map f).val F.toFunctor).app m := by
      simp only [actionFunctor_map_val]
      exact μₗ_naturality_left F.toFunctor f.f m
    exact (congrArg (· ≫ μₗ F.toFunctor W.1 m) right).trans
      (middle.trans (congrArg (μₗ F.toFunctor Z.1 m ≫ ·) left.symm))

/-- Lift the central action functor into the Drinfeld centre of module endofunctors. -/
@[expose] noncomputable def moduleActionLift : Center C ⥤ Center (ModuleFunctor R C M M) where
  obj := actionModuleCentral R
  map := actionModuleCentralMap R (M := M)
  map_id Z := by
    exact Center.ext _ _ ((actionFunctor R C M).map_id Z)
  map_comp f g := by
    exact Center.ext _ _ ((actionFunctor R C M).map_comp f g)

/-- The lifted functor sends an object to the action with its lineator half-braiding. -/
@[simp] theorem moduleActionLift_obj (Z : Center C) :
    (moduleActionLift R (M := M)).obj Z = actionModuleCentral R Z := by
  rfl

variable (C M) in
/-- Forgetting the endofunctor half-braiding recovers the original central action. -/
theorem moduleActionLift_comp_forget :
    moduleActionLift R (C := C) (M := M) ⋙ Center.forget (ModuleFunctor R C M M) =
      actionFunctor R C M := by
  rfl

private noncomputable def moduleActionLiftUnitIso :
    𝟙_ (Center (ModuleFunctor R C M M)) ≅
      (moduleActionLift R (C := C) (M := M)).obj (𝟙_ (Center C)) :=
  Center.mkIso (Functor.Monoidal.εIso (actionFunctor R C M)) (fun F ↦ by
    apply ModuleFunctor.hom_ext
    ext m
    let e := (Functor.Monoidal.εIso (actionFunctor R C M)).hom
    have left := congrArg (fun t ↦ t.app m) (ModuleFunctor.whiskerRight_val (G := F) e)
    have right := congrArg (fun t ↦ t.app m) (ModuleFunctor.whiskerLeft_val (F := F) e)
    have βleft :
        ((((moduleActionLift R (M := M)).obj (𝟙_ (Center C))).2.β F).hom).val.app m =
          μₗ F.toFunctor (𝟙_ C) m :=
      actionModuleSwap_hom_app R (𝟙_ (Center C)) F m
    have βright := congrArg (fun e : 𝟙_ (ModuleFunctor R C M M) ⊗ F ≅
        F ⊗ 𝟙_ (ModuleFunctor R C M M) ↦ e.hom.val.app m) (Center.tensorUnit_snd_β F)
    have unitComponent :
        ((λ_ F).hom ≫ (ρ_ F).inv).val.app m = 𝟙 (F.toFunctor.obj m) := by
      simp
    have lhs : (e ▷ F).val.app m = (λₗ (F.toFunctor.obj m)).inv :=
      left.trans (actionFunctor_ε_val_app R (F.toFunctor.obj m))
    have rhs : (F ◁ e).val.app m = F.toFunctor.map (λₗ m).inv :=
      right.trans (congrArg F.toFunctor.map (actionFunctor_ε_val_app R m))
    have unitLaw : (λₗ (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (𝟙_ C) m =
        F.toFunctor.map (λₗ m).inv := by
      rw [← cancel_mono (F.toFunctor.map (λₗ m).hom), Category.assoc, ← μₗ_unitality]
      simp only [Iso.inv_hom_id, ← Functor.map_comp, Functor.map_id]
    exact (congrArg₂ CategoryStruct.comp lhs βleft).trans
      (unitLaw.trans ((Category.id_comp _).symm.trans
        (congrArg₂ CategoryStruct.comp (βright.trans unitComponent) rhs).symm)))

private theorem actionModuleTensor_β_app (Z W : Center C) (F : ModuleFunctor R C M M) (m : M) :
    ((((actionModuleCentral R Z ⊗ actionModuleCentral R W).2.β F).hom).val.app m) =
      Z.1 ⊴ₗ μₗ F.toFunctor W.1 m ≫ μₗ F.toFunctor Z.1 (W.1 ⊙ₗ m) := by
  have expansion := congrArg (fun e : (actionModuleFunctor R M Z ⊗
      actionModuleFunctor R M W) ⊗ F ≅ F ⊗
        (actionModuleFunctor R M Z ⊗ actionModuleFunctor R M W) ↦ e.hom.val.app m)
    (Center.tensorObj_snd_β (actionModuleCentral R (M := M) Z)
      (actionModuleCentral R (M := M) W) F)
  refine expansion.trans ?_
  let S := actionModuleFunctor R M Z
  let T := actionModuleFunctor R M W
  change ((α_ S T F ≪≫ (S ◁ᵢ actionModuleSwap R W F) ≪≫ (α_ S F T).symm ≪≫
      (actionModuleSwap R Z F ▷ᵢ T) ≪≫ α_ F S T).hom).val.app m = _
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    ModuleFunctor.comp_val, NatTrans.comp_app, ModuleFunctor.associator_hom_val,
    ModuleFunctor.associator_inv_val, ModuleFunctor.whiskerLeft_val, ModuleFunctor.whiskerRight_val,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, actionModuleSwap_hom_app]
  change 𝟙 (Z.1 ⊙ₗ W.1 ⊙ₗ F.toFunctor.obj m) ≫
      Z.1 ⊴ₗ μₗ F.toFunctor W.1 m ≫ 𝟙 (Z.1 ⊙ₗ F.toFunctor.obj (W.1 ⊙ₗ m)) ≫
      μₗ F.toFunctor Z.1 (W.1 ⊙ₗ m) ≫ 𝟙 (F.toFunctor.obj (Z.1 ⊙ₗ W.1 ⊙ₗ m)) = _
  simp only [Category.id_comp, Category.comp_id]

private noncomputable def moduleActionLiftTensorIso (Z W : Center C) :
    (moduleActionLift R (M := M)).obj Z ⊗ (moduleActionLift R (M := M)).obj W ≅
      (moduleActionLift R (M := M)).obj (Z ⊗ W) :=
  Center.mkIso (Functor.Monoidal.μIso (actionFunctor R C M) Z W) (fun F ↦ by
    apply ModuleFunctor.hom_ext
    ext m
    let e := (Functor.Monoidal.μIso (actionFunctor R C M) Z W).hom
    have left := congrArg (fun t ↦ t.app m) (ModuleFunctor.whiskerRight_val (G := F) e)
    have right := congrArg (fun t ↦ t.app m) (ModuleFunctor.whiskerLeft_val (F := F) e)
    have lhs : (e ▷ F).val.app m = (αₗ Z.1 W.1 (F.toFunctor.obj m)).inv :=
      left.trans (actionFunctor_μ_val_app R Z W (F.toFunctor.obj m))
    have rhs : (F ◁ e).val.app m = F.toFunctor.map (αₗ Z.1 W.1 m).inv :=
      right.trans (congrArg F.toFunctor.map (actionFunctor_μ_val_app R Z W m))
    have regroup := μₗ_associativity_assoc F.toFunctor Z.1 W.1 m
      (F.toFunctor.map (αₗ Z.1 W.1 m).inv)
    simp only [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.comp_id] at regroup
    have assocLaw :
        (αₗ Z.1 W.1 (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (Z.1 ⊗ W.1) m =
          Z.1 ⊴ₗ μₗ F.toFunctor W.1 m ≫ μₗ F.toFunctor Z.1 (W.1 ⊙ₗ m) ≫
            F.toFunctor.map (αₗ Z.1 W.1 m).inv :=
      (congrArg ((αₗ Z.1 W.1 (F.toFunctor.obj m)).inv ≫ ·) regroup).trans
        (by simp only [Iso.inv_hom_id_assoc])
    exact (congrArg₂ CategoryStruct.comp lhs (actionModuleSwap_hom_app R (Z ⊗ W) F m)).trans
      (assocLaw.trans ((Category.assoc _ _ _).symm.trans
        (congrArg₂ CategoryStruct.comp (actionModuleTensor_β_app R Z W F m) rhs).symm)))

/-- The structural isomorphisms of the lifted action. -/
noncomputable def moduleActionLiftCoreMonoidal :
    (moduleActionLift R (C := C) (M := M)).CoreMonoidal where
  εIso := moduleActionLiftUnitIso R
  μIso := moduleActionLiftTensorIso R
  μIso_hom_natural_left f X := by
    exact Center.ext _ _ ((actionFunctorCoreMonoidal R C M).μIso_hom_natural_left f X)
  μIso_hom_natural_right X f := by
    exact Center.ext _ _ ((actionFunctorCoreMonoidal R C M).μIso_hom_natural_right X f)
  associativity X Y Z := by
    exact Center.ext _ _ ((actionFunctorCoreMonoidal R C M).associativity X Y Z)
  left_unitality X := by
    exact Center.ext _ _ ((actionFunctorCoreMonoidal R C M).left_unitality X)
  right_unitality X := by
    exact Center.ext _ _ ((actionFunctorCoreMonoidal R C M).right_unitality X)

/-- The strong monoidal lift inherits its structural isomorphisms from the original action. -/
noncomputable instance : (moduleActionLift R (C := C) (M := M)).Monoidal :=
  (moduleActionLiftCoreMonoidal R).toMonoidal

/-- The lift retains the tensorator of the central action after forgetting. -/
@[simp] theorem moduleActionLift_μ_f (Z W : Center C) :
    (Functor.LaxMonoidal.μ (moduleActionLift R (M := M)) Z W).f =
      Functor.LaxMonoidal.μ (actionFunctor R C M) Z W := by
  rfl

/-- The lift retains the unit of the central action after forgetting. -/
@[simp] theorem moduleActionLift_ε_f :
    (Functor.LaxMonoidal.ε (moduleActionLift R (C := C) (M := M))).f =
      Functor.LaxMonoidal.ε (actionFunctor R C M) := by
  rfl

/-- The inverse tensorator forgets to the inverse tensorator of the central action. -/
@[simp] theorem moduleActionLift_δ_f (Z W : Center C) :
    (Functor.OplaxMonoidal.δ (moduleActionLift R (M := M)) Z W).f =
      Functor.OplaxMonoidal.δ (actionFunctor R C M) Z W := by
  rfl

/-- The counit forgets to the counit of the central action. -/
@[simp] theorem moduleActionLift_η_f :
    (Functor.OplaxMonoidal.η (moduleActionLift R (C := C) (M := M))).f =
      Functor.OplaxMonoidal.η (actionFunctor R C M) := by
  rfl

/-- The forward half-braiding of the lifted functor evaluates to the forward lineator. -/
@[simp] theorem moduleActionLift_β_hom_app (Z : Center C)
    (F : ModuleFunctor R C M M) (m : M) :
    ((((moduleActionLift R (M := M)).obj Z).2.β F).hom).val.app m =
      μₗ F.toFunctor Z.1 m :=
  actionModuleSwap_hom_app R Z F m

/-- The inverse half-braiding evaluates to the oplax lineator. -/
@[simp] theorem moduleActionLift_β_inv_app (Z : Center C)
    (F : ModuleFunctor R C M M) (m : M) :
    ((((moduleActionLift R (M := M)).obj Z).2.β F).inv).val.app m =
      δₗ F.toFunctor Z.1 m :=
  actionModuleSwap_inv_app R Z F m

/-- The lifted morphism forgets to the one given by the original central action. -/
@[simp] theorem moduleActionLift_map_f {Z W : Center C} (f : Z ⟶ W) :
    ((moduleActionLift R (M := M)).map f).f = (actionFunctor R C M).map f := by
  rfl

/-- At the tensor unit of the endofunctor category the outward component is an identity. -/
@[simp] theorem moduleActionLift_β_tensorUnit_app (Z : Center C) (m : M) :
    ((((moduleActionLift R (M := M)).obj Z).2.β (𝟙_ (ModuleFunctor R C M M))).hom).val.app m =
      𝟙 (Z.1 ⊙ₗ m) :=
  (moduleActionLift_β_hom_app R Z (𝟙_ (ModuleFunctor R C M M)) m).trans
    (ModuleFunctor.tensorUnit_μₗ Z.1 m)

open Functor.LaxMonoidal in
/-- The lifted action is braided for the reverse of the source centre braiding. -/
theorem moduleActionLift_braided (Z W : Center C) :
    μ (moduleActionLift R (M := M)) Z W ≫ (moduleActionLift R (M := M)).map (β_ W Z).inv =
      (β_ ((moduleActionLift R (M := M)).obj Z) ((moduleActionLift R (M := M)).obj W)).hom ≫
        μ (moduleActionLift R (M := M)) W Z := by
  apply Center.ext
  apply ModuleFunctor.hom_ext
  ext m
  simp only [Center.comp_f, moduleActionLift_μ_f, moduleActionLift_map_f, Center.braiding_hom_f']
  have source :
      ((actionFunctor R C M).map (β_ W Z).inv).val.app m = (W.2.β Z.1).inv ⊵ₗ m := by
    simp only [actionFunctor_map_val, Center.braiding_inv_f']
    rfl
  have target :
      μₗ (actionModuleFunctor R M W).toFunctor Z.1 m ≫ (αₗ W.1 Z.1 m).inv =
        (αₗ Z.1 W.1 m).inv ≫ (W.2.β Z.1).inv ⊵ₗ m := by
    exact (congrArg (· ≫ (αₗ W.1 Z.1 m).inv) (actionModuleFunctor_μₗ R W Z.1 m)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _)))))
  exact (congrArg₂ CategoryStruct.comp (actionFunctor_μ_val_app R Z W m) source).trans
    (target.symm.trans (congrArg₂ CategoryStruct.comp
      (moduleActionLift_β_hom_app R Z (actionModuleFunctor R M W) m)
      (actionFunctor_μ_val_app R W Z m)).symm)

/-- The lift from the source centre with its reverse braiding is a braided functor. -/
noncomputable instance instBraidedModuleActionLift :
    @Functor.Braided (Center C) _ _ (reverseBraiding (Center C))
      (Center (ModuleFunctor R C M M)) _ _ _ (moduleActionLift R (M := M)) :=
  @Functor.Braided.mk (Center C) _ _ (reverseBraiding (Center C))
    (Center (ModuleFunctor R C M M)) _ _ _ (moduleActionLift R (M := M)) _
    (moduleActionLift_braided R)

end CategoryTheory.Center
