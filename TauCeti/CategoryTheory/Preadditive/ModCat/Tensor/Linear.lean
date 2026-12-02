/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Linear
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic

import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Scalar-linear tensor products of modules over a linear category

For an `R`-linear category `C`, a scalar acts on `G ⊗_C F` by applying the tensor functor to
the corresponding scalar endomorphism of `F`. Balancing at the scalar identity of each
object shows that the endomorphism of `G` gives the same action. The resulting tensor functor
takes values in `ModuleCat R` and is `R`-linear in both module variables when `R` is commutative.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §6, pp. 26–27 (balanced
  tensor product), and §11, pp. 50–51 (the scalar action from the center on additive functors).
-/

public section

open CategoryTheory Opposite
open CategoryTheory.AdditiveFunctor (smulEnd)

universe u v w

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]
variable (R : Type*) [Ring R] [Linear R C]

attribute [local instance] AdditiveFunctor.sourceLinear

/-- The two scalar endomorphisms induce the same endomorphism of the coend tensor product. -/
theorem tensor_map_app_smulEnd (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R) :
    (tensor.map (smulEnd R r G)).app F = (tensor.obj G).map (smulEnd R r F) := by
  apply tensorObj_hom_ext
  intro X x y
  simpa only [tensor_map_app_tmul, tensor_obj_map_tmul, AdditiveFunctor.smulEnd_hom_app,
    Linear.op_smul, op_id] using tmul_balance (G := G) (F := F) (r • 𝟙 X) x y

/-- The tensor product over an `R`-linear category, with values in `R`-modules. The lift keeps
the underlying abelian groups and maps of `tensor`, so `tmul` can be used directly in the lifted
module. -/
@[expose]
noncomputable def linearTensor : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R :=
  (additiveFunctor (ModCat.{w} C) AddCommGrpCat.{w}).lift tensor
      (fun G ↦ (additiveFunctor_iff (tensor.obj G)).2 inferInstance) ⋙
    AdditiveFunctor.liftToModuleCatFunctor (ModCat.{w} C) R

/-- Scalars act on the tensor product through the scalar endomorphism of the second factor. -/
theorem linearTensor_smul (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R)
    (z : ((linearTensor R).obj G).obj F) :
    r • z = (tensor.obj G).map (smulEnd R r F) z := by
  have h : r • 𝟙 F = smulEnd R r F := by
    simp [AdditiveFunctor.sourceLinear_smul_eq_comp_smulEnd]
  exact (AdditiveFunctor.liftToModuleCat_smul R (.of (tensor.obj G)) F r z).trans
    (ConcreteCategory.congr_hom (congrArg (tensor.obj G).map h) z)

/-- On pure tensors, the scalar acts on the second entry. -/
@[simp]
theorem linearTensor_smul_tmul (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R)
    (X : C) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    HSMul.hSMul (β := ↑(((linearTensor R).obj G).obj F)) r (tmul X x y) =
      tmul X x (F.obj.map (r • 𝟙 (op X)) y) := by
  simpa only [tensor_obj_map_tmul, AdditiveFunctor.smulEnd_hom_app] using
    linearTensor_smul R G F r (tmul X x y)

/-- On pure tensors, the scalar can equally act on the first entry. -/
theorem linearTensor_smul_tmul_left (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R)
    (X : C) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    HSMul.hSMul (β := ↑(((linearTensor R).obj G).obj F)) r (tmul X x y) =
      tmul X (G.obj.map (r • 𝟙 (op (op X))) x) y := by
  simpa only [← tensor_map_app_smulEnd, tensor_map_app_tmul,
    AdditiveFunctor.smulEnd_hom_app] using linearTensor_smul R G F r (tmul X x y)

/-- For a fixed right module, the scalar-linear tensor functor is additive in the left module. -/
instance (G : ModCat.{w} Cᵒᵖ) : ((linearTensor R).obj G).Additive :=
  inferInstanceAs ((AdditiveFunctor.of (tensor.obj G)).liftToModuleCat R).Additive

/-- Forgetting the scalar action on the tensor product recovers the abelian-group-valued tensor
bifunctor up to natural isomorphism. It is the generic forgetful comparison of the module-valued
lift, whiskered by the additive tensor functor. -/
noncomputable def linearTensorForgetIso :
    linearTensor R (C := C) ⋙
      (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) ≅
        tensor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (AdditiveFunctor.liftToModuleCatFunctorForgetIso _ R) ≪≫
      ObjectProperty.liftCompιIso _ _ _

/-- The forgetful comparison acts as the identity on each tensor product. -/
@[simp↓]
theorem linearTensorForgetIso_hom_app_app_apply (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    (z : tensorObj G F) :
    ((linearTensorForgetIso R).hom.app G).app F z = z := by
  -- Unfolding `linearTensor` aligns the stated domain with that of the associator.
  simp only [linearTensorForgetIso, linearTensor, ObjectProperty.liftCompιIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [← Iso.app_hom, AdditiveFunctor.liftToModuleCatFunctorForgetIso_app]
  exact AdditiveFunctor.liftToModuleCatForgetIso_hom_app_apply R (.of (tensor.obj G)) F z

/-- The inverse forgetful comparison acts as the identity on each tensor product. -/
@[simp↓]
theorem linearTensorForgetIso_inv_app_app_apply (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    (z : tensorObj G F) :
    ((linearTensorForgetIso R).inv.app G).app F z = z := by
  -- Unfolding `linearTensor` aligns the stated domain with that of the associator.
  simp only [linearTensorForgetIso, linearTensor, ObjectProperty.liftCompιIso, Iso.trans_inv,
    NatTrans.comp_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Iso.refl_inv, NatTrans.id_app, Category.comp_id]
  rw [← Iso.app_inv, AdditiveFunctor.liftToModuleCatFunctorForgetIso_app]
  exact AdditiveFunctor.liftToModuleCatForgetIso_inv_app_apply R (.of (tensor.obj G)) F z

/-- For a fixed left module, a map of right modules acts on elements of the tensor product as
the additive tensor map: this is the generic lift's component equation at that map. -/
@[simp↓]
theorem linearTensor_flip_map_hom_apply (F : ModCat.{w} C) {G G' : ModCat.{w} Cᵒᵖ}
    (α : G ⟶ G') (z : ((linearTensor R).flip.obj F).obj G) :
    (((linearTensor R).flip.obj F).map α).hom z = (tensor.map α).app F z :=
  AdditiveFunctor.liftToModuleCatFunctor_map_app_apply R
    (((additiveFunctor (ModCat.{w} C) AddCommGrpCat.{w}).lift tensor
      (fun G ↦ (additiveFunctor_iff (tensor.obj G)).2 inferInstance)).map α) F z

/-- For a fixed right module, a map of left modules acts on elements of the tensor product as
the additive tensor map. -/
@[simp↓]
theorem linearTensor_obj_map_hom_apply (G : ModCat.{w} Cᵒᵖ) {F F' : ModCat.{w} C}
    (f : F ⟶ F') (z : ((linearTensor R).obj G).obj F) :
    (((linearTensor R).obj G).map f).hom z = (tensor.obj G).map f z := by
  have h := ConcreteCategory.congr_hom (((linearTensorForgetIso R).hom.app G).naturality f) z
  have hl : ((linearTensorForgetIso R).hom.app G).app F' (((linearTensor R).obj G).map f z) =
      (((linearTensor R).obj G).map f).hom z :=
    linearTensorForgetIso_hom_app_app_apply R G F' _
  have hr : (tensor.obj G).map f (((linearTensorForgetIso R).hom.app G).app F z) =
      (tensor.obj G).map f z :=
    congrArg ((tensor.obj G).map f) (linearTensorForgetIso_hom_app_app_apply R G F z)
  exact hl.symm.trans (h.trans hr)

/-- On a pure tensor, `(linearTensor R).obj G` maps a morphism of left modules on the second
factor. -/
@[simp]
theorem linearTensor_obj_map_tmul (G : ModCat.{w} Cᵒᵖ) {F F' : ModCat.{w} C}
    (f : F ⟶ F') (X : C) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    ((linearTensor R).obj G).map f (tmul X x y) = tmul X x (f.hom.app (op X) y) :=
  (linearTensor_obj_map_hom_apply R G f (tmul X x y)).trans (tensor_obj_map_tmul G f X x y)

/-- A tensor map is monic on the underlying abelian groups exactly when it is monic
on the scalar-linear tensor products. -/
theorem mono_tensor_map_iff_mono_linearTensor_map
    {F : ModCat.{w} C} {G G' : ModCat.{w} Cᵒᵖ} (i : G ⟶ G') :
    Mono ((tensor.map i).app F) ↔ Mono (((linearTensor R).flip.obj F).map i) := by
  rw [AddCommGrpCat.mono_iff_injective, ModuleCat.mono_iff_injective]
  have hmap (z : ((linearTensor R).flip.obj F).obj G) :
      ((linearTensor R).flip.obj F).map i z = (tensor.map i).app F z :=
    linearTensor_flip_map_hom_apply R F i z
  constructor
  · intro h x y hxy
    exact h ((hmap x).symm.trans (hxy.trans (hmap y)))
  · intro h x y hxy
    exact h ((hmap x).trans (hxy.trans (hmap y).symm))

/-- For a fixed left module, the flipped scalar-linear tensor functor is additive in the right
module. -/
instance (F : ModCat.{w} C) : ((linearTensor R).flip.obj F).Additive where
  map_add {G G' α β} := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    simp only [ModuleCat.hom_add, LinearMap.add_apply, linearTensor_flip_map_hom_apply,
      Functor.map_add, NatTrans.app_add]
    exact AddCommGrpCat.hom_add_apply _ _ z

/-- The curried scalar-linear tensor bifunctor is additive in the right module, with addition
computed pointwise in the left module. -/
instance : (linearTensor R (C := C)).Additive where
  map_add := by
    intro G G' α β
    apply NatTrans.ext
    funext F
    exact ((linearTensor R).flip.obj F).map_add

variable {G : ModCat.{w} Cᵒᵖ} {F : ModCat.{w} C} in
/-- Linear maps out of the tensor product are determined by their values on pure tensors. -/
@[ext]
theorem linearTensor_hom_ext {M : ModuleCat.{w} R} {p q : ((linearTensor R).obj G).obj F ⟶ M}
    (h : ∀ (X : C) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)),
      p (tmul X x y) = q (tmul X x y)) : p = q :=
  (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).map_injective <|
    (cancel_epi (((linearTensorForgetIso R).inv.app G).app F)).1 <|
      tensorObj_hom_ext fun X x y ↦ by
        simp only [ConcreteCategory.comp_apply, linearTensorForgetIso_inv_app_app_apply,
          ModuleCat.forget₂_map, AddCommGrpCat.hom_ofHom]
        exact h X x y

section CommRing

variable (S : Type*) [CommRing S] [Linear S C]

/-- The tensor functor in the second variable is linear for the scalar action induced by
`C` on its modules. -/
instance (G : ModCat.{w} Cᵒᵖ) : ((linearTensor S).obj G).Linear S :=
  (inferInstance : ((AdditiveFunctor.of (tensor.obj G)).liftToModuleCat S).Linear S)

/-- The tensor functor in the first variable is linear for the scalar action induced by
`C` on its right modules. -/
instance (F : ModCat.{w} C) : ((linearTensor S).flip.obj F).Linear S :=
  (Functor.linear_iff S _).2 fun G r ↦ by
    apply ModuleCat.hom_ext
    ext z
    have h : r • 𝟙 G = smulEnd S r G := by
      simp [AdditiveFunctor.sourceLinear_smul_eq_comp_smulEnd]
    rw [linearTensor_flip_map_hom_apply, h, tensor_map_app_smulEnd,
      ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
    exact (linearTensor_smul S G F r z).symm

/-- The curried tensor bifunctor is linear for the scalar action induced by `C` on its
right modules. -/
instance : (linearTensor S (C := C)).Linear S where
  map_smul α r := by
    apply NatTrans.ext
    funext F
    exact ((linearTensor S).flip.obj F).map_smul r α

/-- The flipped curried tensor bifunctor is linear for the scalar action induced by `C` on its
left modules. -/
instance : (linearTensor S (C := C)).flip.Linear S where
  map_smul f r := by
    apply NatTrans.ext
    funext G
    exact ((linearTensor S).obj G).map_smul r f

variable {G : ModCat.{w} Cᵒᵖ} {F : ModCat.{w} C} {M : ModuleCat.{w} S}

/-- The pure-tensor pairing on each pair of module values is bilinear over the scalar ring. -/
noncomputable def linearTmulLinear (X : C) :
    G.moduleObj S (op (op X)) →ₗ[S] F.moduleObj S (op X) →ₗ[S] ((linearTensor S).obj G).obj F :=
  LinearMap.mk₂ S (tmul (G := G) (F := F) X)
    (fun x x' y ↦ add_tmul X x x' y)
    (fun r x y ↦
      (congrArg (fun x' ↦ tmul (G := G) (F := F) X x' y)
        (G.moduleObj_smul S (op (op X)) r x)).trans
        (linearTensor_smul_tmul_left S G F r X x y).symm)
    (fun x y y' ↦ tmul_add X x y y')
    (fun r x y ↦
      (congrArg (tmul (G := G) (F := F) X x) (F.moduleObj_smul S (op X) r y)).trans
        (linearTensor_smul_tmul S G F r X x y).symm)

/-- The bilinear pairing sends a pair of elements to their pure tensor. -/
@[simp]
theorem linearTmulLinear_apply (X : C) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    linearTmulLinear S X x y = tmul X x y := (rfl)

private def restrictPairing
    (b : ∀ X : C, G.moduleObj S (op (op X)) →ₗ[S] F.moduleObj S (op X) →ₗ[S] M)
    (X : C) : G.obj.obj (op (op X)) →ₗ[ℤ] F.obj.obj (op X) →ₗ[ℤ] M :=
  (LinearMap.restrictScalarsₗ ℤ S (F.moduleObj S (op X)) M ℤ).comp ((b X).restrictScalars ℤ)

omit [EssentiallySmall.{w} C] in
/-- Restricting scalars of the pairing does not change its values. -/
private theorem restrictPairing_apply
    (b : ∀ X : C, G.moduleObj S (op (op X)) →ₗ[S] F.moduleObj S (op X) →ₗ[S] M)
    (X : C) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    restrictPairing S b X x y = b X x y :=
  -- Restricting scalars to `ℤ` keeps the underlying function of each linear map.
  (rfl)

/-- A balanced family of bilinear maps on the module values induces a linear map from the
tensor product. -/
noncomputable def linearTensorDesc
    (b : ∀ X : C, G.moduleObj S (op (op X)) →ₗ[S] F.moduleObj S (op X) →ₗ[S] M)
    (hb : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op Y)),
      b Y (G.obj.map f.op.op x) y = b X x (F.obj.map f.op y)) :
    ((linearTensor S).obj G).obj F ⟶ M :=
  let f := tensorDesc (A := (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}).obj M)
    (restrictPairing S b) (fun _ _ g x y ↦ hb g x y)
  ModuleCat.ofHom (X := ↑(((linearTensor S).obj G).obj F)) (Y := ↑M)
    { f.hom with
      map_smul' := fun r z ↦ by
        let targetSmul := AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom M r)
        have he := tensorDesc_tmul (A := (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}).obj M)
          (restrictPairing S b) (fun _ _ g x y ↦ hb g x y)
        have h : (tensor.obj G).map (smulEnd S r F) ≫ f = f ≫ targetSmul := by
          apply tensorObj_hom_ext
          intro X x y
          simp only [ConcreteCategory.comp_apply, tensor_obj_map_tmul,
            AdditiveFunctor.smulEnd_hom_app]
          calc
            _ = b X x (F.obj.map (r • 𝟙 (op X)) y) :=
              (he X x _).trans (restrictPairing_apply S b X x _)
            _ = r • b X x y := (congrArg (b X x) (F.moduleObj_smul S (op X) r y).symm).trans
              ((b X x).map_smul r y)
            _ = _ := congrArg (r • ·) ((he X x y).trans (restrictPairing_apply S b X x y)).symm
        exact (congrArg f.hom (linearTensor_smul S G F r z)).trans
          (ConcreteCategory.congr_hom h z) }

/-- The linear map induced by a balanced family evaluates on each pure tensor as that family. -/
@[simp]
theorem linearTensorDesc_tmul
    (b : ∀ X : C, G.moduleObj S (op (op X)) →ₗ[S] F.moduleObj S (op X) →ₗ[S] M)
    (hb : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op Y)),
      b Y (G.obj.map f.op.op x) y = b X x (F.obj.map f.op y))
    (X : C) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    linearTensorDesc S b hb (tmul X x y) = b X x y :=
  (tensorDesc_tmul (A := (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}).obj M)
    (restrictPairing S b) (fun _ _ g x y ↦ hb g x y) X x y).trans (restrictPairing_apply S b X x y)

end CommRing

end TauCeti.ModCat
