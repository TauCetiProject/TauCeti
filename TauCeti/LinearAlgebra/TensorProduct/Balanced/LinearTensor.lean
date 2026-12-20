/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Linear
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Functor

/-!
# The balanced tensor product as an `R`-linear coend tensor product

Let `A` be an algebra over a commutative ring `R` and `C` an `R`-linear category. Suppose that
right and left `A`-modules are sent to modules over `C` by functors `L` and `E`, and that the
underlying abelian group of the balanced tensor product `M ⊗_A N` is identified with the coend
tensor product of `L M` and `E N`, naturally in both modules. If `E` sends the action of `r : R`
through `algebraMap R A` (`TauCeti.BalancedTensorProduct.moduleLeftSMul`) to the scalar
endomorphism `AdditiveFunctor.smulEnd R r`, then the identification is `R`-linear, so the balanced
tensor product bifunctor valued in `R`-modules is the `R`-linear coend tensor product bifunctor
`ModCat.linearTensor R` (`TauCeti.BalancedTensorProduct.functorLinearIsoOfForgetIso`).

This is the common step of the two instances of Mitchell's comparison: modules over a ring `A`
as modules over the one-object category `SingleObj Aᵐᵒᵖ`, and modules over the category algebra
of a linear category `C` with finitely many objects as modules over `C`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §6, pp. 26–27 (the
  tensor product of functors) and §11, pp. 50–52 (modules and tensor products over a category
  linear over a commutative ring).
-/

public section

open CategoryTheory

universe v v' u u' t

namespace TauCeti.BalancedTensorProduct

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A]

/-- The action of `r : R` on a left `A`-module `N` through `algebraMap R A`, as an endomorphism
of `N` in `ModuleCat A`. It is `A`-linear because `algebraMap R A r` is central in `A`. -/
def moduleLeftSMul (N : ModuleCat.{v} A) (r : R) : N ⟶ N :=
  ModuleCat.ofHom
    { toFun n := algebraMap R A r • n
      map_add' := smul_add _
      map_smul' a n := by rw [RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] }

@[simp]
theorem moduleLeftSMul_apply (N : ModuleCat.{v} A) (r : R) (n : N) :
    moduleLeftSMul R N r n = algebraMap R A r • n :=
  (rfl)

/-- The balanced tensor product with a right module sends the action of `r` on the left module to
the action of `r` on the tensor product. -/
theorem functor_obj_map_moduleLeftSMul_apply (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    (r : R) (z : ((functor R A).obj M).obj N) :
    ((functor R A).obj M).map (moduleLeftSMul R N r) z = r • z := by
  let := moduleRight R M
  let := moduleLeft R N
  have h : tensorHom R (𝟙 M) (moduleLeftSMul R N r) = r • 𝟙 (tensorObj R M N) := by
    refine tensorObj_hom_ext R fun m n ↦ ?_
    rw [tensorHom_tmul, moduleLeftSMul_apply, ← moduleLeft_smul, tmul_smul,
      ModuleCat.id_apply]
    -- Read the application of the morphism `r • 𝟙` as that of its underlying linear map.
    change _ = (r • 𝟙 (tensorObj R M N)).hom (tmul R A m n)
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
  exact ConcreteCategory.congr_hom h z

section LinearIso

variable {C : Type u'} [Category.{v'} C] [Preadditive C] [EssentiallySmall.{v} C] [Linear R C]
  {L : ModuleCat.{v} Aᵐᵒᵖ ⥤ ModCat.{v} Cᵒᵖ} {E : ModuleCat.{v} A ⥤ ModCat.{v} C}
  (e : functor.{v} R A ⋙
      (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
    L ⋙ ModCat.tensor ⋙ (Functor.whiskeringLeft _ _ _).obj E)
  (hE : ∀ (N : ModuleCat.{v} A) (r : R),
    E.map (moduleLeftSMul R N r) = AdditiveFunctor.smulEnd R r (E.obj N))

include hE in
/-- The comparison from the coend tensor product to the balanced tensor product commutes with the
actions of `R`: on the coend side `r` acts through the scalar endomorphism of `E N`, which is the
image of the action of `r` on `N`. -/
private theorem forgetIso_inv_app_app_smul (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    (r : R) (y : ((ModCat.linearTensor R).obj (L.obj M)).obj (E.obj N)) :
    (e.inv.app M).app N (r • y) =
      HSMul.hSMul (β := ((functor R A).obj M).obj N) r ((e.inv.app M).app N y) := by
  rw [ModCat.linearTensor_smul, ← hE]
  exact (ConcreteCategory.congr_hom ((e.inv.app M).naturality (moduleLeftSMul R N r)) y).trans
    (functor_obj_map_moduleLeftSMul_apply R M N r _)

/-- The comparison `e` from the coend side, at a fixed right module, as a natural isomorphism of
abelian-group functors whose source is the `R`-linear coend tensor product. -/
private noncomputable abbrev forgetIsoInvApp (M : ModuleCat.{v} Aᵐᵒᵖ) :
    Functor.moduleCoeff (E ⋙ (ModCat.linearTensor R).obj (L.obj M)) ≅
      Functor.moduleCoeff ((functor R A).obj M) :=
  Functor.isoWhiskerLeft E ((ModCat.linearTensorForgetIso R).app _) ≪≫ (e.app M).symm

private theorem forgetIsoInvApp_hom_app_apply (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    (y : ((ModCat.linearTensor R).obj (L.obj M)).obj (E.obj N)) :
    (forgetIsoInvApp R e M).hom.app N y = (e.inv.app M).app N y :=
  congrArg ((e.inv.app M).app N) (ModCat.linearTensorForgetIso_hom_app_app_apply R _ _ y)

private theorem forgetIsoInvApp_inv_app_apply (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    (z : ((functor R A).obj M).obj N) :
    (forgetIsoInvApp R e M).inv.app N z = (e.hom.app M).app N z :=
  ModCat.linearTensorForgetIso_inv_app_app_apply R _ _ _

/-- **The balanced tensor product is the `R`-linear coend tensor product.** An identification `e`
of the abelian-group-valued balanced tensor product bifunctor with the coend tensor product
bifunctor along `L` and `E` is `R`-linear as soon as `E` sends the action of `r : R` on a left
module to the scalar endomorphism `AdditiveFunctor.smulEnd R r`, so it lifts to an identification
of the balanced tensor product bifunctor, valued in `R`-modules, with the `R`-linear coend tensor
product bifunctor `ModCat.linearTensor R`. Its underlying maps are those of `e`
(`functorLinearIsoOfForgetIso_hom_app_app_apply`). -/
noncomputable def functorLinearIsoOfForgetIso :
    functor.{v} R A ≅ L ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj E :=
  NatIso.ofComponents
    (fun M ↦ (Functor.isoOfModuleCoeffIso (forgetIsoInvApp R e M) fun N r y ↦
      (forgetIsoInvApp_hom_app_apply R e M N (r • y)).trans
        ((forgetIso_inv_app_app_smul R e hE M N r y).trans
          (congrArg _ (forgetIsoInvApp_hom_app_apply R e M N y).symm))).symm)
    fun f ↦ by
      ext N z
      simp only [NatTrans.comp_app, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
        Functor.isoOfModuleCoeffIso_inv_app_apply]
      -- Both sides are the two sides of the naturality square of `e` at `f`.
      exact (forgetIsoInvApp_inv_app_apply R e _ N _).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.naturality f) N) z).trans
          ((ModCat.linearTensor_flip_map_hom_apply R _ _ _).symm.trans
            (congrArg _ (forgetIsoInvApp_inv_app_apply R e _ N z).symm)))

/-- The `R`-linear comparison `functorLinearIsoOfForgetIso` has the same underlying maps as `e`. -/
theorem functorLinearIsoOfForgetIso_hom_app_app_apply (M : ModuleCat.{v} Aᵐᵒᵖ)
    (N : ModuleCat.{v} A) (z : ((functor R A).obj M).obj N) :
    ((functorLinearIsoOfForgetIso R e hE).hom.app M).app N z = (e.hom.app M).app N z :=
  (Functor.isoOfModuleCoeffIso_inv_app_apply (forgetIsoInvApp R e M) _ N z).trans
    (forgetIsoInvApp_inv_app_apply R e M N z)

/-- The inverse of the `R`-linear comparison `functorLinearIsoOfForgetIso` has the same underlying
maps as the inverse of `e`. -/
theorem functorLinearIsoOfForgetIso_inv_app_app_apply (M : ModuleCat.{v} Aᵐᵒᵖ)
    (N : ModuleCat.{v} A) (y : ((ModCat.linearTensor R).obj (L.obj M)).obj (E.obj N)) :
    ((functorLinearIsoOfForgetIso R e hE).inv.app M).app N y = (e.inv.app M).app N y :=
  (Functor.isoOfModuleCoeffIso_hom_app_apply (forgetIsoInvApp R e M) _ N y).trans
    (forgetIsoInvApp_hom_app_apply R e M N y)

end LinearIso

end TauCeti.BalancedTensorProduct
