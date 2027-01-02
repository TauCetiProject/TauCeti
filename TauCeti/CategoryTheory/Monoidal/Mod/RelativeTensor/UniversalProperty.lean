/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
import all TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
import all TauCeti.CategoryTheory.Monoidal.Bimod

/-!
# Balanced morphisms out of a right-module relative tensor product

Morphisms of right `B`-modules out of `M ⊗_A V` correspond to `A`-balanced
morphisms of right `B`-modules out of `M ⊗ V`. This is the right-module form of
`Bimod.tensorBimodHomEquiv`, natural in the module, bimodule and target.

The coequalizer and tensor-colimit-preservation hypotheses are those of the
landed relative tensor product. No closed, braided, rigid or abelian structure is used.
The regular bimodule recovers the action of `A` on `M`.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS 2015,
  Definition 7.8.5 and Exercise 7.8.8, pp.142–143; Proposition 7.11.1 and (7.33), p.154.
  The balanced factorization supplies the ring-theoretic step delegated by that proof.

This contribution was aided by Muse Spark, Codex, and Claude.
-/

public section
universe v u
open CategoryTheory MonoidalCategory MonoidalOpposite Limits MonObj
open scoped MonoidalLeftAction
namespace Bimod
attribute [local instance] Mod.rightModLeftAction
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- A right `B`-module morphism out of `M ⊗ V` identifying the two actions of `A`. -/
@[ext]
structure RightModBalancedHom (V : Bimod A B) (M : Mod Cᴹᵒᵖ (mop A.X))
    (N : Mod Cᴹᵒᵖ (mop B.X)) where
  /-- The morphism is linear for the right action of `B`. -/
  hom : unmop M.X ⊙ₗ (toRightMod A B).obj V ⟶ N
  /-- The right action of `A` on `M` agrees with the left action of `A` on `V`. -/
  balanced : γ[mop A.X, M.X].unmop ▷ V.X ≫ hom.hom.unmop =
    (α_ (unmop M.X) A.X V.X).hom ≫ unmop M.X ◁ V.actLeft ≫ hom.hom.unmop

attribute [reassoc] RightModBalancedHom.balanced

namespace RightModBalancedHom
variable {V V' : Bimod A B} {M M' : Mod Cᴹᵒᵖ (mop A.X)}
  {N N' : Mod Cᴹᵒᵖ (mop B.X)}

/-- Interpret a balanced module morphism as a balanced bimodule morphism over the trivial monoid. -/
def toBimodBalancedHom (f : RightModBalancedHom V M N) :
    BalancedHom ((ofRightMod A).obj M) V ((ofRightMod B).obj N) where
  hom := f.hom.hom.unmop
  balanced := f.balanced
  left_act_hom := by
    monoidal
  right_act_hom := by
    simpa only [toRightMod_smul, Quiver.Hom.unmop_mop, ofRightMod_obj_actRight] using
      Mod.rightModLeftAction_smul_comp_hom_unmop f.hom

/-- Postcompose with a morphism of right `B`-modules. -/
def comp (f : RightModBalancedHom V M N) (g : N ⟶ N') : RightModBalancedHom V M N' where
  hom := f.hom ≫ g
  balanced := by
    simpa only [Mod.comp_hom', unmop_comp, BalancedHom.comp_hom,
      toBimodBalancedHom] using
      (f.toBimodBalancedHom.comp ((ofRightMod B).map g)).balanced

/-- Postcomposition acts by ordinary composition on the underlying module morphism. -/
@[simp]
theorem comp_hom (f : RightModBalancedHom V M N) (g : N ⟶ N') :
    (f.comp g).hom = f.hom ≫ g := by rfl

/-- Precompose in the right `A`-module variable. -/
def precompLeft (a : M' ⟶ M) (f : RightModBalancedHom V M N) :
    RightModBalancedHom V M' N where
  hom := a.hom.unmop ⊵ₗ (toRightMod A B).obj V ≫ f.hom
  balanced := by
    simpa only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
      ofRightMod_map_hom, BalancedHom.precompLeft_hom, toBimodBalancedHom] using
      (f.toBimodBalancedHom.precompLeft ((ofRightMod A).map a)).balanced

/-- Precomposition in the first variable uses the action's left morphism. -/
@[simp]
theorem precompLeft_hom (a : M' ⟶ M) (f : RightModBalancedHom V M N) :
    (f.precompLeft a).hom = a.hom.unmop ⊵ₗ (toRightMod A B).obj V ≫ f.hom := by rfl

/-- Precompose in the bimodule variable. -/
def precompRight (b : V' ⟶ V) (f : RightModBalancedHom V M N) :
    RightModBalancedHom V' M N where
  hom := unmop M.X ⊴ₗ (toRightMod A B).map b ≫ f.hom
  balanced := by
    simpa only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomRight_hom,
      Mod.Hom.mk'_hom, Quiver.Hom.unmop_mop, BalancedHom.precompRight_hom,
      toBimodBalancedHom] using
      (f.toBimodBalancedHom.precompRight b).balanced

/-- Precomposition in the second variable uses the action's right morphism. -/
@[simp]
theorem precompRight_hom (b : V' ⟶ V) (f : RightModBalancedHom V M N) :
    (f.precompRight b).hom = unmop M.X ⊴ₗ (toRightMod A B).map b ≫ f.hom := by rfl

end RightModBalancedHom

private theorem regular_action_hom_unmop (M : Mod Cᴹᵒᵖ (mop A.X)) :
    ((unmop M.X ⊴ₗ (toRightModRegularIso A).hom ≫ Mod.rightModSmulHom M) :
      unmop M.X ⊙ₗ (toRightMod A A).obj (regular A) ⟶ M).hom.unmop =
        γ[mop A.X, M.X].unmop := by
  simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomRight_hom,
    toRightModRegularIso_hom_hom, Mod.rightModSmulHom_hom_unmop]
  change (unmop M.X ◁ 𝟙 A.X) ≫ γ[mop A.X, M.X].unmop = _
  simp only [whiskerLeft_id, Category.id_comp]

section Descent
variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {V V' : Bimod A B} {M M' : Mod Cᴹᵒᵖ (mop A.X)} {N N' : Mod Cᴹᵒᵖ (mop B.X)}

/-- Descend a balanced morphism to a genuine morphism of right `B`-modules. -/
noncomputable def rightModTensorDescHom (f : RightModBalancedHom V M N) :
    (rightModTensor V).obj M ⟶ N := by
  let d := rightModTensorDesc V f.hom.hom.unmop f.balanced
  have hd : γ[mop B.X, ((rightModTensor V).obj M).X].unmop ≫ d =
      d ▷ B.X ≫ γ[mop B.X, N.X].unmop := by
    rw [← cancel_epi (rightModTensorπ V M ▷ B.X),
      rightModTensorπ_whiskerRight_smul_assoc]
    dsimp only [d]
    rw [rightModTensorπ_rightModTensorDesc,
      ← comp_whiskerRight_assoc, rightModTensorπ_rightModTensorDesc]
    exact f.toBimodBalancedHom.right_act_hom
  exact Mod.Hom.mk' d.mop (Quiver.Hom.unmop_inj hd)

/-- The descended module morphism has the landed object-level descent as underlying map. -/
@[simp]
theorem rightModTensorDescHom_hom_unmop (f : RightModBalancedHom V M N) :
    (rightModTensorDescHom f).hom.unmop = rightModTensorDesc V f.hom.hom.unmop f.balanced := by rfl

/-- Descent restricts to the given module morphism along the quotient map. -/
@[reassoc (attr := simp)]
theorem rightModTensorπHom_rightModTensorDescHom (f : RightModBalancedHom V M N) :
    rightModTensorπHom V M ≫ rightModTensorDescHom f = f.hom := by
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  simpa only [Mod.comp_hom', unmop_comp, rightModTensorπHom_hom_unmop,
    rightModTensorDescHom_hom_unmop] using
    rightModTensorπ_rightModTensorDesc V f.hom.hom.unmop f.balanced

/-- The balanced universal property of the right-module relative tensor product. -/
noncomputable def rightModTensorBalancedHomEquiv :
    ((rightModTensor V).obj M ⟶ N) ≃ RightModBalancedHom V M N where
  toFun g :=
    { hom := rightModTensorπHom V M ≫ g
      balanced := by
        simpa only [Mod.comp_hom', unmop_comp, rightModTensorπHom_hom_unmop] using
          rightModTensorπ_condition_assoc V M g.hom.unmop }
  invFun := rightModTensorDescHom
  left_inv g := rightModTensorπHom_hom_ext V (rightModTensorπHom_rightModTensorDescHom _)
  right_inv f := RightModBalancedHom.ext (rightModTensorπHom_rightModTensorDescHom f)

/-- The forward correspondence is precomposition with the quotient morphism. -/
@[simp]
theorem rightModTensorBalancedHomEquiv_apply_hom (g : (rightModTensor V).obj M ⟶ N) :
    (rightModTensorBalancedHomEquiv g).hom = rightModTensorπHom V M ≫ g := by rfl

/-- The inverse correspondence is the descended module morphism. -/
@[simp]
theorem rightModTensorBalancedHomEquiv_symm_apply (f : RightModBalancedHom V M N) :
    rightModTensorBalancedHomEquiv.symm f = rightModTensorDescHom f := by rfl

/-- The correspondence is natural in the target right module. -/
@[simp]
theorem rightModTensorBalancedHomEquiv_comp (g : (rightModTensor V).obj M ⟶ N) (h : N ⟶ N') :
    rightModTensorBalancedHomEquiv (g ≫ h) = (rightModTensorBalancedHomEquiv g).comp h :=
  RightModBalancedHom.ext (Category.assoc _ _ _).symm

/-- The correspondence is natural in the right module being tensored. -/
theorem rightModTensorBalancedHomEquiv_map_comp (a : M' ⟶ M)
    (g : (rightModTensor V).obj M ⟶ N) :
    rightModTensorBalancedHomEquiv ((rightModTensor V).map a ≫ g) =
      (rightModTensorBalancedHomEquiv g).precompLeft a := by
  apply RightModBalancedHom.ext
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  simpa only [rightModTensorBalancedHomEquiv_apply_hom, RightModBalancedHom.precompLeft_hom,
    Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
    rightModTensorπHom_hom_unmop] using
    rightModTensorπ_map_hom_assoc V a g.hom.unmop

/-- The correspondence is natural in the bimodule being tensored. -/
theorem rightModTensorBalancedHomEquiv_tensorMap_comp (b : V' ⟶ V)
    (g : (rightModTensor V).obj M ⟶ N) :
    rightModTensorBalancedHomEquiv ((rightModTensorMap b).app M ≫ g) =
      (rightModTensorBalancedHomEquiv g).precompRight b := by
  apply RightModBalancedHom.ext
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  simpa only [rightModTensorBalancedHomEquiv_apply_hom, RightModBalancedHom.precompRight_hom,
    Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomRight_hom,
    Mod.Hom.mk'_hom, Quiver.Hom.unmop_mop, rightModTensorπHom_hom_unmop] using
    rightModTensorπ_rightModTensorMap_app_hom_assoc b M g.hom.unmop

/-- The quotient map as a balanced module morphism. -/
noncomputable def RightModBalancedHom.quotient (V : Bimod A B) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    RightModBalancedHom V M ((rightModTensor V).obj M) where
  hom := rightModTensorπHom V M
  balanced := by
    simpa only [rightModTensorπHom_hom_unmop] using rightModTensorπ_condition V M

/-- The quotient balanced morphism corresponds to the identity of the tensor product. -/
@[simp]
theorem rightModTensorBalancedHomEquiv_id :
    rightModTensorBalancedHomEquiv (𝟙 ((rightModTensor V).obj M)) =
      RightModBalancedHom.quotient V M :=
  RightModBalancedHom.ext (Category.comp_id _)

/-- The tensor object is the right module underlying the transported bimodule tensor. -/
theorem rightModTensor_obj_toRightMod :
    (rightModTensor V).obj M =
      (toRightMod (Mon.mk (𝟙_ C)) B).obj (((ofRightMod A).obj M).tensorBimod V) := by
  rfl

/-- Transporting through one-sided modules agrees with the landed bimodule correspondence. -/
theorem rightModTensorBalancedHomEquiv_toBimod (g : (rightModTensor V).obj M ⟶ N) :
    (rightModTensorBalancedHomEquiv g).toBimodBalancedHom =
      tensorBimodHomEquiv ((rightModEquivalence B).unitIso.hom.app
        (((ofRightMod A).obj M).tensorBimod V) ≫
          (ofRightMod B).map (eqToHom rightModTensor_obj_toRightMod.symm ≫ g)) := by
  apply BalancedHom.ext
  dsimp [rightModTensorFunctor] at g ⊢
  change rightModTensorπ V M ≫ g.hom.unmop =
    tensorπ ((ofRightMod A).obj M) V ≫ (𝟙 _ ≫ (𝟙 _ ≫ g.hom.unmop))
  change tensorπ ((ofRightMod A).obj M) V ≫ g.hom.unmop = _
  calc
    _ = ((tensorπ ((ofRightMod A).obj M) V ≫ 𝟙 _) ≫ 𝟙 _) ≫ g.hom.unmop :=
      congrArg (fun h ↦ h ≫ g.hom.unmop)
        ((Category.comp_id (tensorπ ((ofRightMod A).obj M) V ≫ 𝟙 _)).trans
          (Category.comp_id (tensorπ ((ofRightMod A).obj M) V))).symm
    _ = _ := (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- The right action on a module is balanced for tensoring with the regular bimodule. -/
def RightModBalancedHom.regularAction (M : Mod Cᴹᵒᵖ (mop A.X)) :
    RightModBalancedHom (regular A) M M where
  hom := unmop M.X ⊴ₗ (toRightModRegularIso A).hom ≫ Mod.rightModSmulHom M
  balanced := by
    rw [regular_action_hom_unmop]
    exact (Iso.inv_comp_eq (α_ (unmop M.X) A.X A.X)).1
      (((ofRightMod A).obj M).right_assoc.symm)

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The regular balanced morphism has the actual module action as underlying map. -/
@[simp]
theorem RightModBalancedHom.regularAction_hom_unmop (M : Mod Cᴹᵒᵖ (mop A.X)) :
    (RightModBalancedHom.regularAction M).hom.hom.unmop = γ[mop A.X, M.X].unmop := by
  exact regular_action_hom_unmop M

/-- Tensoring with the regular bimodule corresponds to its action on the module. -/
@[simp]
theorem rightModTensorBalancedHomEquiv_regular :
    rightModTensorBalancedHomEquiv (N := M) ((rightModTensorRegularIso A).hom.app M) =
      RightModBalancedHom.regularAction M := by
  apply RightModBalancedHom.ext
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  simpa only [rightModTensorBalancedHomEquiv_apply_hom,
    RightModBalancedHom.regularAction_hom_unmop, Mod.comp_hom', unmop_comp,
    rightModTensorπHom_hom_unmop] using
    rightModTensorπ_rightModTensorRegularIso_hom_app_hom M

end Descent
end Bimod
