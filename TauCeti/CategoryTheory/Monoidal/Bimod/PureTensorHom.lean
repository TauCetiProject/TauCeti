/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark and Codex -/

public import TauCeti.CategoryTheory.Monoidal.Bimod
public import TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment
public import TauCeti.CategoryTheory.Monoidal.Mod.OneSided
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorIso
public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Opposite.Rigid

/-!
# Pure tensors of left and right modules

The relative tensor product over the tensor unit of a left module and a right module
has the ordinary tensor product as its carrier. The outer actions use the left and
right modules' original actions.

With the two action adjunctions, morphisms between pure bimodules are maps from the
tensor unit to the tensor of the left and right internal Homs, in that order. The
inverse uses the two evaluation maps. This is the pure-tensor calculation in
Douglas–Schommer-Pries–Snyder, The balanced tensor product of module categories,
Theorem 3.3(3).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalOpposite MonoidalLeftAction
open scoped MonoidalLeftAction

namespace Bimod

variable {C : Type*} [Category C] [MonoidalCategory C] {A B : Mon C}

private theorem pureTensor_condition (X : Mod C A.X) (Y : Mod Cᴹᵒᵖ (mop B.X)) :
    ((ofLeftMod A).obj X).actRight ▷ ((ofRightMod B).obj Y).X =
      (α_ X.X (𝟙_ C) Y.X.unmop).hom ≫ X.X ◁ ((ofRightMod B).obj Y).actLeft :=
  (triangle X.X Y.X.unmop).symm

private theorem transpose_eval {M : Type*} [Category M] [MonoidalLeftAction C M]
    {m n : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R) {Z : C}
    (f : Z ⊙ₗ m ⟶ n) :
    adj.homEquiv _ _ f ⊵ₗ m ≫ internalHomEval adj n = f := by
  have h := (adj.homEquiv Z n).symm_apply_apply f
  rw [Adjunction.homEquiv_counit] at h
  rw [internalHomEval_eq_counit_app]
  exact h

private theorem untranspose_tensor_strength {M : Type*} [Category M] [MonoidalLeftAction C M]
    {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R) {Z : C}
    (U : C) (n : M) (f : Z ⟶ U ⊗ R.obj n) :
    (adj.homEquiv Z (U ⊙ₗ n)).symm (f ≫ internalHomTensorStrength adj U n) =
      f ⊵ₗ m ≫ (αₗ U (R.obj n) m).hom ≫ U ⊴ₗ internalHomEval adj n := by
  have h := transpose_eval adj ((adj.homEquiv Z (U ⊙ₗ n)).symm
    (f ≫ internalHomTensorStrength adj U n))
  rw [Equiv.apply_symm_apply, comp_actionHomLeft, Category.assoc,
    internalHomTensorStrength_eval] at h
  exact h.symm

private theorem transpose_action {M : Type*} [Category M] [MonoidalLeftAction C M]
    {m n : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R) {Z : C}
    (U : C) (f : Z ⊙ₗ m ⟶ n) :
    adj.homEquiv _ _ ((αₗ U Z m).hom ≫ U ⊴ₗ f) =
      U ◁ adj.homEquiv _ _ f ≫ internalHomTensorStrength adj U n := by
  apply internalHom_hom_ext adj
  calc
    _ = (αₗ U Z m).hom ≫ U ⊴ₗ f := transpose_eval adj _
    _ = _ := by
      rw [comp_actionHomLeft, Category.assoc, internalHomTensorStrength_eval,
        whiskerLeft_actionHomLeft]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp]
      erw [transpose_eval adj f]

private theorem transpose_action_eq_iff {M : Type*} [Category M] [MonoidalLeftAction C M]
    {m n : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R) {U Z : C}
    (s : U ⊗ Z ⟶ Z) (t : U ⊙ₗ n ⟶ n) (f : Z ⊙ₗ m ⟶ n) :
    (s ⊵ₗ m ≫ f = (αₗ U Z m).hom ≫ U ⊴ₗ f ≫ t) ↔
      (s ≫ adj.homEquiv _ _ f =
        U ◁ adj.homEquiv _ _ f ≫ internalHomTensorStrength adj U n ≫ R.map t) := by
  let e := adj.homEquiv (U ⊗ Z) n
  have hl : e (s ⊵ₗ m ≫ f) = s ≫ adj.homEquiv _ _ f :=
    adj.homEquiv_naturality_left s f
  have hr : e ((αₗ U Z m).hom ≫ U ⊴ₗ f ≫ t) =
      U ◁ adj.homEquiv _ _ f ≫ internalHomTensorStrength adj U n ≫ R.map t := by
    calc
      _ = e (((αₗ U Z m).hom ≫ U ⊴ₗ f) ≫ t) :=
        congrArg e (Category.assoc (αₗ U Z m).hom (U ⊴ₗ f) t).symm
      _ = adj.homEquiv _ _ ((αₗ U Z m).hom ≫ U ⊴ₗ f) ≫ R.map t :=
        adj.homEquiv_naturality_right _ t
      _ = _ := by erw [transpose_action adj U f, Category.assoc]
  exact ⟨fun h ↦ hl.symm.trans ((congrArg e h).trans hr),
    fun h ↦ e.injective (hl.trans (h.trans hr.symm))⟩

section Carrier

variable [HasCoequalizers C]
  [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorLeft Z)]
  [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorRight Z)]

/-- The pure bimodule obtained by tensoring a left module and a right module over the unit. -/
noncomputable abbrev pureTensor (X : Mod C A.X) (Y : Mod Cᴹᵒᵖ (mop B.X)) : Bimod A B :=
  ((ofLeftMod A).obj X).tensorBimod ((ofRightMod B).obj Y)

variable (X : Mod C A.X) (Y : Mod Cᴹᵒᵖ (mop B.X))

/-- The quotient map for the balanced tensor over the unit identifies the ordinary tensor
product with the carrier of the pure bimodule. -/
noncomputable def pureTensorCarrierIso : X.X ⊗ Y.X.unmop ≅ (pureTensor X Y).X where
  hom := tensorπ ((ofLeftMod A).obj X) ((ofRightMod B).obj Y)
  inv := tensorDesc (𝟙 _) (by simpa only [Category.comp_id] using pureTensor_condition X Y)
  hom_inv_id := tensorπ_tensorDesc _ _
  inv_hom_id := by
    apply tensor_hom_ext
    rw [← Category.assoc, tensorπ_tensorDesc, Category.id_comp]
    exact (Category.comp_id _).symm

/-- Under the carrier comparison the left action is left-module multiplication
on the first tensor factor. -/
@[reassoc] theorem pureTensorCarrierIso_left :
    A.X ◁ (pureTensorCarrierIso X Y).hom ≫ (pureTensor X Y).actLeft =
      (α_ A.X X.X Y.X.unmop).inv ≫ X.mod.smul ▷ Y.X.unmop ≫ (pureTensorCarrierIso X Y).hom :=
  whiskerLeft_tensorπ_actLeft _ _

/-- Under the carrier comparison the right action is right-module multiplication
on the second tensor factor. -/
@[reassoc] theorem pureTensorCarrierIso_right :
    (pureTensorCarrierIso X Y).hom ▷ B.X ≫ (pureTensor X Y).actRight =
      (α_ X.X Y.X.unmop B.X).hom ≫ X.X ◁ Y.mod.smul.unmop ≫ (pureTensorCarrierIso X Y).hom :=
  tensorπ_whiskerRight_actRight _ _

variable {X Y} {X' : Mod C A.X} {Y' : Mod Cᴹᵒᵖ (mop B.X)}

/-- The morphism of pure bimodules induced by a left- and a right-module morphism. -/
noncomputable def pureTensorMap (f : X ⟶ X') (g : Y ⟶ Y') :
    pureTensor X Y ⟶ pureTensor X' Y' :=
  whiskerRight ((ofLeftMod A).map f) ((ofRightMod B).obj Y) ≫
    whiskerLeft ((ofLeftMod A).obj X') ((ofRightMod B).map g)

/-- On the ordinary tensor carriers, the pure tensor map is the tensor of the two maps. -/
@[reassoc] theorem pureTensorCarrierIso_map (f : X ⟶ X') (g : Y ⟶ Y') :
    (pureTensorCarrierIso X Y).hom ≫ (pureTensorMap f g).hom =
      (f.hom ⊗ₘ g.hom.unmop) ≫ (pureTensorCarrierIso X' Y').hom := by
  change tensorπ ((ofLeftMod A).obj X) ((ofRightMod B).obj Y) ≫
     ((whiskerRight ((ofLeftMod A).map f) ((ofRightMod B).obj Y)).hom ≫
       (whiskerLeft ((ofLeftMod A).obj X') ((ofRightMod B).map g)).hom) =
    (f.hom ⊗ₘ g.hom.unmop) ≫ tensorπ ((ofLeftMod A).obj X') ((ofRightMod B).obj Y')
  rw [tensorπ_whiskerRight_hom_assoc, tensorπ_whiskerLeft_hom,
    MonoidalCategory.tensorHom_def, Category.assoc]


end Carrier

section RightModule

attribute [local instance] Mod.rightModLeftAction

/-- A bimodule's left action is a morphism of right modules. -/
def leftActionRightMod (W : Bimod A B) :
    A.X ⊙ₗ (toRightMod A B).obj W ⟶ (toRightMod A B).obj W :=
  Mod.Hom.mk' W.actLeft.mop (by
    apply Quiver.Hom.unmop_inj
    simp only [unmop_comp, Quiver.Hom.unmop_mop,
      Mod.rightModLeftAction_actionObj_smul, toRightMod_smul, Category.assoc]
    exact W.middle_assoc.symm)

@[simp] theorem leftActionRightMod_hom_unmop (W : Bimod A B) :
    (leftActionRightMod W).hom.unmop = W.actLeft := by
  unfold leftActionRightMod
  rfl

variable {X : Mod C A.X} {Y : Mod Cᴹᵒᵖ (mop B.X)}

private theorem pureTensor_left_eq_iff (W : Bimod A B)
    (f : X.X ⊙ₗ Y ⟶ (toRightMod A B).obj W) :
    (X.mod.smul ⊵ₗ Y ≫ f =
      (αₗ A.X X.X Y).hom ≫ A.X ⊴ₗ f ≫ leftActionRightMod W) ↔
    ((α_ A.X X.X Y.X.unmop).inv ≫ X.mod.smul ▷ Y.X.unmop ≫ f.hom.unmop =
      A.X ◁ f.hom.unmop ≫ W.actLeft) := by
  constructor
  · intro h
    have h' := congrArg (fun g ↦ g.hom.unmop) h
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
      Mod.rightModLeftAction_actionHomRight_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom,
      leftActionRightMod_hom_unmop] at h'
    exact (Iso.inv_comp_eq _).2 h'
  · intro h
    ext
    apply Quiver.Hom.unmop_inj
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
      Mod.rightModLeftAction_actionHomRight_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom,
      leftActionRightMod_hom_unmop]
    exact (Iso.inv_comp_eq _).1 h

private def pureTensorBalancedRightModuleEquiv (W : Bimod A B) :
    BalancedHom ((ofLeftMod A).obj X) ((ofRightMod B).obj Y) W ≃
      { f : X.X ⊙ₗ Y ⟶ (toRightMod A B).obj W //
        X.mod.smul ⊵ₗ Y ≫ f =
          (αₗ A.X X.X Y).hom ≫ A.X ⊴ₗ f ≫ leftActionRightMod W } where
  toFun g := by
    let f : X.X ⊙ₗ Y ⟶ (toRightMod A B).obj W := Mod.Hom.mk' g.hom.mop (by
      apply Quiver.Hom.unmop_inj
      simp only [unmop_comp, Quiver.Hom.unmop_mop,
        Mod.rightModLeftAction_actionObj_smul, toRightMod_smul, Category.assoc]
      exact g.right_act_hom)
    exact ⟨f, (pureTensor_left_eq_iff W f).2 g.left_act_hom⟩
  invFun f :=
    { hom := f.val.hom.unmop
      balanced := by
        have h := congrArg (fun g ↦ g ≫ f.val.hom.unmop) (pureTensor_condition X Y)
        exact h.trans (Category.assoc _ _ _)
      left_act_hom := (pureTensor_left_eq_iff W f.val).1 f.property
      right_act_hom := Mod.rightModLeftAction_smul_comp_hom_unmop f.val }
  left_inv _ := BalancedHom.ext rfl
  right_inv _ := Subtype.ext (Mod.hom_ext _ _ rfl)

variable [HasCoequalizers C]
  [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorLeft Z)]
  [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorRight Z)]

/-- A morphism out of a pure tensor is a morphism of right modules commuting with the left
action. The carrier map of the right-module morphism is obtained by precomposing with the
quotient map from the ordinary tensor product. -/
noncomputable def pureTensorRightModuleHomEquiv (W : Bimod A B) :
    (pureTensor X Y ⟶ W) ≃
      { f : X.X ⊙ₗ Y ⟶ (toRightMod A B).obj W //
        X.mod.smul ⊵ₗ Y ≫ f =
          (αₗ A.X X.X Y).hom ≫ A.X ⊴ₗ f ≫ leftActionRightMod W } :=
  tensorBimodHomEquiv.trans (pureTensorBalancedRightModuleEquiv W)

@[simp] theorem pureTensorRightModuleHomEquiv_apply_hom_unmop (W : Bimod A B)
    (f : pureTensor X Y ⟶ W) :
    (pureTensorRightModuleHomEquiv W f).val.hom.unmop =
      (pureTensorCarrierIso X Y).hom ≫ f.hom := by
  unfold pureTensorRightModuleHomEquiv pureTensorBalancedRightModuleEquiv pureTensorCarrierIso
  exact tensorBimodHomEquiv_apply_hom f


variable (X Y)

/-- The right module underlying the pure bimodule is the native action of its first factor on
its second factor. -/
noncomputable def pureTensorRightModuleIso :
    X.X ⊙ₗ Y ≅ (toRightMod A B).obj (pureTensor X Y) :=
  Mod.mkIso ((mopFunctor C).mapIso (pureTensorCarrierIso X Y)) (by
    apply Quiver.Hom.unmop_inj
    simp only [unmop_comp, Mod.rightModLeftAction_actionObj_smul, toRightMod_smul, Category.assoc]
    exact (pureTensorCarrierIso_right X Y).symm)

@[simp] theorem pureTensorRightModuleIso_hom_hom_unmop :
    (pureTensorRightModuleIso X Y).hom.hom.unmop = (pureTensorCarrierIso X Y).hom := by
  unfold pureTensorRightModuleIso
  erw [Mod.mkIso_hom_hom]
  rfl

/-- The right-module comparison transports multiplication on the first tensor factor to
the bimodule's left action, with the action associator. -/
@[reassoc] theorem pureTensorRightModuleIso_left :
    A.X ⊴ₗ (pureTensorRightModuleIso X Y).hom ≫ leftActionRightMod (pureTensor X Y) =
      (αₗ A.X X.X Y).inv ≫ X.mod.smul ⊵ₗ Y ≫ (pureTensorRightModuleIso X Y).hom := by
  apply (Iso.eq_inv_comp _).2
  ext
  apply Quiver.Hom.unmop_inj
  simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
    Mod.rightModLeftAction_actionHomRight_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom,
    leftActionRightMod_hom_unmop, pureTensorRightModuleIso_hom_hom_unmop]
  exact (Iso.eq_inv_comp _).1 (pureTensorCarrierIso_left X Y)

variable {X Y} {R : Mod Cᴹᵒᵖ (mop B.X) ⥤ C}
  (adj : actionRight C Y ⊣ R)
  (X' : Mod C A.X) (Y' : Mod Cᴹᵒᵖ (mop B.X)) [HasRightDual X'.X]

/-- The canonical tensor strength, followed by the comparison of the pure tensor's right
module with the native action. -/
private noncomputable def pureTensorRightInternalHomIso :
    X'.X ⊗ R.obj Y' ≅ R.obj ((toRightMod A B).obj (pureTensor X' Y')) :=
  (internalHomTensorIso adj X'.X).app Y' ≪≫ R.mapIso (pureTensorRightModuleIso X' Y')

private theorem pureTensorRightInternalHomIso_hom :
    (pureTensorRightInternalHomIso adj X' Y').hom =
      internalHomTensorStrength adj X'.X Y' ≫ R.map (pureTensorRightModuleIso X' Y').hom := by
  unfold pureTensorRightInternalHomIso
  change (internalHomTensorIso adj X'.X).hom.app Y' ≫ _ = _
  have h := internalHomTensorIso_hom_app adj X'.X Y'
  exact congrArg (fun f ↦ f ≫ R.map (pureTensorRightModuleIso X' Y').hom) h

private theorem pureTensorRightInternalHomIso_left :
    ((Mod.tensorLeft X').obj (R.obj Y')).mod.smul ≫
        (pureTensorRightInternalHomIso adj X' Y').hom =
      A.X ◁ (pureTensorRightInternalHomIso adj X' Y').hom ≫
        internalHomTensorStrength adj A.X ((toRightMod A B).obj (pureTensor X' Y')) ≫
        R.map (leftActionRightMod (pureTensor X' Y')) := by
  rw [pureTensorRightInternalHomIso_hom, Mod.tensorLeft_smul, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← internalHomTensorStrength_naturality_assoc, ← Functor.map_comp,
    pureTensorRightModuleIso_left, Functor.map_comp, Functor.map_comp]
  have h := congrArg (fun f ↦ (α_ A.X X'.X (R.obj Y')).inv ≫ f)
    (internalHomTensorStrength_tensor adj A.X X'.X Y')
  simp only [Iso.inv_hom_id_assoc] at h
  rw [← reassoc_of% h, ← Functor.map_comp_assoc, Iso.hom_inv_id, R.map_id,
    Category.id_comp, internalHomTensorStrength_naturality_left_assoc]

private noncomputable def pureTensorTransposeEquiv (X : Mod C A.X) :
    { f : X.X ⊙ₗ Y ⟶ (toRightMod A B).obj (pureTensor X' Y') //
      X.mod.smul ⊵ₗ Y ≫ f =
        (αₗ A.X X.X Y).hom ≫ A.X ⊴ₗ f ≫ leftActionRightMod (pureTensor X' Y') } ≃
    { g : X.X ⟶ R.obj ((toRightMod A B).obj (pureTensor X' Y')) //
      X.mod.smul ≫ g = A.X ◁ g ≫
        internalHomTensorStrength adj A.X ((toRightMod A B).obj (pureTensor X' Y')) ≫
          R.map (leftActionRightMod (pureTensor X' Y')) } :=
  (adj.homEquiv _ _).subtypeEquiv fun f ↦
    transpose_action_eq_iff adj X.mod.smul (leftActionRightMod (pureTensor X' Y')) f

private noncomputable def pureTensorLeftModuleHomEquiv (X : Mod C A.X) :
    (X ⟶ (Mod.tensorLeft X').obj (R.obj Y')) ≃
    { g : X.X ⟶ R.obj ((toRightMod A B).obj (pureTensor X' Y')) //
      X.mod.smul ≫ g = A.X ◁ g ≫
        internalHomTensorStrength adj A.X ((toRightMod A B).obj (pureTensor X' Y')) ≫
          R.map (leftActionRightMod (pureTensor X' Y')) } := by
  let k := pureTensorRightInternalHomIso adj X' Y'
  have compat (f : X.X ⟶ X'.X ⊗ R.obj Y') :
      (X.mod.smul ≫ f = A.X ◁ f ≫ ((Mod.tensorLeft X').obj (R.obj Y')).mod.smul) ↔
        (X.mod.smul ≫ (f ≫ k.hom) = A.X ◁ (f ≫ k.hom) ≫
          internalHomTensorStrength adj A.X ((toRightMod A B).obj (pureTensor X' Y')) ≫
            R.map (leftActionRightMod (pureTensor X' Y'))) := by
    rw [← cancel_mono k.hom, Category.assoc, Category.assoc, whiskerLeft_comp,
      Category.assoc, pureTensorRightInternalHomIso_left adj X' Y']
  let e : (X.X ⟶ X'.X ⊗ R.obj Y') ≃
      (X.X ⟶ R.obj ((toRightMod A B).obj (pureTensor X' Y'))) :=
    (Iso.homCongr (Iso.refl _) k)
  refine Equiv.trans ?_ (e.subtypeEquiv
    (p := fun f ↦ X.mod.smul ≫ f = A.X ◁ f ≫ ((Mod.tensorLeft X').obj (R.obj Y')).mod.smul)
    ?_)
  · exact
      { toFun := fun f ↦ ⟨f.hom, IsModHom.smul_hom (f := f.hom)⟩
        invFun := fun f ↦ Mod.Hom.mk' f.val f.property
        left_inv := fun _ ↦ Mod.hom_ext _ _ rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  · intro f
    simpa only [e, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp] using compat f

/-- The first transposition of a pure-tensor bimodule map. It curries the right-module
map, with the left action retained via the coherent tensor strength. -/
noncomputable def pureTensorHomEquivLeftModule (X : Mod C A.X) :
    (pureTensor X Y ⟶ pureTensor X' Y') ≃
      (X ⟶ (Mod.tensorLeft X').obj (R.obj Y')) :=
  (pureTensorRightModuleHomEquiv (pureTensor X' Y')).trans
    ((pureTensorTransposeEquiv adj X' Y' X).trans
      (pureTensorLeftModuleHomEquiv adj X' Y' X).symm)

/-- The inverse of the first transposition evaluates the represented right-module Hom. -/
theorem pureTensorHomEquivLeftModule_symm_hom (X : Mod C A.X)
    (g : X ⟶ (Mod.tensorLeft X').obj (R.obj Y')) :
    (pureTensorCarrierIso X Y).hom ≫ ((pureTensorHomEquivLeftModule adj X' Y' X).symm g).hom =
      g.hom ▷ Y.X.unmop ≫ (α_ X'.X (R.obj Y') Y.X.unmop).hom ≫
        X'.X ◁ (internalHomEval adj Y').hom.unmop ≫ (pureTensorCarrierIso X' Y').hom := by
  let e := pureTensorHomEquivLeftModule adj X' Y' X
  let f := e.symm g
  let k := pureTensorRightInternalHomIso adj X' Y'
  let i := pureTensorRightModuleIso X' Y'
  let r := pureTensorRightModuleHomEquiv (X := X) (Y := Y) (pureTensor X' Y')
  have he := e.apply_symm_apply g
  change e f = g at he
  unfold e pureTensorHomEquivLeftModule at he
  change (pureTensorLeftModuleHomEquiv adj X' Y' X).symm
    (pureTensorTransposeEquiv adj X' Y' X (r f)) = g at he
  have h := (pureTensorLeftModuleHomEquiv adj X' Y' X).symm.injective
    (he.trans ((pureTensorLeftModuleHomEquiv adj X' Y' X).symm_apply_apply g).symm)
  have h' : adj.homEquiv _ _ (r f).val = g.hom ≫ k.hom := by
    have hh := congrArg Subtype.val h
    unfold pureTensorTransposeEquiv pureTensorLeftModuleHomEquiv at hh
    change adj.homEquiv _ _ (r f).val = (Iso.homCongr (Iso.refl _) k) g.hom at hh
    simpa only [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp] using hh
  have h'' : (r f).val = (adj.homEquiv _ _).symm (g.hom ≫ k.hom) :=
    (((adj.homEquiv _ _).symm_apply_eq).2 h'.symm).symm
  have heval : (r f).val =
      (g.hom ⊵ₗ Y ≫ (αₗ X'.X (R.obj Y') Y).hom ≫ X'.X ⊴ₗ internalHomEval adj Y') ≫ i.hom := by
    rw [h'']
    change (adj.homEquiv _ _).symm (g.hom ≫ (pureTensorRightInternalHomIso adj X' Y').hom) = _
    rw [pureTensorRightInternalHomIso_hom, ← Category.assoc,
      Adjunction.homEquiv_naturality_right_symm, untranspose_tensor_strength]
    rfl
  have hh := congrArg (fun u ↦ u.hom.unmop) heval
  change (r f).val.hom.unmop = _ at hh
  rw [show (r f).val.hom.unmop = (pureTensorCarrierIso X Y).hom ≫ f.hom from
    pureTensorRightModuleHomEquiv_apply_hom_unmop (pureTensor X' Y') f] at hh
  simp only [Mod.comp_hom', unmop_comp,
    Mod.rightModLeftAction_actionHomLeft_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom,
    Mod.rightModLeftAction_actionHomRight_hom, i, pureTensorRightModuleIso_hom_hom_unmop,
    Category.assoc] at hh
  exact hh

end RightModule


private def pairEvaluationInput (X Y H K : C) (z : (𝟙_ C) ⟶ H ⊗ K) :
    X ⊗ Y ⟶ (X ⊗ H) ⊗ (K ⊗ Y) :=
  ((ρ_ X).inv ≫ X ◁ z ≫ (α_ X H K).inv) ▷ Y ≫ (α_ (X ⊗ H) K Y).hom

private theorem pairEvaluationInput_comp {X Y H K H' K' : C}
    (z : (𝟙_ C) ⟶ H ⊗ K) (a : H ⟶ H') (b : K ⟶ K') :
    pairEvaluationInput X Y H' K' (z ≫ (a ⊗ₘ b)) =
      pairEvaluationInput X Y H K z ≫ ((X ◁ a) ⊗ₘ (b ▷ Y)) := by
  unfold pairEvaluationInput
  simp only [whiskerLeft_comp, comp_whiskerRight, MonoidalCategory.tensorHom_def, Category.assoc]
  monoidal

@[reassoc] private theorem pairEvaluationInput_precomp {X Y X₀ Y₀ H K : C}
    (z : (𝟙_ C) ⟶ H ⊗ K) (a : X₀ ⟶ X) (b : Y₀ ⟶ Y) :
    pairEvaluationInput X₀ Y₀ H K z ≫ ((a ▷ H) ⊗ₘ (K ◁ b)) =
      (a ⊗ₘ b) ≫ pairEvaluationInput X Y H K z := by
  let l (Z : C) := (ρ_ Z).inv ≫ Z ◁ z ≫ (α_ Z H K).inv
  have hl : l X₀ ≫ (a ▷ H) ▷ K = a ≫ l X := by
    dsimp only [l]
    rw [Category.assoc, Category.assoc, ← associator_inv_naturality_left,
      whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  have ha := MonoidalCategory.associator_naturality (a ▷ H) (𝟙 K) b
  simp only [tensorHom_id, id_tensorHom] at ha
  unfold pairEvaluationInput
  rw [Category.assoc]
  change (l X₀ ▷ Y₀) ≫ _ ≫ _ = (a ⊗ₘ b) ≫ (l X ▷ Y) ≫ _
  rw [← ha, ← MonoidalCategory.tensorHom_id (l X₀), ← MonoidalCategory.tensorHom_id (l X),
    MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, hl]


section Ordered

attribute [local instance] Mod.rightModLeftAction Mod.tensorRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {X X' : Mod C A.X} {Y Y' : Mod Cᴹᵒᵖ (mop B.X)}
  {L : Mod C A.X ⥤ C} {R : Mod Cᴹᵒᵖ (mop B.X) ⥤ C}
  (adjA : Mod.tensorLeft X ⊣ L) (adjB : actionRight C Y ⊣ R)

private def leftModuleOppositeAdjunction :
    actionRight Cᴹᵒᵖ X ⊣ L ⋙ mopFunctor C :=
  (unmopEquiv C).toAdjunction.comp adjA

private noncomputable def leftModuleUnitHomEquiv (K : C) [HasLeftDual K] :
    (X ⟶ (Mod.tensorLeft X').obj K) ≃ ((𝟙_ C) ⟶ L.obj X' ⊗ K) := by
  let adj := leftModuleOppositeAdjunction adjA
  let i := (internalHomTensorIso adj (mop K)).app X'
  exact (Iso.homCongr (Mod.tensorLeftUnitIso X).symm (Iso.refl _)).trans
    ((adj.homEquiv (𝟙_ Cᴹᵒᵖ) ((Mod.tensorLeft X').obj K)).trans
      ((Iso.homCongr (Iso.refl _) i.symm).trans (unmopEquiv C).fullyFaithfulFunctor.homEquiv))

private theorem leftModuleUnitHomEquiv_symm_hom (K : C) [HasLeftDual K]
    (z : (𝟙_ C) ⟶ L.obj X' ⊗ K) :
    ((leftModuleUnitHomEquiv adjA K).symm z).hom =
      (ρ_ X.X).inv ≫ X.X ◁ z ≫ (α_ X.X (L.obj X') K).inv ≫
        (internalHomEval (leftModuleOppositeAdjunction adjA) X').hom ▷ K := by
  let adj := leftModuleOppositeAdjunction adjA
  let e : ((𝟙_ Cᴹᵒᵖ) ⟶ mop (L.obj X' ⊗ K)) ≃ ((𝟙_ C) ⟶ L.obj X' ⊗ K) :=
    (unmopEquiv C).fullyFaithfulFunctor.homEquiv
  have he : e.symm z = z.mop := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change z = z.mop.unmop
    rfl
  unfold leftModuleUnitHomEquiv
  change ((Mod.tensorLeftUnitIso X).inv ≫
    (adj.homEquiv (𝟙_ Cᴹᵒᵖ) ((Mod.tensorLeft X').obj K)).symm
      (𝟙 _ ≫ e.symm z ≫ (internalHomTensorIso adj (mop K)).hom.app X') ≫ 𝟙 _).hom = _
  rw [Category.id_comp, he]
  erw [Category.comp_id, internalHomTensorIso_hom_app, untranspose_tensor_strength]
  simp only [Mod.comp_hom', Mod.tensorLeftUnitIso_inv_hom]
  change (ρ_ X.X).inv ≫ X.X ◁ z ≫
    (Mod.tensorLeftAssocIso X (L.obj X') K).hom.hom ≫
      (internalHomEval adj X').hom ▷ K = _
  rw [Mod.tensorLeftAssocIso_hom_hom]

private theorem leftModuleOppositeAdjunction_eval :
    internalHomEval (leftModuleOppositeAdjunction adjA) X' = adjA.counit.app X' := by
  rw [internalHomEval_eq_counit_app, leftModuleOppositeAdjunction, Adjunction.comp_counit_app]
  apply Mod.hom_ext
  change X.X ◁ 𝟙 (L.obj X') ≫ (adjA.counit.app X').hom = (adjA.counit.app X').hom
  rw [whiskerLeft_id, Category.id_comp]


/-- Precomposition on the represented Hom for left modules. -/
noncomputable def pureTensorLeftHomPrecomp {X₀ : Mod C A.X} {L₀ : Mod C A.X ⥤ C}
    (adj₀ : Mod.tensorLeft X₀ ⊣ L₀) (f : X₀ ⟶ X) (N : Mod C A.X) :
    L.obj N ⟶ L₀.obj N :=
  adj₀.homEquiv _ _ ((Mod.tensorRight (L.obj N)).map f ≫ adjA.counit.app N)

private theorem pureTensorLeftHomPrecomp_eval {X₀ : Mod C A.X} {L₀ : Mod C A.X ⥤ C}
    (adj₀ : Mod.tensorLeft X₀ ⊣ L₀) (f : X₀ ⟶ X) (N : Mod C A.X) :
    X₀.X ◁ pureTensorLeftHomPrecomp adjA adj₀ f N ≫ (adj₀.counit.app N).hom =
      f.hom ▷ L.obj N ≫ (adjA.counit.app N).hom := by
  have h := (adj₀.homEquiv (L.obj N) N).symm_apply_apply
    ((Mod.tensorRight (L.obj N)).map f ≫ adjA.counit.app N)
  rw [Adjunction.homEquiv_counit] at h
  exact congrArg (fun u ↦ u.hom) h

/-- Precomposition on the represented Hom for right modules. -/
noncomputable def pureTensorRightHomPrecomp {Y₀ : Mod Cᴹᵒᵖ (mop B.X)}
    {R₀ : Mod Cᴹᵒᵖ (mop B.X) ⥤ C} (adj₀ : actionRight C Y₀ ⊣ R₀)
    (g : Y₀ ⟶ Y) (N : Mod Cᴹᵒᵖ (mop B.X)) : R.obj N ⟶ R₀.obj N :=
  adj₀.homEquiv _ _ (R.obj N ⊴ₗ g ≫ internalHomEval adjB N)

private theorem pureTensorRightHomPrecomp_eval {Y₀ : Mod Cᴹᵒᵖ (mop B.X)}
    {R₀ : Mod Cᴹᵒᵖ (mop B.X) ⥤ C} (adj₀ : actionRight C Y₀ ⊣ R₀)
    (g : Y₀ ⟶ Y) (N : Mod Cᴹᵒᵖ (mop B.X)) :
    pureTensorRightHomPrecomp adjB adj₀ g N ▷ Y₀.X.unmop ≫ (internalHomEval adj₀ N).hom.unmop =
      R.obj N ◁ g.hom.unmop ≫ (internalHomEval adjB N).hom.unmop := by
  have h := transpose_eval adj₀ (R.obj N ⊴ₗ g ≫ internalHomEval adjB N)
  have h' := congrArg (fun u ↦ u.hom.unmop) h
  simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
    Mod.rightModLeftAction_actionHomRight_hom] at h'
  exact h'

variable [HasCoequalizers C]
  [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorLeft Z)]
  [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorRight Z)]

/-- The Hom comparison for pure tensors. The right-module transposition is followed by
left-module transposition in the monoidal opposite. Unmopping the second tensor comparison
places the left-module internal Hom first. -/
noncomputable def pureTensorHomEquiv [HasRightDual X'.X] [HasLeftDual (R.obj Y')] :
    (pureTensor X Y ⟶ pureTensor X' Y') ≃ ((𝟙_ C) ⟶ L.obj X' ⊗ R.obj Y') :=
  (pureTensorHomEquivLeftModule adjB X' Y' X).trans (leftModuleUnitHomEquiv adjA (R.obj Y'))

/-- The inverse Hom comparison evaluates on the ordinary tensor carriers. The two tensor
factors of the unit map feed the left-module and right-module evaluations in order. -/
theorem pureTensorHomEquiv_symm_hom [HasRightDual X'.X] [HasLeftDual (R.obj Y')]
    (z : (𝟙_ C) ⟶ L.obj X' ⊗ R.obj Y') :
    (pureTensorCarrierIso X Y).hom ≫ ((pureTensorHomEquiv adjA adjB).symm z).hom =
      ((ρ_ X.X).inv ≫ X.X ◁ z ≫ (α_ X.X (L.obj X') (R.obj Y')).inv ≫
        (adjA.counit.app X').hom ▷ R.obj Y') ▷ Y.X.unmop ≫
      (α_ X'.X (R.obj Y') Y.X.unmop).hom ≫
        X'.X ◁ (internalHomEval adjB Y').hom.unmop ≫ (pureTensorCarrierIso X' Y').hom := by
  unfold pureTensorHomEquiv
  rw [Equiv.symm_trans_apply, pureTensorHomEquivLeftModule_symm_hom,
    leftModuleUnitHomEquiv_symm_hom, leftModuleOppositeAdjunction_eval]
  rfl


@[reassoc] private theorem pureTensorHomEquiv_symm_hom_pair [HasRightDual X'.X] [HasLeftDual (R.obj Y')]
    (z : (𝟙_ C) ⟶ L.obj X' ⊗ R.obj Y') :
    (pureTensorCarrierIso X Y).hom ≫ ((pureTensorHomEquiv adjA adjB).symm z).hom =
      pairEvaluationInput X.X Y.X.unmop (L.obj X') (R.obj Y') z ≫
        ((adjA.counit.app X').hom ⊗ₘ (internalHomEval adjB Y').hom.unmop) ≫
          (pureTensorCarrierIso X' Y').hom := by
  rw [pureTensorHomEquiv_symm_hom]
  unfold pairEvaluationInput
  simp only [comp_whiskerRight, MonoidalCategory.tensorHom_def, Category.assoc]
  monoidal


/-- The inverse comparison is covariantly natural in the two target modules. -/
theorem pureTensorHomEquiv_symm_naturality_target
    {X₁ : Mod C A.X} {Y₁ : Mod Cᴹᵒᵖ (mop B.X)}
    [HasRightDual X'.X] [HasRightDual X₁.X] [HasLeftDual (R.obj Y')] [HasLeftDual (R.obj Y₁)]
    (a : X' ⟶ X₁) (b : Y' ⟶ Y₁) (z : (𝟙_ C) ⟶ L.obj X' ⊗ R.obj Y') :
    (pureTensorHomEquiv adjA adjB).symm (z ≫ (L.map a ⊗ₘ R.map b)) =
      (pureTensorHomEquiv adjA adjB).symm z ≫ pureTensorMap a b := by
  have hA :
      X.X ◁ L.map a ≫ (adjA.counit.app X₁).hom = (adjA.counit.app X').hom ≫ a.hom :=
    congrArg (fun u ↦ u.hom) (adjA.counit.naturality a)
  have hB := congrArg (fun u ↦ u.hom.unmop) (internalHomEval_naturality adjB b)
  simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom] at hB
  apply Bimod.hom_ext
  apply (cancel_epi (pureTensorCarrierIso X Y).hom).1
  change (pureTensorCarrierIso X Y).hom ≫ ((pureTensorHomEquiv adjA adjB).symm _).hom =
    (pureTensorCarrierIso X Y).hom ≫ ((pureTensorHomEquiv adjA adjB).symm z).hom ≫ (pureTensorMap a b).hom
  rw [pureTensorHomEquiv_symm_hom_pair, pureTensorHomEquiv_symm_hom_pair_assoc,
    pairEvaluationInput_comp]
  simp only [Category.assoc]
  rw [pureTensorCarrierIso_map, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hA, hB,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]

/-- The inverse comparison is contravariantly natural in the two source modules. -/
theorem pureTensorHomEquiv_symm_naturality_source
    {X₀ : Mod C A.X} {Y₀ : Mod Cᴹᵒᵖ (mop B.X)}
    {L₀ : Mod C A.X ⥤ C} {R₀ : Mod Cᴹᵒᵖ (mop B.X) ⥤ C}
    (adjA₀ : Mod.tensorLeft X₀ ⊣ L₀) (adjB₀ : actionRight C Y₀ ⊣ R₀)
    [HasRightDual X'.X] [HasLeftDual (R.obj Y')] [HasLeftDual (R₀.obj Y')]
    (a : X₀ ⟶ X) (b : Y₀ ⟶ Y) (z : (𝟙_ C) ⟶ L.obj X' ⊗ R.obj Y') :
    (pureTensorHomEquiv adjA₀ adjB₀).symm
        (z ≫ (pureTensorLeftHomPrecomp adjA adjA₀ a X' ⊗ₘ
          pureTensorRightHomPrecomp adjB adjB₀ b Y')) =
      pureTensorMap a b ≫ (pureTensorHomEquiv adjA adjB).symm z := by
  apply Bimod.hom_ext
  apply (cancel_epi (pureTensorCarrierIso X₀ Y₀).hom).1
  change (pureTensorCarrierIso X₀ Y₀).hom ≫ ((pureTensorHomEquiv adjA₀ adjB₀).symm _).hom =
    (pureTensorCarrierIso X₀ Y₀).hom ≫ (pureTensorMap a b).hom ≫ ((pureTensorHomEquiv adjA adjB).symm z).hom
  rw [pureTensorHomEquiv_symm_hom_pair, pairEvaluationInput_comp, pureTensorCarrierIso_map_assoc,
    pureTensorHomEquiv_symm_hom_pair]
  simp only [Category.assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, pureTensorLeftHomPrecomp_eval, pureTensorRightHomPrecomp_eval,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, pairEvaluationInput_precomp_assoc]

section Linear

variable (S : Type*) [Semiring S] [Preadditive C] [Linear S C]
  [MonoidalPreadditive C] [MonoidalLinear S C]
  [HasRightDual X'.X] [HasLeftDual (R.obj Y')]

/-- The ordered comparison for pure tensors is linear. Linearity is computed on the
carrier using its two-evaluation inverse. -/
noncomputable def pureTensorHomLinearEquiv :
    (pureTensor X Y ⟶ pureTensor X' Y') ≃ₗ[S] ((𝟙_ C) ⟶ L.obj X' ⊗ R.obj Y') :=
  (show ((𝟙_ C) ⟶ L.obj X' ⊗ R.obj Y') ≃ₗ[S] (pureTensor X Y ⟶ pureTensor X' Y') from
    { toEquiv := (pureTensorHomEquiv adjA adjB).symm
      map_add' := by
        intro f g
        apply Bimod.hom_ext
        apply (cancel_epi (pureTensorCarrierIso X Y).hom).1
        simp only [Equiv.toFun_as_coe, add_hom, Preadditive.comp_add,
          pureTensorHomEquiv_symm_hom, MonoidalPreadditive.whiskerLeft_add,
          MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
      map_smul' := by
        intro s f
        apply Bimod.hom_ext
        apply (cancel_epi (pureTensorCarrierIso X Y).hom).1
        simp only [Equiv.toFun_as_coe, RingHom.id_apply, smul_hom, Linear.comp_smul,
          pureTensorHomEquiv_symm_hom, MonoidalLinear.whiskerLeft_smul,
          MonoidalLinear.smul_whiskerRight, Linear.smul_comp] }).symm

end Linear

end Ordered

end Bimod
