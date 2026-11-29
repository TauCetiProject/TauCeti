/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic

import TauCeti.CategoryTheory.Limits.Shapes.Coend.EssentiallySmall

/-!
# Restricting the tensor product along an equivalence

Let `e : S ≌ C` be an additive equivalence of preadditive categories. Restricting a right and a
left `C`-module along `e` and then tensoring over `S` gives the tensor product over `C`: the
comparison `TauCeti.ModCat.tensorRestrictIso` sends the class of `x ⊗ y` at `X : S` to its class
at `e.functor.obj X`. The underlying identification of coends is
`CategoryTheory.Limits.coendWhiskerEquivalenceIso`. This lets arguments about tensor products over
an essentially small category be carried out over a small model.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] {S : Type*} [Category* S] [Preadditive S]
  (e : S ≌ C) [e.functor.Additive]

/-- Restriction of left `C`-modules to left `S`-modules along an additive equivalence
`e : S ≌ C`. -/
noncomputable abbrev restrictLeft : ModCat.{w} C ≌ ModCat.{w} S :=
  have : e.op.functor.Additive := Functor.op_additive e.functor
  e.op.additiveCongrLeft.symm

/-- Restriction of right `C`-modules to right `S`-modules along an additive equivalence
`e : S ≌ C`. -/
noncomputable abbrev restrictRight : ModCat.{w} Cᵒᵖ ≌ ModCat.{w} Sᵒᵖ :=
  have : e.op.op.functor.Additive := Functor.op_additive e.functor.op
  e.op.op.additiveCongrLeft.symm

variable [EssentiallySmall.{w} S] [EssentiallySmall.{w} C]

/-- The tensor diagram of the restricted modules is the restriction of the tensor diagram. Both
are curried from the same pointwise tensor, so the components are identities. -/
private noncomputable def tensorDiagramRestrictIso (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    tensorDiagram ((restrictRight e).functor.obj G) ((restrictLeft e).functor.obj F) ≅
      (((Functor.whiskeringLeft₂ AddCommGrpCat.{w}).obj e.op.functor.op).obj e.op.functor).obj
        (tensorDiagram G F) :=
  Functor.curryObjProdComp e.op.functor.op e.op.functor ((G.obj.prod F.obj) ⋙
    ((objectwiseTensor (AddCommGrpCat.{w} × AddCommGrpCat.{w})).obj
      (CategoryTheory.Prod.fst _ _)).obj (CategoryTheory.Prod.snd _ _))

omit [EssentiallySmall.{w} S] [EssentiallySmall.{w} C] in
private lemma tensorDiagramRestrictIso_hom_app_app (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    (X Y : Sᵒᵖ) : ((tensorDiagramRestrictIso e G F).hom.app (op X)).app Y = 𝟙 _ :=
  Functor.curryObjProdComp_hom_app_app _ _ _ _ _

/-- The comparison of coends at a pair of modules: the coend over `S` of the restricted tensor
diagram is the coend over `C` of the tensor diagram. -/
private noncomputable def coendTensorRestrictIso (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    coend (tensorDiagram ((restrictRight e).functor.obj G) ((restrictLeft e).functor.obj F)) ≅
      coend (tensorDiagram G F) where
  hom := coend.map (tensorDiagramRestrictIso e G F).hom ≫
    (coendWhiskerEquivalenceIso (tensorDiagram G F) e.op).hom
  inv := (coendWhiskerEquivalenceIso (tensorDiagram G F) e.op).inv ≫
    coend.map (tensorDiagramRestrictIso e G F).inv
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, coend.map_comp, Iso.hom_inv_id, coend.map_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (coend.map _), coend.map_comp, Iso.inv_hom_id,
      coend.map_id, Category.id_comp, Iso.inv_hom_id]

private lemma ι_coendTensorRestrictIso_hom (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (X : S) :
    coend.ι (tensorDiagram ((restrictRight e).functor.obj G)
      ((restrictLeft e).functor.obj F)) (op X) ≫ (coendTensorRestrictIso e G F).hom =
        coend.ι (tensorDiagram G F) (op (e.functor.obj X)) := by
  rw [coendTensorRestrictIso, coend.ι_map_assoc, tensorDiagramRestrictIso_hom_app_app]
  exact (Category.id_comp _).trans
    (ι_coendWhiskerEquivalenceIso_hom (tensorDiagram G F) e.op (op X))

/-- The comparison of tensor products at a pair of modules; tensor products are coends. -/
private noncomputable def tensorRestrictObjIso (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    tensorObj ((restrictRight e).functor.obj G) ((restrictLeft e).functor.obj F) ≅
      tensorObj G F :=
  coendTensorRestrictIso e G F

private lemma tensorRestrictObjIso_hom_tmul (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (X : S)
    (x : ((restrictRight e).functor.obj G).obj.obj (op (op X)))
    (y : ((restrictLeft e).functor.obj F).obj.obj (op X)) :
    (tensorRestrictObjIso e G F).hom (tmul X x y) = tmul (e.functor.obj X) x y := by
  rw [tmul_eq_coend_ι]
  exact (ConcreteCategory.congr_hom (ι_coendTensorRestrictIso_hom e G F X) (x ⊗ₜ[ℤ] y)).trans
    (tmul_eq_coend_ι (G := G) (F := F) (e.functor.obj X) x y).symm

private lemma tensorRestrictObjIso_hom_naturality_second (G : ModCat.{w} Cᵒᵖ)
    {F F' : ModCat.{w} C} (f : F ⟶ F') :
    (tensor.obj ((restrictRight e).functor.obj G)).map ((restrictLeft e).functor.map f) ≫
        (tensorRestrictObjIso e G F').hom =
      (tensorRestrictObjIso e G F).hom ≫ (tensor.obj G).map f := by
  apply tensorObj_hom_ext
  intro X x y
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, tensor_obj_map_tmul,
    tensorRestrictObjIso_hom_tmul, tensorRestrictObjIso_hom_tmul]
  exact (tensor_obj_map_tmul G f (e.functor.obj X) x y).symm

private lemma tensorRestrictObjIso_hom_naturality_first {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G')
    (F : ModCat.{w} C) :
    (tensor.map ((restrictRight e).functor.map g)).app ((restrictLeft e).functor.obj F) ≫
        (tensorRestrictObjIso e G' F).hom =
      (tensorRestrictObjIso e G F).hom ≫ (tensor.map g).app F := by
  apply tensorObj_hom_ext
  intro X x y
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, tensor_map_app_tmul,
    tensorRestrictObjIso_hom_tmul, tensorRestrictObjIso_hom_tmul]
  exact (tensor_map_app_tmul g F (e.functor.obj X) x y).symm

/-- Restricting a right and a left `C`-module along an additive equivalence `e : S ≌ C` and
tensoring over `S` is naturally isomorphic to tensoring over `C`. -/
noncomputable def tensorRestrictIso :
    (((Functor.whiskeringLeft₂ AddCommGrpCat.{w}).obj (restrictRight.{w} e).functor).obj
      (restrictLeft.{w} e).functor).obj tensor ≅ tensor :=
  NatIso.ofComponents
    (fun G ↦ NatIso.ofComponents (tensorRestrictObjIso e G)
      fun f ↦ tensorRestrictObjIso_hom_naturality_second e G f)
    fun g ↦ NatTrans.ext <| funext fun F ↦ tensorRestrictObjIso_hom_naturality_first e g F

/-- The comparison `tensorRestrictIso` sends the class of `x ⊗ y` at `X : S` to the class of
`x ⊗ y` at `e.functor.obj X`. It is not a simp lemma: simp rewrites the type of the component
through `Functor.whiskeringLeft₂`, so its left-hand side is not in simp normal form. -/
lemma tensorRestrictIso_hom_app_app_tmul (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (X : S)
    (x : ((restrictRight e).functor.obj G).obj.obj (op (op X)))
    (y : ((restrictLeft e).functor.obj F).obj.obj (op X)) :
    (((tensorRestrictIso e).hom.app G).app F) (tmul X x y) = tmul (e.functor.obj X) x y :=
  tensorRestrictObjIso_hom_tmul e G F X x y

end TauCeti.ModCat
