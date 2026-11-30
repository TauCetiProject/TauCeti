/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic

/-!
# Restricting the tensor product along an equivalence

Let `e : S ≌ C` be an additive equivalence of preadditive categories that are essentially small
in the universe `w` of the module values, `EssentiallySmall.{w} S` and `EssentiallySmall.{w} C`,
so that the tensor products of `ModCat.{w}` over `S` and over `C` are defined. Restricting a right
and a left `C`-module along `e` and then tensoring over `S` gives the tensor product over `C`: the
comparison `CategoryTheory.Equivalence.tensorRestrictObjIso` sends the class of `x ⊗ y` at
`X : S` to its class at `e.functor.obj X`, and these comparisons form the natural isomorphism
`CategoryTheory.Equivalence.tensorRestrictIso`. The underlying identification of coends is
`CategoryTheory.Functor.coendWhiskerEquivalenceIso`. This lets arguments about tensor products
over an essentially small category be carried out over a small model.
-/

public section

open CategoryTheory Limits Opposite TauCeti.ModCat

universe w v u

namespace CategoryTheory.Equivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] {S : Type*} [Category* S] [Preadditive S]
  (e : S ≌ C) [e.functor.Additive] [EssentiallySmall.{w} S] [EssentiallySmall.{w} C]

local instance : e.op.functor.Additive := Functor.op_additive e.functor

/-- The tensor diagram of the restricted modules is the restriction of the tensor diagram. Both
are curried from the same pointwise tensor, so the components are identities. -/
private noncomputable def tensorDiagramRestrictIso (G : TauCeti.ModCat.{w} Cᵒᵖ)
    (F : TauCeti.ModCat.{w} C) :
    tensorDiagram (e.op.restrictModCatLeft.functor.obj G) (e.restrictModCatLeft.functor.obj F) ≅
      (((Functor.whiskeringLeft₂ AddCommGrpCat.{w}).obj e.op.functor.op).obj e.op.functor).obj
        (tensorDiagram G F) :=
  Functor.curryObjProdComp e.op.functor.op e.op.functor ((G.obj.prod F.obj) ⋙
    ((objectwiseTensor (AddCommGrpCat.{w} × AddCommGrpCat.{w})).obj
      (CategoryTheory.Prod.fst _ _)).obj (CategoryTheory.Prod.snd _ _))

/-- The comparison of tensor products at a pair of modules: tensoring the restrictions of `G` and
`F` along an additive equivalence `e : S ≌ C` over `S` gives their tensor product over `C`. -/
noncomputable def tensorRestrictObjIso (G : TauCeti.ModCat.{w} Cᵒᵖ) (F : TauCeti.ModCat.{w} C) :
    tensorObj (e.op.restrictModCatLeft.functor.obj G) (e.restrictModCatLeft.functor.obj F) ≅
      tensorObj G F :=
  tensorObjIsoCoend _ _ ≪≫
    (coendFunctor Sᵒᵖ AddCommGrpCat.{w}).mapIso (e.tensorDiagramRestrictIso G F) ≪≫
      (tensorDiagram G F).coendWhiskerEquivalenceIso e.op ≪≫ (tensorObjIsoCoend G F).symm

/-- The comparison `tensorRestrictObjIso` sends the class of `x ⊗ y` at `X : S` to the class of
`x ⊗ y` at `e.functor.obj X`. -/
@[simp]
lemma tensorRestrictObjIso_hom_tmul (G : TauCeti.ModCat.{w} Cᵒᵖ) (F : TauCeti.ModCat.{w} C)
    (X : S) (x : (e.op.restrictModCatLeft.functor.obj G).obj.obj (Opposite.op (Opposite.op X)))
    (y : (e.restrictModCatLeft.functor.obj F).obj.obj (Opposite.op X)) :
    (e.tensorRestrictObjIso G F).hom (tmul X x y) = tmul (e.functor.obj X) x y := by
  -- Unfold the composite, writing its middle map as `coend.map`.
  have h : (e.tensorRestrictObjIso G F).hom = (tensorObjIsoCoend _ _).hom ≫
      coend.map (e.tensorDiagramRestrictIso G F).hom ≫
        ((tensorDiagram G F).coendWhiskerEquivalenceIso e.op).hom ≫
          (tensorObjIsoCoend G F).inv :=
    (rfl)
  have hι : coend.ι _ (Opposite.op X) ≫ coend.map (e.tensorDiagramRestrictIso G F).hom ≫
      ((tensorDiagram G F).coendWhiskerEquivalenceIso e.op).hom ≫ (tensorObjIsoCoend G F).inv =
        coend.ι (tensorDiagram G F) (Opposite.op (e.functor.obj X)) ≫
          (tensorObjIsoCoend G F).inv := by
    rw [coend.ι_map_assoc, tensorDiagramRestrictIso, Functor.curryObjProdComp_hom_app_app]
    exact (Category.id_comp _).trans
      (Functor.ι_coendWhiskerEquivalenceIso_hom_assoc (tensorDiagram G F) e.op _ _)
  -- Pass from the pure tensor class to its coend leg and use `hι`.
  rw [h, AddCommGrpCat.comp_apply, tensorObjIsoCoend_hom_tmul]
  calc
    _ = (tensorObjIsoCoend G F).inv
        (coend.ι (tensorDiagram G F) (Opposite.op (e.functor.obj X)) (x ⊗ₜ[ℤ] y)) :=
      ConcreteCategory.congr_hom hι (x ⊗ₜ[ℤ] y)
    _ = (tensorObjIsoCoend G F).inv
        ((tensorObjIsoCoend G F).hom (tmul (e.functor.obj X) x y)) :=
      congrArg (fun z ↦ (tensorObjIsoCoend G F).inv z)
        (tensorObjIsoCoend_hom_tmul (G := G) (F := F) (e.functor.obj X) x y).symm
    _ = _ := (tensorObjIsoCoend G F).hom_inv_id_apply _

/-- The inverse tensor comparison sends a pure tensor at `e.functor.obj X` to its class at `X`. -/
@[simp]
lemma tensorRestrictObjIso_inv_tmul (G : TauCeti.ModCat.{w} Cᵒᵖ) (F : TauCeti.ModCat.{w} C)
    (X : S) (x : G.obj.obj (Opposite.op (Opposite.op (e.functor.obj X))))
    (y : F.obj.obj (Opposite.op (e.functor.obj X))) :
    (e.tensorRestrictObjIso G F).inv (tmul (e.functor.obj X) x y) = tmul X x y := by
  rw [← e.tensorRestrictObjIso_hom_tmul G F X x y, Iso.hom_inv_id_apply]

private lemma tensorRestrictObjIso_hom_naturality_second (G : TauCeti.ModCat.{w} Cᵒᵖ)
    {F F' : TauCeti.ModCat.{w} C} (f : F ⟶ F') :
    (tensor.obj (e.op.restrictModCatLeft.functor.obj G)).map (e.restrictModCatLeft.functor.map f) ≫
        (e.tensorRestrictObjIso G F').hom =
      (e.tensorRestrictObjIso G F).hom ≫ (tensor.obj G).map f := by
  apply tensorObj_hom_ext
  intro X x y
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, tensor_obj_map_tmul,
    tensorRestrictObjIso_hom_tmul, tensorRestrictObjIso_hom_tmul]
  exact (tensor_obj_map_tmul G f (e.functor.obj X) x y).symm

private lemma tensorRestrictObjIso_hom_naturality_first {G G' : TauCeti.ModCat.{w} Cᵒᵖ}
    (g : G ⟶ G') (F : TauCeti.ModCat.{w} C) :
    (tensor.map (e.op.restrictModCatLeft.functor.map g)).app (e.restrictModCatLeft.functor.obj F) ≫
        (e.tensorRestrictObjIso G' F).hom =
      (e.tensorRestrictObjIso G F).hom ≫ (tensor.map g).app F := by
  apply tensorObj_hom_ext
  intro X x y
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, tensor_map_app_tmul,
    tensorRestrictObjIso_hom_tmul, tensorRestrictObjIso_hom_tmul]
  exact (tensor_map_app_tmul g F (e.functor.obj X) x y).symm

/-- Restricting a right and a left `C`-module along an additive equivalence `e : S ≌ C` and
tensoring over `S` is naturally isomorphic to tensoring over `C`, when `S` and `C` are
essentially small in the universe `w` of the module values. -/
noncomputable def tensorRestrictIso :
    (((Functor.whiskeringLeft₂ AddCommGrpCat.{w}).obj e.op.restrictModCatLeft.functor).obj
      e.restrictModCatLeft.functor).obj tensor ≅ tensor :=
  NatIso.ofComponents
    (fun G ↦ NatIso.ofComponents (e.tensorRestrictObjIso G)
      fun f ↦ e.tensorRestrictObjIso_hom_naturality_second G f)
    fun g ↦ NatTrans.ext <| funext fun F ↦ e.tensorRestrictObjIso_hom_naturality_first g F

/-- The components of `tensorRestrictIso` are the comparisons `tensorRestrictObjIso`. -/
@[simp]
lemma tensorRestrictIso_hom_app_app (G : TauCeti.ModCat.{w} Cᵒᵖ) (F : TauCeti.ModCat.{w} C) :
    ((e.tensorRestrictIso.hom.app G).app F) = (e.tensorRestrictObjIso G F).hom :=
  (rfl)

/-- The components of the inverse of `tensorRestrictIso` are the inverse object comparisons. -/
@[simp]
lemma tensorRestrictIso_inv_app_app (G : TauCeti.ModCat.{w} Cᵒᵖ) (F : TauCeti.ModCat.{w} C) :
    ((e.tensorRestrictIso.inv.app G).app F) = (e.tensorRestrictObjIso G F).inv :=
  (rfl)

end CategoryTheory.Equivalence
