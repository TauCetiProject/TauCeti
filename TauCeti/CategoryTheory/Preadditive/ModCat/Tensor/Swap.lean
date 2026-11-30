/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic

/-!
# Swapping the factors of the tensor product over a preadditive category

The tensor product over `C` agrees with the tensor product over `Cᵒᵖ` in the reverse order.
The equivalence `ModCat.opOpEquiv` reindexes the left `C`-module `F` as a right
`Cᵒᵖ`-module. The right `C`-module `G` is already a left `Cᵒᵖ`-module.
The comparison exchanges the entries of a pure tensor and is natural in both variables,
so results about one tensor variable transfer to the other over the opposite category.
It follows from the balanced presentation of the tensor product in B. Mitchell,
*Rings with several objects*, Adv. Math. 8 (1972), 1–161, §6, pp. 26–27.
-/

public section

open CategoryTheory Opposite

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

private noncomputable def tensorSwapHom (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    tensorObj G F ⟶ tensorObj ((opOpEquiv C).functor.obj F) G :=
  tensorDesc (G := G) (F := F)
    (fun X ↦ (tmulLinear (G := (opOpEquiv C).functor.obj F) (F := G) (op X)).flip)
    fun X Y f x y ↦ by
      calc
        _ = tmul (G := (opOpEquiv C).functor.obj F) (F := G) (op Y) y (G.obj.map f.op.op x) :=
          LinearMap.flip_apply _ _ _
        _ = tmul (op X) (F.obj.map f.op y) x := by
          rw [← opOpEquiv_obj_map_apply F f.op y]
          exact (tmul_balance (G := (opOpEquiv C).functor.obj F) (F := G) f.op y x).symm
        _ = _ := (LinearMap.flip_apply _ _ _).symm

private noncomputable def tensorSwapInv (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    tensorObj ((opOpEquiv C).functor.obj F) G ⟶ tensorObj G F :=
  tensorDesc (G := (opOpEquiv C).functor.obj F) (F := G)
    (fun X ↦ (tmulLinear (G := G) (F := F) X.unop).flip)
    fun X Y f y x ↦ by
      calc
        _ = tmul (G := G) (F := F) Y.unop x (((opOpEquiv C).functor.obj F).obj.map f.op.op y) :=
          LinearMap.flip_apply _ _ _
        _ = tmul X.unop (G.obj.map f.op x) y := by
          simpa only [opOpEquiv_obj_map_apply, Quiver.Hom.op_unop] using
            (tmul_balance (G := G) (F := F) f.unop x y).symm
        _ = _ := (LinearMap.flip_apply _ _ _).symm

/-- Swap the factors of the tensor product over `C`, reindexing the left module `F` along
`unopUnop` so that it serves as the right module over `Cᵒᵖ`. -/
noncomputable def tensorObjSwapIso (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    tensorObj G F ≅ tensorObj ((opOpEquiv C).functor.obj F) G where
  hom := tensorSwapHom G F
  inv := tensorSwapInv G F
  hom_inv_id := by
    apply tensorObj_hom_ext
    intro X x y
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply]
    calc
      _ = tensorSwapInv G F (tmul (op X) y x) :=
        congrArg (tensorSwapInv G F) <|
          (tensorDesc_tmul (G := G) (F := F) _ _ X x y).trans
            (LinearMap.flip_apply
              (tmulLinear (G := (opOpEquiv C).functor.obj F) (F := G) (op X)) y x)
      _ = _ := (tensorDesc_tmul (G := (opOpEquiv C).functor.obj F) (F := G) _ _ (op X) y x).trans
        (LinearMap.flip_apply (tmulLinear (G := G) (F := F) X) x y)
  inv_hom_id := by
    apply tensorObj_hom_ext
    intro X y x
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply]
    calc
      _ = tensorSwapHom G F (tmul X.unop x y) :=
        congrArg (tensorSwapHom G F) <|
          (tensorDesc_tmul (G := (opOpEquiv C).functor.obj F) (F := G) _ _ X y x).trans
            (LinearMap.flip_apply (tmulLinear (G := G) (F := F) X.unop) x y)
      _ = _ := (tensorDesc_tmul (G := G) (F := F) _ _ X.unop x y).trans
        (LinearMap.flip_apply (tmulLinear (G := (opOpEquiv C).functor.obj F) (F := G) X) y x)

/-- The tensor swap exchanges the entries of a pure tensor at `X`. -/
@[simp]
lemma tensorObjSwapIso_hom_tmul (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (X : C)
    (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    (tensorObjSwapIso G F).hom (tmul X x y) = tmul (op X) y x :=
  (tensorDesc_tmul (G := G) (F := F) _ _ X x y).trans
    (LinearMap.flip_apply (tmulLinear (G := (opOpEquiv C).functor.obj F) (F := G) (op X)) y x)

/-- The inverse tensor swap exchanges the entries of a pure tensor at `X`. -/
@[simp]
lemma tensorObjSwapIso_inv_tmul (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (X : Cᵒᵖ)
    (y : ((opOpEquiv C).functor.obj F).obj.obj (op (op X))) (x : G.obj.obj (op X)) :
    (tensorObjSwapIso G F).inv (tmul X y x) = tmul X.unop x y :=
  (tensorDesc_tmul (G := (opOpEquiv C).functor.obj F) (F := G) _ _ X y x).trans
    (LinearMap.flip_apply (tmulLinear (G := G) (F := F) X.unop) x y)

/-- Swapping the factors is natural in the right and left module. -/
noncomputable def tensorSwapIso :
    tensor (C := C) ≅ ((opOpEquiv C).functor ⋙ tensor (C := Cᵒᵖ)).flip := by
  refine NatIso.ofComponents (fun G ↦ NatIso.ofComponents (tensorObjSwapIso G) ?_) ?_
  · intro F F' f
    apply tensorObj_hom_ext
    intro X x y
    simp only [Functor.flip_obj_obj, Functor.comp_obj, Functor.flip_obj_map, Functor.comp_map,
      AddCommGrpCat.comp_apply, tensor_obj_map_tmul, tensorObjSwapIso_hom_tmul]
    rw [← opOpEquiv_map_hom_app_apply f (op X) y,
      tensor_map_app_tmul ((opOpEquiv C).functor.map f) G (op X) y x]
  · intro G G' g
    apply NatTrans.ext
    funext F
    apply tensorObj_hom_ext
    intro X x y
    simp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, Functor.flip_map_app,
      Functor.flip_obj_obj, Functor.comp_obj, AddCommGrpCat.comp_apply, tensor_map_app_tmul,
      tensorObjSwapIso_hom_tmul]
    rw [tensor_obj_map_tmul ((opOpEquiv C).functor.obj F) g (op X) y x]

/-- The component of the bifunctor comparison is the tensor swap at the given modules. -/
@[simp]
lemma tensorSwapIso_app_app (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    ((tensorSwapIso (C := C)).app G).app F = tensorObjSwapIso G F := by
  simp only [tensorSwapIso, NatIso.ofComponents.app]

end TauCeti.ModCat
