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
      -- Evaluate the flipped pairings as pure tensors in the opposite category.
      change tmul (G := (opOpEquiv C).functor.obj F) (F := G) (op Y) y (G.obj.map f.op.op x) =
        tmul (op X) (F.obj.map f.op y) x
      simpa only [opOpEquiv, Equivalence.additiveCongrLeft_functor_obj_obj, Functor.comp_map,
        Equivalence.symm_inverse, opOpEquivalence_functor, unopUnop_map, Quiver.Hom.unop_op] using!
        (tmul_balance (G := (opOpEquiv C).functor.obj F) (F := G) f.op y x).symm

private noncomputable def tensorSwapInv (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    tensorObj ((opOpEquiv C).functor.obj F) G ⟶ tensorObj G F :=
  tensorDesc (G := (opOpEquiv C).functor.obj F) (F := G)
    (fun X ↦ (tmulLinear (G := G) (F := F) X.unop).flip)
    fun X Y f y x ↦ by
      -- Evaluate the flipped pairings as pure tensors in the original category.
      change tmul (G := G) (F := F) Y.unop x (((opOpEquiv C).functor.obj F).obj.map f.op.op y) =
        tmul X.unop (G.obj.map f.op x) y
      simpa only [opOpEquiv, Equivalence.additiveCongrLeft_functor_obj_obj, Functor.comp_map,
        Equivalence.symm_inverse, opOpEquivalence_functor, unopUnop_map, Quiver.Hom.unop_op,
        Quiver.Hom.op_unop] using!
        (tmul_balance (G := G) (F := F) f.unop x y).symm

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
        congrArg (tensorSwapInv G F) (tensorDesc_tmul (G := G) (F := F) _ _ X x y)
      _ = _ := tensorDesc_tmul (G := (opOpEquiv C).functor.obj F) (F := G) _ _ (op X) y x
  inv_hom_id := by
    apply tensorObj_hom_ext
    intro X y x
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply]
    calc
      _ = tensorSwapHom G F (tmul X.unop x y) :=
        congrArg (tensorSwapHom G F)
          (tensorDesc_tmul (G := (opOpEquiv C).functor.obj F) (F := G) _ _ X y x)
      _ = _ := tensorDesc_tmul (G := G) (F := F) _ _ X.unop x y

/-- The tensor swap exchanges the entries of a pure tensor at `X`. -/
@[simp]
lemma tensorObjSwapIso_hom_tmul (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (X : C)
    (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    (tensorObjSwapIso G F).hom (tmul X x y) = tmul (op X) y x :=
  tensorDesc_tmul (G := G) (F := F) _ _ X x y

/-- The inverse tensor swap exchanges the entries of a pure tensor at `X`. -/
@[simp]
lemma tensorObjSwapIso_inv_tmul (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (X : Cᵒᵖ)
    (y : ((opOpEquiv C).functor.obj F).obj.obj (op (op X))) (x : G.obj.obj (op X)) :
    (tensorObjSwapIso G F).inv (tmul X y x) = tmul X.unop x y :=
  tensorDesc_tmul (G := (opOpEquiv C).functor.obj F) (F := G) _ _ X y x

/-- Swapping the factors is natural in the right and left module. -/
noncomputable def tensorSwapIso :
    tensor (C := C) ≅ ((opOpEquiv C).functor ⋙ tensor (C := Cᵒᵖ)).flip := by
  refine NatIso.ofComponents (fun G ↦ NatIso.ofComponents (tensorObjSwapIso G) ?_) ?_
  · intro F F' f
    apply tensorObj_hom_ext
    intro X x y
    simp only [Functor.flip_obj_map, Functor.comp_map, AddCommGrpCat.comp_apply,
      tensor_obj_map_tmul]
    rw [tensorObjSwapIso_hom_tmul, tensorObjSwapIso_hom_tmul]
    simpa only [opOpEquiv, Equivalence.additiveCongrLeft_functor_map_hom, Equivalence.symm_inverse,
      Functor.whiskerLeft_app, opOpEquivalence_functor, unopUnop_obj, Opposite.unop_op] using!
      (tensor_map_app_tmul ((opOpEquiv C).functor.map f) G (op X) y x).symm
  · intro G G' g
    apply NatTrans.ext
    funext F
    apply tensorObj_hom_ext
    intro X x y
    simp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, Functor.flip_map_app,
      Functor.comp_obj, AddCommGrpCat.comp_apply, tensor_map_app_tmul]
    rw [tensorObjSwapIso_hom_tmul, tensorObjSwapIso_hom_tmul]
    exact (tensor_obj_map_tmul ((opOpEquiv C).functor.obj F) g (op X) y x).symm

/-- The component of the bifunctor comparison is the tensor swap at the given modules. -/
@[simp]
lemma tensorSwapIso_app_app (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    ((tensorSwapIso (C := C)).app G).app F = tensorObjSwapIso G F :=
  (rfl)

/-- Evaluating the forward natural swap at both modules gives the forward tensor swap. -/
@[simp]
lemma tensorSwapIso_hom_app_app (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    ((tensorSwapIso (C := C)).hom.app G).app F = (tensorObjSwapIso G F).hom := by
  simpa only [Iso.app_hom] using congrArg Iso.hom (tensorSwapIso_app_app G F)

/-- Evaluating the inverse natural swap at both modules gives the inverse tensor swap. -/
@[simp]
lemma tensorSwapIso_inv_app_app (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    ((tensorSwapIso (C := C)).inv.app G).app F = (tensorObjSwapIso G F).inv := by
  simpa only [Iso.app_inv] using congrArg Iso.inv (tensorSwapIso_app_app G F)

end TauCeti.ModCat
