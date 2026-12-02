/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Opposite
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic

/-!
# Swapping the factors of a tensor product over a category

Exchanging the two factors and passing to the opposite category induces an isomorphism
`G ⊗_C F ≅ F ⊗_{Cᵒᵖ} G`, natural in both modules. The left module `F` on the right-hand
side is viewed as a right module over `Cᵒᵖ` via `ModCat.opOpEquiv`.

## References

* U. Oberst and H. Röhrl, *Flat and coherent functors*, J. Algebra 14 (1970), 91–105,
  §1, pp. 93–94. The contravariant factor is written first there.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

variable (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)

/-- Interchanging the two modules is an isomorphism from the tensor product over `C`
to the tensor product over `Cᵒᵖ`. -/
def tensorObjSwapIso : tensorObj G F ≅ tensorObj ((opOpEquiv C).functor.obj F) G where
  hom := tensorDesc
    (fun X ↦ (tmulLinear (G := (opOpEquiv C).functor.obj F) (F := G) (op X)).flip)
    (fun _ _ f x y ↦ (tmul_balance (G := (opOpEquiv C).functor.obj F) (F := G) f.op y x).symm)
  inv := tensorDesc (fun X ↦ (tmulLinear (G := G) (F := F) X.unop).flip)
    (fun _ _ f y x ↦ (tmul_balance (G := G) (F := F) f.unop x y).symm)
  hom_inv_id := by
    apply tensorObj_hom_ext
    intro X x y
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply]
    exact (congrArg _ (tensorDesc_tmul (G := G) (F := F) _ _ X x y)).trans
      (tensorDesc_tmul (G := (opOpEquiv C).functor.obj F) (F := G) _ _ (op X) y x)
  inv_hom_id := by
    apply tensorObj_hom_ext
    intro X y x
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply]
    exact (congrArg _
      (tensorDesc_tmul (G := (opOpEquiv C).functor.obj F) (F := G) _ _ X y x)).trans
      (tensorDesc_tmul (G := G) (F := F) _ _ X.unop x y)

/-- The swap interchanges the two entries of a pure tensor. -/
@[simp]
lemma tensorObjSwapIso_hom_tmul (X : C) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    (tensorObjSwapIso G F).hom (tmul X x y) =
      tmul (G := (opOpEquiv C).functor.obj F) (F := G) (op X) y x :=
  tensorDesc_tmul (G := G) (F := F) _ _ X x y

/-- The inverse swap interchanges the entries of a pure tensor over `Cᵒᵖ`. -/
@[simp]
lemma tensorObjSwapIso_inv_tmul (X : Cᵒᵖ) (y : F.obj.obj X) (x : G.obj.obj (op X)) :
    (tensorObjSwapIso G F).inv (tmul (G := (opOpEquiv C).functor.obj F) (F := G) X y x) =
      tmul X.unop x y :=
  tensorDesc_tmul (G := (opOpEquiv C).functor.obj F) (F := G) _ _ X y x

/-- The tensor swap is natural in the right and left modules. -/
def tensorSwapIso :
    (tensor (C := C) : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ AddCommGrpCat.{w}) ≅
      ((opOpEquiv C).functor ⋙ tensor (C := Cᵒᵖ)).flip := by
  let swapAt (G : ModCat.{w} Cᵒᵖ) :
      tensor.obj G ≅ (((opOpEquiv C).functor ⋙ tensor (C := Cᵒᵖ)).flip).obj G :=
    NatIso.ofComponents (tensorObjSwapIso G) fun {F F'} f ↦ by
      apply tensorObj_hom_ext
      intro X x y
      simp only [Functor.flip_obj_map, Functor.comp_map, AddCommGrpCat.comp_apply]
      rw [tensor_obj_map_tmul G f X x y, tensorObjSwapIso_hom_tmul G F' X,
        tensorObjSwapIso_hom_tmul G F X x y,
        tensor_map_app_tmul ((opOpEquiv C).functor.map f) G (op X) y x]
      -- Restriction evaluates the whiskered map at the original object `op X`.
      rfl
  refine NatIso.ofComponents swapAt fun {G G'} g ↦ ?_
  apply NatTrans.ext
  funext F
  apply tensorObj_hom_ext
  intro X x y
  simp only [NatTrans.comp_app, swapAt, NatIso.ofComponents_hom_app, Functor.flip_map_app,
    Functor.comp_obj, AddCommGrpCat.comp_apply]
  rw [tensor_map_app_tmul g F X x y, tensorObjSwapIso_hom_tmul G' F X,
    tensorObjSwapIso_hom_tmul G F X x y,
    tensor_obj_map_tmul ((opOpEquiv C).functor.obj F) g (op X) y x]

@[simp]
lemma tensorSwapIso_app_app (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    ((tensorSwapIso (C := C)).app G).app F = tensorObjSwapIso G F :=
  (rfl)

end TauCeti.ModCat
