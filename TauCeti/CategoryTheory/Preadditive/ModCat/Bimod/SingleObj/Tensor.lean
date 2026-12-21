/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.SingleObj.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Tensor
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.SingleObj

/-!
# Tensor products of bimodules over one-object categories

For rings `A`, `B` and `C`, an `(A, B)`-bimodule `Q` and a `(B, C)`-bimodule `P`, the tensor
product `TauCeti.ModCat.Bimod.tensor` of the bimodules `singleObjOf A B Q` and `singleObjOf B C P`
over the one-object categories is `singleObjOf A C` of the balanced tensor product `Q ⊗_B P`
(`TauCeti.BalancedTensorProduct`), with its outer actions
`TauCeti.BalancedTensorProduct.leftModule` and `TauCeti.BalancedTensorProduct.rightModule`.

The value of the tensor product at the unique pair of objects is the coend tensor product of the
right slice of `singleObjOf A B Q` with the left slice of `singleObjOf B C P`
(`TauCeti.ModCat.Bimod.tensor_eval`). These slices are the right `B`-module `Q` and the left
`B`-module `P`, so the value is `Q ⊗_B P` by `ModuleCat.tensorObjSingleObjIso`
(`TauCeti.ModCat.Bimod.tensorObjSliceRightSingleObjOfIso`); the outer actions are matched by
`TauCeti.ModCat.Bimod.isoSingleObjOf`.

## Main results

* `TauCeti.ModCat.Bimod.tensorObjSliceRightSingleObjOfIso`: the coend tensor product of a right
  slice of `singleObjOf A B M` with the left module given by `N` is `M ⊗_B N`.
* `TauCeti.ModCat.Bimod.tensorSingleObjOfIso`: the bimodule isomorphism
  `singleObjOf A B Q ⊗ singleObjOf B C P ≅ singleObjOf A C (Q ⊗_B P)`, sending `q ⊗ p` to `q ⊗ p`
  (`TauCeti.ModCat.Bimod.tensorSingleObjOfIso_hom_hom_app_tmul` and
  `TauCeti.ModCat.Bimod.tensorSingleObjOfIso_inv_hom_app_tmul`).

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §2, pp. 13–15: the
  tensor product of bimodules over additive categories.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.ModCat.Bimod

universe u₁ u₂ u₃ v

section Slice

variable (A : Type u₁) [Ring A] (B : Type u₂) [Ring B] [Small.{v} B] (M : Type v) [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- At each object, the coend tensor product of the right slice of `singleObjOf A B M` with the
left module given by `N` is the balanced tensor product `M ⊗_B N`. -/
noncomputable def tensorObjSliceRightSingleObjOfIso (d : SingleObj Aᵐᵒᵖ) (N : ModuleCat.{v} B) :
    ModCat.tensorObj ((singleObjOf A B M).sliceRight d) ((moduleCatEquivModCat B).functor.obj N) ≅
      AddCommGrpCat.of (BalancedTensorProduct ℤ B M N) :=
  (ModCat.tensor.flip.obj _).mapIso (singleObjOfSliceRightIso A B M d) ≪≫
    ModuleCat.tensorObjSingleObjIso (ModuleCat.of Bᵐᵒᵖ M) N

/-- `tensorObjSliceRightSingleObjOfIso` sends `m ⊗ n` in the coend to `m ⊗ n`. -/
@[simp]
theorem tensorObjSliceRightSingleObjOfIso_hom_tmul (d : SingleObj Aᵐᵒᵖ) (N : ModuleCat.{v} B)
    (c : SingleObj Bᵐᵒᵖ) (m : ((singleObjOf A B M).sliceRight d).obj.obj (op (op c)))
    (n : ((moduleCatEquivModCat B).functor.obj N).obj.obj (op c)) :
    (tensorObjSliceRightSingleObjOfIso A B M d N).hom (ModCat.tmul c m n) =
      BalancedTensorProduct.tmul ℤ B (M := M) (N := N) m n :=
  -- The first factor of the composite acts on pure tensors by the identity of `M`.
  (congrArg (ModuleCat.tensorObjSingleObjIso (ModuleCat.of Bᵐᵒᵖ M) N).hom
    (ModCat.tensor_map_app_tmul (singleObjOfSliceRightIso A B M d).hom _ c m n)).trans
    ((ModuleCat.tensorObjSingleObjIso_hom_tmul (ModuleCat.of Bᵐᵒᵖ M) c _ n).trans
      (congrArg (fun x : M ↦ BalancedTensorProduct.tmul ℤ B (N := N) x n)
        (singleObjOfSliceRightIso_hom_hom_app_apply A B M d _ m)))

/-- The inverse of `tensorObjSliceRightSingleObjOfIso` sends `m ⊗ n` to `m ⊗ n` in the coend. -/
@[simp]
theorem tensorObjSliceRightSingleObjOfIso_inv_tmul (d : SingleObj Aᵐᵒᵖ) (N : ModuleCat.{v} B)
    (m : M) (n : N) :
    (tensorObjSliceRightSingleObjOfIso A B M d N).inv (BalancedTensorProduct.tmul ℤ B m n) =
      ModCat.tmul (SingleObj.star _) m n :=
  (congrArg (tensorObjSliceRightSingleObjOfIso A B M d N).inv
    (tensorObjSliceRightSingleObjOfIso_hom_tmul A B M d N _ m n)).symm.trans
    (Iso.hom_inv_id_apply _ _)

end Slice

variable (A : Type u₁) [Ring A] (B : Type u₂) [Ring B] (C : Type u₃) [Ring C] [Small.{v} B]
  (Q : Type v) [AddCommGroup Q] [Module A Q] [Module Bᵐᵒᵖ Q] [SMulCommClass A Bᵐᵒᵖ Q]
  (P : Type v) [AddCommGroup P] [Module B P] [Module Cᵐᵒᵖ P] [SMulCommClass B Cᵐᵒᵖ P]

/-- The value of `singleObjOf A B Q ⊗ singleObjOf B C P` at the unique pair of objects. -/
private noncomputable abbrev tensorEval : AddCommGrpCat.{v} :=
  ((tensor.obj (singleObjOf A B Q)).obj (singleObjOf B C P)).eval (SingleObj.star _)
    (SingleObj.star _)

/-- The value of `singleObjOf A B Q ⊗ singleObjOf B C P` is the balanced tensor product `Q ⊗_B P`:
it is the coend tensor product of the right slice of `singleObjOf A B Q`, the right `B`-module
`Q`, with the left slice of `singleObjOf B C P`, the left `B`-module `P`. -/
private noncomputable def tensorEvalAddEquiv :
    tensorEval A B C Q P ≃+ BalancedTensorProduct ℤ B Q P :=
  (eqToIso (tensor_eval _ _ _ _) ≪≫
    (ModCat.tensor.obj _).mapIso (singleObjOfSliceLeftIso B C P (SingleObj.star _)) ≪≫
    tensorObjSliceRightSingleObjOfIso A B Q (SingleObj.star _)
      (ModuleCat.of B P)).addCommGroupIsoToAddEquiv

private theorem tensorEvalAddEquiv_tmul (q : Q) (p : P) :
    tensorEvalAddEquiv A B C Q P (Bimod.tmul (singleObjOf A B Q) (singleObjOf B C P)
      (SingleObj.star _) (SingleObj.star _) (SingleObj.star _) q p) =
        BalancedTensorProduct.tmul ℤ B q p := by
  -- The three factors send `q ⊗ p` to the coend pure tensor, apply the identity of `P` to the
  -- second entry, and send the coend pure tensor to `q ⊗ p`.
  rw [tensorEvalAddEquiv, Iso.addCommGroupIsoToAddEquiv_apply, Iso.trans_hom, Iso.trans_hom,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, eqToIso.hom, Functor.mapIso_hom,
    tensor_eval_tmul (singleObjOf A B Q) (singleObjOf B C P) (SingleObj.star _) (SingleObj.star _)
      (SingleObj.star _) q p,
    ModCat.tensor_obj_map_tmul ((singleObjOf A B Q).sliceRight (SingleObj.star _))
      (singleObjOfSliceLeftIso B C P (SingleObj.star _)).hom (SingleObj.star _) q p]
  -- `singleObjOfSliceLeftIso_hom_hom_app_apply` cannot rewrite the second entry, since `q` is
  -- typed as an element of `Q` rather than of the value of the right slice, so the motive is not
  -- type-correct; the remaining step is that lemma under `ModCat.tmul`.
  exact (congrArg (fun y ↦ (tensorObjSliceRightSingleObjOfIso A B Q _ (ModuleCat.of B P)).hom
      (ModCat.tmul (SingleObj.star _) q y))
      (singleObjOfSliceLeftIso_hom_hom_app_apply B C P (SingleObj.star _) _ p)).trans
    (tensorObjSliceRightSingleObjOfIso_hom_tmul A B Q _ (ModuleCat.of B P) _ q p)

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule

/-- Under `tensorEvalAddEquiv`, the outer morphisms act by the outer actions of `A` and `Cᵐᵒᵖ` on
`Q ⊗_B P`. -/
private theorem tensorEvalAddEquiv_obj_map (a : A) (c : Cᵐᵒᵖ) (x : tensorEval A B C Q P) :
    tensorEvalAddEquiv A B C Q P (((tensor.obj (singleObjOf A B Q)).obj (singleObjOf B C P)).obj.map
      (LinearTensor.tmul (k := ℤ) (X := SingleObj.star Aᵐᵒᵖ) (X' := SingleObj.star Aᵐᵒᵖ)
        (MulOpposite.op a) (Quiver.Hom.op (X := SingleObj.star Cᵐᵒᵖ)
          (Y := SingleObj.star Cᵐᵒᵖ) c)).op x) =
      a • c • tensorEvalAddEquiv A B C Q P x := by
  induction x using tensorEval_induction_on with
  | zero => rw [map_zero, map_zero, smul_zero, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | neg x hx => simp only [map_neg, hx, smul_neg]
  | pure c' q p =>
    -- The two outer morphisms act on the two factors of a pure tensor, by `a` and by `c`; the
    -- values of the two bimodules are `Q` and `P` at every pair of objects.
    let q₀ : Q := q
    let p₀ : P := p
    have key := tensor_obj_obj_map_tmul (singleObjOf A B Q) (singleObjOf B C P)
      (d := SingleObj.star _) (d' := SingleObj.star _) (e := SingleObj.star _)
      (e' := SingleObj.star _) (MulOpposite.op a) c' c q p
    refine (congrArg (tensorEvalAddEquiv A B C Q P) key).trans <|
      (tensorEvalAddEquiv_tmul A B C Q P _ _).trans <|
      (congrArg₂ (BalancedTensorProduct.tmul ℤ B (M := Q) (N := P))
        (singleObjOf_obj_map_tmul_id_apply A B Q a q₀)
        (singleObjOf_obj_map_id_tmul_apply B C P c p₀)).trans ?_
    exact (BalancedTensorProduct.smul_tmul_left A a q₀ (c • p₀)).symm.trans <|
      congrArg (a • ·) <| (BalancedTensorProduct.smul_tmul_right Cᵐᵒᵖ c q₀ p₀).symm.trans <|
        congrArg (c • ·) (tensorEvalAddEquiv_tmul A B C Q P q₀ p₀).symm

/-- **The tensor product of bimodules over one-object categories is the balanced tensor
product.** For an `(A, B)`-bimodule `Q` and a `(B, C)`-bimodule `P`, the tensor product over
`SingleObj Bᵐᵒᵖ` of the bimodules `singleObjOf A B Q` and `singleObjOf B C P` is
`singleObjOf A C (Q ⊗_B P)`, where `A` acts on `Q ⊗_B P` through `Q` and `Cᵐᵒᵖ` through `P`. -/
noncomputable def tensorSingleObjOfIso :
    letI := BalancedTensorProduct.leftModule (k := ℤ) (A := B) (M := Q) (N := P) A
    letI := BalancedTensorProduct.rightModule (k := ℤ) (A := B) (M := Q) (N := P) Cᵐᵒᵖ
    haveI := BalancedTensorProduct.outerSMulCommClass (k := ℤ) (A := B) (M := Q) (N := P) A Cᵐᵒᵖ
    (tensor.obj (singleObjOf A B Q)).obj (singleObjOf B C P) ≅
      singleObjOf A C (BalancedTensorProduct ℤ B Q P) :=
  haveI := BalancedTensorProduct.outerSMulCommClass (k := ℤ) (A := B) (M := Q) (N := P) A Cᵐᵒᵖ
  isoSingleObjOf _ (tensorEvalAddEquiv A B C Q P) (tensorEvalAddEquiv_obj_map A B C Q P)

/-- `tensorSingleObjOfIso` sends the class of `q ⊗ p` to `q ⊗ p`. -/
@[simp]
theorem tensorSingleObjOfIso_hom_hom_app_tmul (q : Q) (p : P) :
    haveI := BalancedTensorProduct.outerSMulCommClass (k := ℤ) (A := B) (M := Q) (N := P) A Cᵐᵒᵖ
    (tensorSingleObjOfIso A B C Q P).hom.hom.app (op ⟨SingleObj.star _, op (SingleObj.star _)⟩)
      (Bimod.tmul (singleObjOf A B Q) (singleObjOf B C P) (SingleObj.star _) (SingleObj.star _)
        (SingleObj.star _) q p) = BalancedTensorProduct.tmul ℤ B q p :=
  haveI := BalancedTensorProduct.outerSMulCommClass (k := ℤ) (A := B) (M := Q) (N := P) A Cᵐᵒᵖ
  (isoSingleObjOf_hom_hom_app_apply _ _ _ _).trans (tensorEvalAddEquiv_tmul A B C Q P q p)

/-- The inverse of `tensorSingleObjOfIso` sends `q ⊗ p` to the class of `q ⊗ p`. -/
@[simp]
theorem tensorSingleObjOfIso_inv_hom_app_tmul (q : Q) (p : P) :
    haveI := BalancedTensorProduct.outerSMulCommClass (k := ℤ) (A := B) (M := Q) (N := P) A Cᵐᵒᵖ
    (tensorSingleObjOfIso A B C Q P).inv.hom.app (op ⟨SingleObj.star _, op (SingleObj.star _)⟩)
      (BalancedTensorProduct.tmul ℤ B q p) =
        Bimod.tmul (singleObjOf A B Q) (singleObjOf B C P) (SingleObj.star _) (SingleObj.star _)
          (SingleObj.star _) q p :=
  haveI := BalancedTensorProduct.outerSMulCommClass (k := ℤ) (A := B) (M := Q) (N := P) A Cᵐᵒᵖ
  (isoSingleObjOf_inv_hom_app_apply _ _ _ _).trans
    ((tensorEvalAddEquiv A B C Q P).symm_apply_eq.2 (tensorEvalAddEquiv_tmul A B C Q P q p).symm)

end TauCeti.ModCat.Bimod
