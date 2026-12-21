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

The value of the tensor product at the unique pair of objects is the coend of
`(d, d') ↦ Q ⊗ P` over the one-object category of `Bᵐᵒᵖ`, that is, `Q ⊗ P` modulo the relations
`q • b ⊗ p = q ⊗ b • p`, which is how `Q ⊗_B P` is defined; the comparison is built from the
universal properties `TauCeti.ModCat.Bimod.tensorEvalDesc` and
`TauCeti.BalancedTensorProduct.liftAddHom`, and the outer actions are matched by
`TauCeti.ModCat.Bimod.nonempty_iso_singleObjOf`.

## Main results

* `TauCeti.ModCat.Bimod.nonempty_tensor_singleObjOf_iso`: the bimodule isomorphism
  `singleObjOf A B Q ⊗ singleObjOf B C P ≅ singleObjOf A C (Q ⊗_B P)`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §2, pp. 13–15: the
  tensor product of bimodules over additive categories.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.ModCat.Bimod

universe u₁ u₂ u₃ v

section Actions

variable {A : Type u₁} [Ring A] {B : Type u₂} [Ring B] {M : Type v} [AddCommGroup M] [Module A M]
  [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- In `singleObjOf A B M`, the tensor of `op a` with an identity acts by `a`. -/
private theorem singleObjOf_obj_map_tmul_id_apply (a : A) (m : M) :
    (singleObjOf A B M).obj.map (LinearTensor.tmul (k := ℤ) (X := SingleObj.star Aᵐᵒᵖ)
      (X' := SingleObj.star Aᵐᵒᵖ) (MulOpposite.op a) (𝟙 (op (SingleObj.star Bᵐᵒᵖ)))).op m =
      a • m :=
  singleObjOf_sliceLeft_obj_map_apply A B M _
    (Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ) (Y := SingleObj.star Aᵐᵒᵖ) (MulOpposite.op a)) m

/-- In `singleObjOf A B M`, the tensor of an identity with `b` acts by `b`. -/
private theorem singleObjOf_obj_map_id_tmul_apply (b : Bᵐᵒᵖ) (m : M) :
    (singleObjOf A B M).obj.map (LinearTensor.tmul (k := ℤ) (𝟙 (SingleObj.star Aᵐᵒᵖ))
      (Quiver.Hom.op (X := SingleObj.star Bᵐᵒᵖ) (Y := SingleObj.star Bᵐᵒᵖ) b)).op m = b • m :=
  singleObjOf_sliceRight_obj_map_apply A B M _
    (Quiver.Hom.op (Quiver.Hom.op (X := SingleObj.star Bᵐᵒᵖ) (Y := SingleObj.star Bᵐᵒᵖ) b)) m

end Actions

variable (A : Type u₁) [Ring A] (B : Type u₂) [Ring B] (C : Type u₃) [Ring C] [Small.{v} B]
  (Q : Type v) [AddCommGroup Q] [Module A Q] [Module Bᵐᵒᵖ Q] [SMulCommClass A Bᵐᵒᵖ Q]
  (P : Type v) [AddCommGroup P] [Module B P] [Module Cᵐᵒᵖ P] [SMulCommClass B Cᵐᵒᵖ P]

/-- The value of `singleObjOf A B Q ⊗ singleObjOf B C P` at the unique pair of objects. -/
private noncomputable abbrev tensorEval : AddCommGrpCat.{v} :=
  ((tensor.obj (singleObjOf A B Q)).obj (singleObjOf B C P)).eval (SingleObj.star _)
    (SingleObj.star _)

/-- The comparison sends the class of `q ⊗ p` to `q ⊗ p`. It is well defined since a morphism `b`
of the middle category acts on `q` by `op (unop b)` and on `p` by `unop b`. -/
private noncomputable def tensorEvalToBalanced :
    tensorEval A B C Q P ⟶ AddCommGrpCat.of (BalancedTensorProduct ℤ B Q P) :=
  tensorEvalDesc (fun _ ↦ BalancedTensorProduct.mk ℤ B (M := Q) (N := P))
    fun _ _ b (q : Q) (p : P) ↦
      (BalancedTensorProduct.mk_apply ℤ B (M := Q) (N := P) _ p).trans <|
        (congrArg (fun x : Q ↦ BalancedTensorProduct.tmul ℤ B x p)
          (singleObjOf_obj_map_id_tmul_apply (A := A) b q)).trans <|
        (BalancedTensorProduct.balance ℤ B (MulOpposite.unop b) q p).trans <|
        (congrArg (BalancedTensorProduct.tmul ℤ B (N := P) q)
          (singleObjOf_obj_map_tmul_id_apply (B := C) (MulOpposite.unop b) p).symm).trans
          (BalancedTensorProduct.mk_apply ℤ B (M := Q) (N := P) q _).symm

private theorem tensorEvalToBalanced_tmul (q : Q) (p : P) :
    tensorEvalToBalanced A B C Q P (Bimod.tmul (singleObjOf A B Q) (singleObjOf B C P)
      (SingleObj.star _) (SingleObj.star _) (SingleObj.star _) q p) =
        BalancedTensorProduct.tmul ℤ B q p :=
  (tensorEvalDesc_tmul (M := singleObjOf A B Q) (N := singleObjOf B C P) (d := SingleObj.star _)
    (e := SingleObj.star _) (A := AddCommGrpCat.of (BalancedTensorProduct ℤ B Q P))
    (fun _ ↦ BalancedTensorProduct.mk ℤ B (M := Q) (N := P)) _ (SingleObj.star _) q p).trans
    (BalancedTensorProduct.mk_apply ℤ B q p)

/-- The inverse comparison sends `q ⊗ p` to the class of `q ⊗ p`. -/
private noncomputable def balancedToTensorEval :
    BalancedTensorProduct ℤ B Q P →+ tensorEval A B C Q P :=
  let Q' := singleObjOf A B Q
  let P' := singleObjOf B C P
  let s₁ := SingleObj.star Aᵐᵒᵖ
  let s₂ := SingleObj.star Bᵐᵒᵖ
  let s₃ := SingleObj.star Cᵐᵒᵖ
  BalancedTensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun q ↦ AddMonoidHom.mk' (Bimod.tmul Q' P' s₁ s₂ s₃ q)
      (Bimod.tmul_add Q' P' s₁ s₂ s₃ q)) fun q q' ↦ AddMonoidHom.ext fun p ↦
        Bimod.add_tmul Q' P' s₁ s₂ s₃ q q' p) fun b q p ↦
    ((congrArg (fun x : Q ↦ Bimod.tmul Q' P' s₁ s₂ s₃ x p)
      (singleObjOf_obj_map_id_tmul_apply (A := A) (MulOpposite.op b) q)).symm.trans
      (Bimod.tmul_balance Q' P' s₁ (MulOpposite.op b : s₂ ⟶ s₂) s₃ q p)).trans
      (congrArg (Bimod.tmul Q' P' s₁ s₂ s₃ q) (singleObjOf_obj_map_tmul_id_apply (B := C) b p))

private theorem balancedToTensorEval_tmul (q : Q) (p : P) :
    balancedToTensorEval A B C Q P (BalancedTensorProduct.tmul ℤ B q p) =
      Bimod.tmul (singleObjOf A B Q) (singleObjOf B C P) (SingleObj.star _) (SingleObj.star _)
        (SingleObj.star _) q p :=
  BalancedTensorProduct.liftAddHom_tmul _ _ q p

/-- The value of `singleObjOf A B Q ⊗ singleObjOf B C P` is the balanced tensor product
`Q ⊗_B P`. -/
private noncomputable def tensorEvalAddEquiv :
    tensorEval A B C Q P ≃+ BalancedTensorProduct ℤ B Q P where
  toFun := tensorEvalToBalanced A B C Q P
  invFun := balancedToTensorEval A B C Q P
  left_inv x := by
    induction x using tensorEval_induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | neg x hx => rw [map_neg, map_neg, hx]
    | pure c q p =>
      exact (congrArg _ (tensorEvalToBalanced_tmul A B C Q P q p)).trans
        (balancedToTensorEval_tmul A B C Q P q p)
  right_inv z := by
    induction z using BalancedTensorProduct.induction_on with
    | ht q p =>
      exact (congrArg _ (balancedToTensorEval_tmul A B C Q P q p)).trans
        (tensorEvalToBalanced_tmul A B C Q P q p)
    | ha x y hx hy => rw [map_add, map_add, hx, hy]
  map_add' := map_add (tensorEvalToBalanced A B C Q P).hom

private theorem tensorEvalAddEquiv_tmul (q : Q) (p : P) :
    tensorEvalAddEquiv A B C Q P (Bimod.tmul (singleObjOf A B Q) (singleObjOf B C P)
      (SingleObj.star _) (SingleObj.star _) (SingleObj.star _) q p) =
        BalancedTensorProduct.tmul ℤ B q p :=
  tensorEvalToBalanced_tmul A B C Q P q p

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
        (singleObjOf_obj_map_tmul_id_apply (B := B) a q₀)
        (singleObjOf_obj_map_id_tmul_apply (A := B) c p₀)).trans ?_
    exact (BalancedTensorProduct.smul_tmul_left A a q₀ (c • p₀)).symm.trans <|
      congrArg (a • ·) <| (BalancedTensorProduct.smul_tmul_right Cᵐᵒᵖ c q₀ p₀).symm.trans <|
        congrArg (c • ·) (tensorEvalAddEquiv_tmul A B C Q P q₀ p₀).symm

/-- **The tensor product of bimodules over one-object categories is the balanced tensor
product.** For an `(A, B)`-bimodule `Q` and a `(B, C)`-bimodule `P`, the tensor product over
`SingleObj Bᵐᵒᵖ` of the bimodules `singleObjOf A B Q` and `singleObjOf B C P` is
`singleObjOf A C (Q ⊗_B P)`, where `A` acts on `Q ⊗_B P` through `Q` and `Cᵐᵒᵖ` through `P`. -/
theorem nonempty_tensor_singleObjOf_iso :
    letI := BalancedTensorProduct.leftModule (k := ℤ) (A := B) (M := Q) (N := P) A
    letI := BalancedTensorProduct.rightModule (k := ℤ) (A := B) (M := Q) (N := P) Cᵐᵒᵖ
    haveI := BalancedTensorProduct.outerSMulCommClass (k := ℤ) (A := B) (M := Q) (N := P) A Cᵐᵒᵖ
    Nonempty ((tensor.obj (singleObjOf A B Q)).obj (singleObjOf B C P) ≅
      singleObjOf A C (BalancedTensorProduct ℤ B Q P)) :=
  haveI := BalancedTensorProduct.outerSMulCommClass (k := ℤ) (A := B) (M := Q) (N := P) A Cᵐᵒᵖ
  nonempty_iso_singleObjOf _ (tensorEvalAddEquiv A B C Q P) (tensorEvalAddEquiv_obj_map A B C Q P)

end TauCeti.ModCat.Bimod
