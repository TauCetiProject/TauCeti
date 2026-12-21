/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.CategoryTheory.Preadditive.ModCat.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.Opposite
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Linear
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Functor
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.HomRight

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Swap
import all TauCeti.LinearAlgebra.TensorProduct.Balanced.HomRight
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic

/-!
# The balanced tensor product as a one-object coend

The left and right modules over a ring `A` give a contravariant and a covariant additive
functor on `SingleObj Aᵐᵒᵖ`. Their coend tensor is isomorphic to the balanced tensor
product over `A` formed over `ℤ`. The isomorphism is natural in both factors and
identifies the two classes of a pure tensor. Consequently `f ⊗_A N` is injective exactly when
the corresponding morphism of coend tensors is a monomorphism
(`ModuleCat.mono_tensor_map_app_iff_injective_rTensor`).

The presentation of the tensor product of functors by balancing along morphisms is due
to Mitchell, *Rings with several objects*, §6, pp. 26–27. For the one-object category,
the two actions in those relations are the two module actions given by
`moduleCatMulOppositeEquivModCatOp` and `moduleCatEquivModCat`.

For an algebra `A` over a commutative ring `R`, the same comparison identifies the underlying
abelian group of the `R`-module `M ⊗_A N` with the coend tensor
(`TauCeti.BalancedTensorProduct.tensorObjForgetIso`), naturally in both modules
(`TauCeti.BalancedTensorProduct.functorForgetIso`). Since the coend tensor with a fixed module is a
left adjoint, it follows that `M ⊗_A -` is right exact. Both sides are `R`-linear in the left
module, `SingleObj Aᵐᵒᵖ` being `R`-linear, so this comparison is an isomorphism of `R`-modules: the
`R`-module `M ⊗_A N` is the `R`-linear coend tensor `ModCat.linearTensor R`
(`TauCeti.BalancedTensorProduct.functorLinearIso`).

Over the opposite category `(SingleObj Aᵐᵒᵖ)ᵒᵖ`, a right `Aᵐᵒᵖ`-module `P`, which is a left
`A`-module through `RingEquiv.opOp A`, and a left `Aᵐᵒᵖ`-module `M` have coend tensor product the
balanced tensor product `P ⊗_{Aᵐᵒᵖ} M` (`ModuleCat.tensorObjSingleObjOpIso`): swapping the factors
of the coend tensor (`TauCeti.ModCat.tensorObjSwapIso`) returns to `SingleObj Aᵐᵒᵖ`, where the
coend tensor is `M ⊗_A P`, and reversing the factors
(`TauCeti.BalancedTensorProduct.reverseEquiv`) gives `P ⊗_{Aᵐᵒᵖ} M`. Naturally in both modules,
this identifies the underlying abelian group of the `R`-module `P ⊗_{Aᵐᵒᵖ} M` with the coend
tensor over `(SingleObj Aᵐᵒᵖ)ᵒᵖ` (`TauCeti.BalancedTensorProduct.functorOpForgetIso`).

For a left `A`-module `N` and an `R`-module `E`, the right module `Hom_R(N, E)`
(`TauCeti.BalancedTensorProduct.homRight`) corresponds over `SingleObj Aᵐᵒᵖ` to the dual
`ModCat.dual R E` of the module corresponding to `N`, whose value is `Hom_R(N, E)` with
precomposition on morphisms (`TauCeti.BalancedTensorProduct.homRightSingleObjIso`). For `R = ℤ`
and `E = ℚ ⧸ ℤ`, composed with the identification of `Hom_ℤ(N, ℚ ⧸ ℤ)` with the character module
`N⁺`, this recovers `ModuleCat.dualSingleObjIso`.
-/

public section

open CategoryTheory TauCeti

universe u v t

namespace ModuleCat

open BalancedTensorProduct (balance lift lift_tmul mk mk_apply tmul)

variable {A : Type u} [Ring A] {M : ModuleCat.{v} Aᵐᵒᵖ} {N : ModuleCat.{v} A}

private abbrev rightFunctor (M : ModuleCat.{v} Aᵐᵒᵖ) :=
  (moduleCatMulOppositeEquivModCatOp A).functor.obj M

private abbrev leftFunctor (N : ModuleCat.{v} A) :=
  (moduleCatEquivModCat A).functor.obj N

private theorem rightFunctor_map_apply {X Y : SingleObj Aᵐᵒᵖ} (f : X ⟶ Y)
    (m : (rightFunctor M).obj.obj (Opposite.op (Opposite.op X))) :
    (rightFunctor M).obj.map f.op.op m = SMul.smul (M := Aᵐᵒᵖ) (α := M) f m := by
  rw [moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map]
  -- The functor value is definitionally the underlying group of `M`.
  exact (AddCommGrpCat.ofHom_apply _ (m : M)).trans
    (DistribSMul.toAddMonoidHom_apply (M := Aᵐᵒᵖ) M f (m : M))

private theorem leftFunctor_map_apply {X Y : SingleObj Aᵐᵒᵖ} (f : X ⟶ Y)
    (n : (leftFunctor N).obj.obj (Opposite.op Y)) :
    (leftFunctor N).obj.map f.op n = SMul.smul (M := A) (α := N) (MulOpposite.unop f) n := by
  rw [moduleCatEquivModCat_functor_obj_obj_map]
  -- The functor value is definitionally the underlying group of `N`.
  exact (AddCommGrpCat.ofHom_apply _ (n : N)).trans
    (DistribSMul.toAddMonoidHom_apply N (MulOpposite.unop f) (n : N))

private theorem rightFunctor_map_hom_app_apply {M' : ModuleCat.{v} Aᵐᵒᵖ} (f : M ⟶ M')
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) (m : (rightFunctor M).obj.obj X) :
    ((moduleCatMulOppositeEquivModCatOp A).functor.map f).hom.app X m = f.hom (m : M) := by
  rw [moduleCatMulOppositeEquivModCatOp_functor_map_hom_app]
  exact (AddCommGrpCat.ofHom_apply f.hom.toAddMonoidHom (m : M)).trans
    (congrFun (LinearMap.toAddMonoidHom_coe f.hom) (m : M))

private theorem leftFunctor_map_hom_app_apply {N' : ModuleCat.{v} A} (g : N ⟶ N')
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (n : (leftFunctor N).obj.obj X) :
    ((moduleCatEquivModCat A).functor.map g).hom.app X n = g.hom (n : N) := by
  rw [moduleCatEquivModCat_functor_map_hom_app]
  exact (AddCommGrpCat.ofHom_apply g.hom.toAddMonoidHom (n : N)).trans
    (congrFun (LinearMap.toAddMonoidHom_coe g.hom) (n : N))

variable [Small.{v} A]

private noncomputable def fromCoend :
    ModCat.tensorObj (rightFunctor M) (leftFunctor N) ⟶
      AddCommGrpCat.of (BalancedTensorProduct ℤ A M N) :=
  ModCat.tensorDesc (fun _ ↦ mk ℤ A (M := M) (N := N)) fun {_ _} f m n ↦ by
    rw [rightFunctor_map_apply, leftFunctor_map_apply]
    -- The functor values are definitionally the underlying groups of `M` and `N`.
    let x : M := m
    let y : N := n
    have h := balance ℤ A (MulOpposite.unop f) x y
    rw [MulOpposite.op_unop, ← mk_apply, ← mk_apply] at h
    exact h

private noncomputable def toCoend :
    AddCommGrpCat.of (BalancedTensorProduct ℤ A M N) ⟶
      ModCat.tensorObj (rightFunctor M) (leftFunctor N) := by
  let b : M →ₗ[ℤ] N →ₗ[ℤ] ModCat.tensorObj (rightFunctor M) (leftFunctor N) :=
    ModCat.tmulLinear (G := rightFunctor M) (F := leftFunctor N) (SingleObj.star Aᵐᵒᵖ)
  refine AddCommGrpCat.ofHom (lift b (fun a m n ↦ ?_)).toAddMonoidHom
  let f : SingleObj.star Aᵐᵒᵖ ⟶ SingleObj.star Aᵐᵒᵖ := MulOpposite.op a
  have h := ModCat.tmul_balance (G := rightFunctor M) (F := leftFunctor N) f m n
  rw [rightFunctor_map_apply (M := M) f m, leftFunctor_map_apply (N := N) f n] at h
  simp only [f, MulOpposite.unop_op] at h
  exact h

private theorem fromCoend_tmul (X : SingleObj Aᵐᵒᵖ) (m : M) (n : N) :
    fromCoend (ModCat.tmul X m n) = tmul ℤ A m n := by
  unfold fromCoend
  exact (ModCat.tensorDesc_tmul (G := rightFunctor M) (F := leftFunctor N)
    (A := AddCommGrpCat.of (BalancedTensorProduct ℤ A M N))
    (fun _ ↦ mk ℤ A (M := M) (N := N)) _ X m n).trans (mk_apply ℤ A m n)

private theorem toCoend_tmul (m : M) (n : N) :
    toCoend (tmul ℤ A m n) = ModCat.tmul (SingleObj.star Aᵐᵒᵖ) m n := by
  dsimp only [toCoend]
  -- The lift uses the underlying module carriers. Matching the application rule
  -- needs `erw` to unfold the one-object functor values.
  erw [AddCommGrpCat.ofHom_apply, LinearMap.toAddMonoidHom_coe, lift_tmul]
  -- The bilinear map lifted by `toCoend` is the definition of `ModCat.tmul`.
  rfl

/-- The tensor over a one-object category is the balanced tensor product of the
corresponding right and left modules over the ring, with ground ring `ℤ`. -/
noncomputable def tensorObjSingleObjIso (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ModCat.tensorObj ((moduleCatMulOppositeEquivModCatOp A).functor.obj M)
        ((moduleCatEquivModCat A).functor.obj N) ≅
      AddCommGrpCat.of (BalancedTensorProduct ℤ A M N) where
  hom := fromCoend
  inv := toCoend
  hom_inv_id := ModCat.tensorObj_hom_ext fun X m n ↦ by
    obtain rfl : X = SingleObj.star Aᵐᵒᵖ := Subsingleton.elim _ _
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply]
    exact (congrArg (fun z ↦ toCoend (M := M) (N := N) z)
      (fromCoend_tmul (SingleObj.star Aᵐᵒᵖ) (m : M) (n : N))).trans (toCoend_tmul m n)
  inv_hom_id := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply BalancedTensorProduct.hom_ext
    intro m n
    have h : (toCoend ≫ fromCoend) (tmul ℤ A m n) =
        (𝟙 (AddCommGrpCat.of (BalancedTensorProduct ℤ A M N))) (tmul ℤ A m n) := by
      simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply]
      exact (congrArg (fun z ↦ fromCoend (M := M) (N := N) z) (toCoend_tmul m n)).trans
        (fromCoend_tmul (SingleObj.star Aᵐᵒᵖ) m n)
    -- The quotient's integer module structure is definitionally its canonical one.
    exact (congrFun (AddMonoidHom.coe_toIntLinearMap _) _).trans
      (h.trans (congrFun (AddMonoidHom.coe_toIntLinearMap _) _).symm)

-- Apply the pure-tensor rules before simplifying the bundled group-morphism applications.
/-- The comparison sends a coend pure tensor to the balanced pure tensor. -/
@[simp↓]
theorem tensorObjSingleObjIso_hom_tmul (M : ModuleCat.{v} Aᵐᵒᵖ) {N : ModuleCat.{v} A}
    (X : SingleObj Aᵐᵒᵖ) (m : M) (n : N) :
    (tensorObjSingleObjIso M N).hom (ModCat.tmul X m n) = tmul ℤ A m n :=
  fromCoend_tmul X m n

/-- The inverse comparison sends a balanced pure tensor to the coend pure tensor at the
unique object. -/
@[simp↓]
theorem tensorObjSingleObjIso_inv_tmul (M : ModuleCat.{v} Aᵐᵒᵖ) {N : ModuleCat.{v} A}
    (m : M) (n : N) :
    (tensorObjSingleObjIso M N).inv (tmul ℤ A m n) =
      ModCat.tmul (SingleObj.star Aᵐᵒᵖ) m n :=
  toCoend_tmul m n

/-- Comparing the tensor products commutes with applying module maps in both factors. -/
theorem tensorObjSingleObjIso_naturality (M : ModuleCat.{v} Aᵐᵒᵖ)
    {M' : ModuleCat.{v} Aᵐᵒᵖ} {N N' : ModuleCat.{v} A} (f : M ⟶ M') (g : N ⟶ N') :
    (ModCat.tensor.map ((moduleCatMulOppositeEquivModCatOp A).functor.map f)).app
        ((moduleCatEquivModCat A).functor.obj N) ≫
      (ModCat.tensor.obj ((moduleCatMulOppositeEquivModCatOp A).functor.obj M')).map
        ((moduleCatEquivModCat A).functor.map g) ≫
      (tensorObjSingleObjIso M' N').hom =
    (tensorObjSingleObjIso M N).hom ≫ AddCommGrpCat.ofHom
      (BalancedTensorProduct.map (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)
        (fun a m ↦ by simpa only [LinearMap.restrictScalars_apply] using
          f.hom.map_smul (MulOpposite.op a) m)
        (fun a n ↦ by simpa only [LinearMap.restrictScalars_apply] using
          g.hom.map_smul a n)).toAddMonoidHom := by
  apply ModCat.tensorObj_hom_ext
  intro X m n
  simp only [CategoryTheory.comp_apply]
  -- Evaluate the coend maps while their functor-value arguments still have their original types.
  rw [ModCat.tensor_map_app_tmul, ModCat.tensor_obj_map_tmul]
  rw [AddCommGrpCat.ofHom_apply, LinearMap.toAddMonoidHom_coe]
  simp only [rightFunctor_map_hom_app_apply, leftFunctor_map_hom_app_apply]
  -- Instantiate the pure-tensor equations with the underlying module elements.
  rw [M'.tensorObjSingleObjIso_hom_tmul X (f.hom (m : M)) (g.hom (n : N)),
    M.tensorObjSingleObjIso_hom_tmul X (m : M) (n : N)]
  exact (BalancedTensorProduct.map_tmul (A := A) (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)
    _ _ (m : M) (n : N)).symm

/-- Tensoring a map `f` of right modules with a left module `N` is injective exactly when the
corresponding morphism of coend tensor products over `SingleObj Aᵐᵒᵖ` is a monomorphism. -/
theorem mono_tensor_map_app_iff_injective_rTensor {M M' : ModuleCat.{v} Aᵐᵒᵖ} (f : M ⟶ M')
    (N : ModuleCat.{v} A) :
    Mono ((ModCat.tensor.map ((moduleCatMulOppositeEquivModCatOp A).functor.map f)).app
        ((moduleCatEquivModCat A).functor.obj N)) ↔
      Function.Injective (BalancedTensorProduct.rTensor ℤ N f.hom) := by
  have h := tensorObjSingleObjIso_naturality M f (𝟙 N)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [← mono_comp_iff_of_mono _ (tensorObjSingleObjIso M' N).hom, h, mono_comp_iff_of_isIso,
    AddCommGrpCat.mono_iff_injective]
  -- Both maps send `m ⊗ n` to `f m ⊗ n`.
  convert Iff.rfl using 3
  funext z
  induction z using BalancedTensorProduct.induction_on with
  | ht m n => simp
  | ha x y hx hy => rw [map_add, map_add, hx, hy]

section Opposite

variable (A)

omit [Small.{v} A] in
/-- On the left `A`-module obtained from a right `Aᵐᵒᵖ`-module through `RingEquiv.opOp A`, the
action of `op (op a)` is that of `a`. -/
private theorem restrictScalars_opOp_smul (P : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ) (a : A)
    (p : (restrictScalars.{v} (RingEquiv.opOp A).toRingHom).obj P) :
    MulOpposite.op (MulOpposite.op a) • p = a • p :=
  (restrictScalars.smul_def _ a p).symm

/-- The coend tensor product over `(SingleObj Aᵐᵒᵖ)ᵒᵖ` of the modules given by a right
`Aᵐᵒᵖ`-module `P` and a left `Aᵐᵒᵖ`-module `M` is the balanced tensor product `P ⊗_{Aᵐᵒᵖ} M` over
`ℤ`: swap the factors back to `SingleObj Aᵐᵒᵖ`, compare with `M ⊗_A P` there, and reverse the
factors of the balanced tensor product. -/
noncomputable def tensorObjSingleObjOpIso (P : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ) (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (ModCat.tensor.obj ((ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor.obj
        ((moduleCatEquivModCat.{v} A).functor.obj
          ((restrictScalars.{v} (RingEquiv.opOp A).toRingHom).obj P)))).obj
        ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) ≅
      AddCommGrpCat.of (BalancedTensorProduct ℤ Aᵐᵒᵖ P M) :=
  (ModCat.tensorObjSwapIso _ _).symm ≪≫ tensorObjSingleObjIso M _ ≪≫
    (BalancedTensorProduct.reverseEquiv ℤ A
      (restrictScalars_opOp_smul A P)).toAddEquiv.toAddCommGrpIso

/-- The comparison sends the class of a pure tensor to the balanced pure tensor. -/
@[simp↓]
theorem tensorObjSingleObjOpIso_hom_tmul (P : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ) (M : ModuleCat.{v} Aᵐᵒᵖ)
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (p : P) (m : M) :
    (tensorObjSingleObjOpIso A P M).hom (ModCat.tmul X p m) =
      BalancedTensorProduct.tmul ℤ Aᵐᵒᵖ p m := by
  simp only [tensorObjSingleObjOpIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.comp_apply]
  -- The pure-tensor rules are stated for the module values of the one-object functors, which match
  -- the elements here only after unfolding the functors, hence `erw`.
  erw [ModCat.tensorObjSwapIso_inv_tmul, tensorObjSingleObjIso_hom_tmul]
  exact BalancedTensorProduct.reverseEquiv_tmul ℤ A (restrictScalars_opOp_smul A P) m p

/-- The inverse comparison sends a balanced pure tensor to the coend pure tensor at the
unique object. -/
@[simp↓]
theorem tensorObjSingleObjOpIso_inv_tmul (P : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ) (M : ModuleCat.{v} Aᵐᵒᵖ)
    (p : P) (m : M) :
    (tensorObjSingleObjOpIso A P M).inv (BalancedTensorProduct.tmul ℤ Aᵐᵒᵖ p m) =
      ModCat.tmul (Opposite.op (SingleObj.star Aᵐᵒᵖ)) p m := by
  rw [← tensorObjSingleObjOpIso_hom_tmul A P M (Opposite.op (SingleObj.star Aᵐᵒᵖ)) p m]
  exact Iso.hom_inv_id_apply _ _

/-- Comparing the tensor products commutes with applying module maps in both factors. -/
theorem tensorObjSingleObjOpIso_naturality {P P' : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ}
    {M M' : ModuleCat.{v} Aᵐᵒᵖ} (f : P ⟶ P') (g : M ⟶ M') :
    (ModCat.tensor.map ((ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor.map
        ((moduleCatEquivModCat.{v} A).functor.map
          ((restrictScalars.{v} (RingEquiv.opOp A).toRingHom).map f)))).app
        ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) ≫
      (ModCat.tensor.obj ((ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor.obj
        ((moduleCatEquivModCat.{v} A).functor.obj
          ((restrictScalars.{v} (RingEquiv.opOp A).toRingHom).obj P')))).map
        ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.map g) ≫
      (tensorObjSingleObjOpIso A P' M').hom =
    (tensorObjSingleObjOpIso A P M).hom ≫ AddCommGrpCat.ofHom
      (BalancedTensorProduct.map (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)
        (fun a p ↦ f.hom.map_smul (MulOpposite.op a) p)
        (fun a m ↦ g.hom.map_smul a m)).toAddMonoidHom := by
  apply ModCat.tensorObj_hom_ext
  intro X p m
  simp only [CategoryTheory.comp_apply]
  rw [ModCat.tensor_map_app_tmul, ModCat.tensor_obj_map_tmul]
  -- The mapped elements are `f p` and `g m` after unfolding the one-object functors.
  refine (tensorObjSingleObjOpIso_hom_tmul A P' M' X (f p) (g m)).trans
    ((BalancedTensorProduct.map_tmul (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)
      (fun a p ↦ f.hom.map_smul (MulOpposite.op a) p) (fun a m ↦ g.hom.map_smul a m) p m).symm.trans
      ?_)
  exact congrArg _ (tensorObjSingleObjOpIso_hom_tmul A P M X p m).symm

end Opposite

end ModuleCat

namespace TauCeti.BalancedTensorProduct

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A]

variable [Small.{v} A]

/-- The underlying abelian group of the balanced tensor product `M ⊗_A N`, formed over `R`, is
the coend tensor product of the functors on `SingleObj Aᵐᵒᵖ` given by `M` and `N`. -/
noncomputable def tensorObjForgetIso (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj (tensorObj R M N) ≅
      (ModCat.tensor.obj ((moduleCatMulOppositeEquivModCatOp A).functor.obj M)).obj
        ((moduleCatEquivModCat A).functor.obj N) :=
  tensorObjForgetIntIso R M N ≪≫ (ModuleCat.tensorObjSingleObjIso M N).symm

/-- The comparison sends a balanced pure tensor to the coend pure tensor at the unique object. -/
@[simp↓]
theorem tensorObjForgetIso_hom_tmul (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) (m : M)
    (n : N) :
    letI := moduleRight R M
    letI := moduleLeft R N
    (tensorObjForgetIso R M N).hom (tmul R A m n) = ModCat.tmul (SingleObj.star Aᵐᵒᵖ) m n := by
  let := moduleRight R M
  let := moduleLeft R N
  rw [tensorObjForgetIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.comp_apply,
    tensorObjForgetIntIso_hom_tmul]
  exact ModuleCat.tensorObjSingleObjIso_inv_tmul M m n

/-- The inverse comparison sends the coend pure tensor at the unique object to the balanced pure
tensor. -/
@[simp↓]
theorem tensorObjForgetIso_inv_tmul (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) (m : M)
    (n : N) :
    letI := moduleRight R M
    letI := moduleLeft R N
    (tensorObjForgetIso R M N).inv (ModCat.tmul (SingleObj.star Aᵐᵒᵖ) m n) = tmul R A m n := by
  let := moduleRight R M
  let := moduleLeft R N
  exact (congrArg (tensorObjForgetIso R M N).inv (tensorObjForgetIso_hom_tmul R M N m n)).symm.trans
    ((tensorObjForgetIso R M N).hom_inv_id_apply _)

variable (A) in
/-- The underlying abelian-group-valued balanced tensor product bifunctor, formed over `R`, is the
coend tensor product bifunctor over `SingleObj Aᵐᵒᵖ`, naturally in both modules. -/
noncomputable def functorForgetIso :
    functor.{v} R A ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      (moduleCatMulOppositeEquivModCatOp.{v} A).functor ⋙ ModCat.tensor ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{v} A).functor :=
  functorForgetIsoOfIntIso R _ ModuleCat.tensorObjSingleObjIso
    fun f g ↦ ModuleCat.tensorObjSingleObjIso_naturality _ f g

@[simp]
theorem functorForgetIso_hom_app_app (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((functorForgetIso R A).hom.app M).app N = (tensorObjForgetIso R M N).hom :=
  functorForgetIsoOfIntIso_hom_app_app R _ _ _ M N

@[simp]
theorem functorForgetIso_inv_app_app (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((functorForgetIso R A).inv.app M).app N = (tensorObjForgetIso R M N).inv :=
  functorForgetIsoOfIntIso_inv_app_app R _ _ _ M N

section Linear

open scoped TauCeti.ModCat ModuleCat.Algebra

/-- The component at a right module `M` of `functorLinearIso`, lifting that of
`functorForgetIso` to `R`-modules. -/
private noncomputable def functorLinearIsoApp (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (functor R A).obj M ≅ (moduleCatEquivModCat.{v} A).functor ⋙
      (ModCat.linearTensor R).obj ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) :=
  Functor.isoOfModuleCoeffIsoOfLinear ((functorForgetIso R A).app M ≪≫
    Functor.isoWhiskerLeft (moduleCatEquivModCat.{v} A).functor
      ((ModCat.linearTensorForgetIso R).app _).symm)

variable (A) in
/-- **The balanced tensor product is the `R`-linear one-object coend tensor product.** The
balanced tensor product bifunctor over `A`, valued in `R`-modules, is the `R`-linear coend tensor
product bifunctor `ModCat.linearTensor R` over `SingleObj Aᵐᵒᵖ`, naturally in both modules. Its
underlying maps are those of `functorForgetIso` (`functorLinearIso_hom_app_app_apply`). -/
noncomputable def functorLinearIso :
    functor.{v} R A ≅
      (moduleCatMulOppositeEquivModCatOp.{v} A).functor ⋙ ModCat.linearTensor R ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{v} A).functor :=
  NatIso.ofComponents (functorLinearIsoApp R) fun f ↦ by
      ext N z
      simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, functorLinearIsoApp,
        Functor.isoOfModuleCoeffIsoOfLinear_hom_app_apply, Iso.trans_hom,
        Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom, Iso.app_inv,
        ConcreteCategory.comp_apply, Iso.app_hom, Functor.comp_map,
        Functor.whiskeringLeft_obj_map]
      -- Both sides are the two sides of the naturality square of `functorForgetIso` at `f`, read
      -- through the identity comparisons `linearTensorForgetIso` and
      -- `linearTensor_flip_map_hom_apply`.
      exact (ModCat.linearTensorForgetIso_inv_app_app_apply R _ _ _).trans
        ((ConcreteCategory.congr_hom
          (NatTrans.congr_app ((functorForgetIso R A).hom.naturality f) N) z).trans
          ((ModCat.linearTensor_flip_map_hom_apply R _ _ _).symm.trans
            (congrArg _ (ModCat.linearTensorForgetIso_inv_app_app_apply R _ _ _).symm)))

/-- The `R`-linear comparison `functorLinearIso` has the underlying maps of `functorForgetIso`,
whose components are `tensorObjForgetIso`. -/
theorem functorLinearIso_hom_app_app_apply (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    (z : ((functor R A).obj M).obj N) :
    ((functorLinearIso R A).hom.app M).app N z = (tensorObjForgetIso R M N).hom z := by
  simp only [functorLinearIso, NatIso.ofComponents_hom_app, functorLinearIsoApp,
    Functor.isoOfModuleCoeffIsoOfLinear_hom_app_apply, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    functorForgetIso_hom_app_app]
  exact ModCat.linearTensorForgetIso_inv_app_app_apply R _ _ _

/-- The inverse of the `R`-linear comparison `functorLinearIso` has the underlying maps of the
inverse of `functorForgetIso`, whose components are the inverses of `tensorObjForgetIso`. -/
theorem functorLinearIso_inv_app_app_apply (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    (y : ((ModCat.linearTensor R).obj ((moduleCatMulOppositeEquivModCatOp A).functor.obj M)).obj
      ((moduleCatEquivModCat A).functor.obj N)) :
    ((functorLinearIso R A).inv.app M).app N y = (tensorObjForgetIso R M N).inv y := by
  simp only [functorLinearIso, NatIso.ofComponents_inv_app, functorLinearIsoApp,
    Functor.isoOfModuleCoeffIsoOfLinear_inv_app_apply, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Iso.symm_inv, Iso.app_inv, Iso.app_hom,
    functorForgetIso_inv_app_app]
  exact congrArg (tensorObjForgetIso R M N).inv
    (ModCat.linearTensorForgetIso_hom_app_app_apply (C := SingleObj Aᵐᵒᵖ) R _ _ y)

end Linear

variable (A) in
/-- The underlying abelian-group-valued balanced tensor product bifunctor over `Aᵐᵒᵖ`, formed over
`R`, is the coend tensor product bifunctor over `(SingleObj Aᵐᵒᵖ)ᵒᵖ`, naturally in both modules. A
right `Aᵐᵒᵖ`-module is regarded as a left `A`-module through `RingEquiv.opOp A`. -/
noncomputable def functorOpForgetIso :
    functor.{v} R Aᵐᵒᵖ ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).toRingHom ⋙
          (moduleCatEquivModCat.{v} A).functor ⋙
            (ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor) ⋙ ModCat.tensor ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatMulOppositeEquivModCatOp.{v} A).functor :=
  functorForgetIsoOfIntIso R _ (ModuleCat.tensorObjSingleObjOpIso A)
    fun f g ↦ ModuleCat.tensorObjSingleObjOpIso_naturality A f g

@[simp]
theorem functorOpForgetIso_hom_app_app (P : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ) (M : ModuleCat.{v} Aᵐᵒᵖ) :
    ((functorOpForgetIso R A).hom.app P).app M =
      (tensorObjForgetIntIso R P M).hom ≫ (ModuleCat.tensorObjSingleObjOpIso A P M).inv :=
  functorForgetIsoOfIntIso_hom_app_app R _ _ _ P M

@[simp]
theorem functorOpForgetIso_inv_app_app (P : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ) (M : ModuleCat.{v} Aᵐᵒᵖ) :
    ((functorOpForgetIso R A).inv.app P).app M =
      (ModuleCat.tensorObjSingleObjOpIso A P M).hom ≫ (tensorObjForgetIntIso R P M).inv :=
  functorForgetIsoOfIntIso_inv_app_app R _ _ _ P M

/-- The balanced tensor product `M ⊗_A -` is right exact: on underlying abelian groups it is the
coend tensor product with a module over `SingleObj Aᵐᵒᵖ`, which is a left adjoint. -/
instance (M : ModuleCat.{v} Aᵐᵒᵖ) : Limits.PreservesFiniteColimits ((functor.{v} R A).obj M) := by
  let U := forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}
  let e : (moduleCatEquivModCat.{v} A).functor ⋙
      ModCat.tensor.obj ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) ≅
        (functor R A).obj M ⋙ U :=
    ((functorForgetIso R A).app M).symm
  have := U.preservesFiniteColimits_of_preservesHomology
  have := Limits.reflectsFiniteColimits_of_reflectsIsomorphisms U
  have := Limits.preservesFiniteColimits_of_natIso e
  exact Limits.preservesFiniteColimits_of_reflects_of_preserves _ U

end TauCeti.BalancedTensorProduct

-- The comparison for `homRight` needs no `Small.{v} A`, so it is stated outside the namespace
-- block above, which assumes it.
namespace TauCeti.BalancedTensorProduct

noncomputable section HomRight

open Opposite MulOpposite

attribute [local instance] moduleLeft isScalarTower_moduleLeft homRightModule

variable {R : Type t} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
variable (N : ModuleCat.{v} A) (E : ModuleCat.{v} R)

/-- On the values of the module over `SingleObj Aᵐᵒᵖ` corresponding to `N`, the scalar action of
`R` induced by the source is that of `algebraMap R A`. -/
private theorem moduleObj_smul (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (r : R) (n : N) :
    HSMul.hSMul (β := ((moduleCatEquivModCat A).functor.obj N).moduleObj R X) r n = r • n := by
  -- The scalar `r • 𝟙` of `SingleObj Aᵐᵒᵖ` is `op (algebraMap R A r)`, which acts on `N` as
  -- `algebraMap R A r`, by definition the action of `r` through `moduleLeft`.
  refine (AdditiveFunctor.moduleObj_smul R ((moduleCatEquivModCat A).functor.obj N) X r n).trans ?_
  rw [moduleCatEquivModCat_functor_obj_obj_map]
  exact smul_one_smul A r n

/-- `R`-linear maps out of the value of the module over `SingleObj Aᵐᵒᵖ` corresponding to `N` are
`R`-linear maps out of `N`. -/
private def moduleObjHomAddEquiv (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) :
    (((moduleCatEquivModCat A).functor.obj N).moduleObj R X ⟶ E) ≃+ (N →ₗ[R] E) where
  toFun φ :=
    { toFun n := φ.hom n
      map_add' := φ.hom.map_add
      map_smul' r n := (congrArg φ.hom (moduleObj_smul N X r n).symm).trans (φ.hom.map_smul r n) }
  invFun f :=
    letI := AdditiveFunctor.valueModule R ((moduleCatEquivModCat A).functor.obj N) X
    ModuleCat.ofHom
    { toFun n := f n
      map_add' := f.map_add
      map_smul' r n := (congrArg f (moduleObj_smul N X r n)).trans (f.map_smul r n) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- At each object of `(SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ`, the value of the dual of the module corresponding to
`N` with respect to `E` is `Hom_R(N, E)`. -/
private def dualSingleObjAddEquiv (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) :
    ((ModCat.dual R E).obj (op ((moduleCatEquivModCat A).functor.obj N))).obj.obj X ≃+
      (homRight R A N).obj E :=
  (ModCat.dualValueIso R E _ X).addCommGroupIsoToAddEquiv.trans (moduleObjHomAddEquiv N E X.unop)

private theorem dualSingleObjAddEquiv_apply (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (g : ((ModCat.dual R E).obj (op ((moduleCatEquivModCat A).functor.obj N))).obj.obj X)
    (n : N) : dualSingleObjAddEquiv N E X g n = (ModCat.dualValueIso R E _ X).hom g n :=
  (rfl)

/-- A morphism `f` of `(SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ`, that is a scalar `a : Aᵐᵒᵖ`, acts on the dual by
precomposing the corresponding linear maps with `a.unop • -`. -/
private theorem dualSingleObjAddEquiv_map {X Y : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ} (f : X ⟶ Y)
    (g : ((ModCat.dual R E).obj (op ((moduleCatEquivModCat A).functor.obj N))).obj.obj X)
    (n : N) :
    dualSingleObjAddEquiv N E Y (((ModCat.dual R E).obj (op _)).obj.map f g) n =
      dualSingleObjAddEquiv N E X g (unop f.unop.unop • n) := by
  rw [dualSingleObjAddEquiv_apply, dualSingleObjAddEquiv_apply]
  -- As in `ModuleCat.dualSingleObjIso`, the carriers of `AdditiveFunctor.moduleObj` and of `N`
  -- agree only up to unfolding, so the steps are chained by unification instead of rewriting.
  exact (ConcreteCategory.congr_hom (ModCat.dual_obj_map_apply R E _ f g) n).trans <|
    (ConcreteCategory.comp_apply _ _ _).trans <|
      congrArg _ (ConcreteCategory.congr_hom
        (moduleCatEquivModCat_functor_obj_obj_map A N f.unop) n)

/-- **The dual over `SingleObj Aᵐᵒᵖ` is `Hom_R(N, E)`.** Over the one-object category
`SingleObj Aᵐᵒᵖ`, the dual with respect to an `R`-module `E` of the module corresponding to a left
`A`-module `N` is the right module corresponding to `Hom_R(N, E)`. -/
def homRightSingleObjIso :
    (ModCat.dual R E).obj (op ((moduleCatEquivModCat A).functor.obj N)) ≅
      (moduleCatMulOppositeEquivModCatOp A).functor.obj ((homRight R A N).obj E) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun X ↦ (dualSingleObjAddEquiv N E X).toAddCommGrpIso) fun {X _} f ↦ by
      ext g
      refine homRight_obj_ext R fun n ↦ ?_
      rw [moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map]
      exact (dualSingleObjAddEquiv_map N E f g n).trans
        (homRight_obj_smul_apply R N E _ (dualSingleObjAddEquiv N E X g) n).symm)

/-- The component of `homRightSingleObjIso N E` at `X` sends `g` to the linear map
`(ModCat.dualValueIso R E _ X).hom g`, read as a map out of `N`. -/
@[simp]
theorem homRightSingleObjIso_hom_hom_app_apply (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (g : ((ModCat.dual R E).obj (op ((moduleCatEquivModCat A).functor.obj N))).obj.obj X)
    (n : N) :
    homRightObjAddEquiv R N E ((homRightSingleObjIso N E).hom.hom.app X g) n =
      (ModCat.dualValueIso R E _ X).hom g n :=
  (rfl)

/-- The component of the inverse of `homRightSingleObjIso N E` at `X` sends `f : Hom_R(N, E)` to
the element of the dual whose linear map `(ModCat.dualValueIso R E _ X).hom` is `f`. -/
@[simp]
theorem dualValueIso_hom_homRightSingleObjIso_inv_hom_app_apply (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (f : (homRight R A N).obj E) (n : N) :
    (ModCat.dualValueIso R E _ X).hom ((homRightSingleObjIso N E).inv.hom.app X f) n = f n :=
  congrArg (DFunLike.coe (F := N →ₗ[R] E) · n) ((dualSingleObjAddEquiv N E X).apply_symm_apply f)

end HomRight

end TauCeti.BalancedTensorProduct
