/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.ChangeBase
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Functor

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction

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
left adjoint, it follows that `M ⊗_A -` is right exact.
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

end ModuleCat

namespace TauCeti.BalancedTensorProduct

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A]

/-- The underlying abelian group of `M ⊗_A N` formed over `R` is the one formed over `ℤ`. -/
private noncomputable def forgetIntIso (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj (tensorObj R M N) ≅
      AddCommGrpCat.of (BalancedTensorProduct ℤ A M N) :=
  letI := moduleRight R M
  letI := moduleLeft R N
  haveI := isScalarTower_moduleRight R M
  haveI := isScalarTower_moduleLeft R N
  ((changeBaseLinearEquiv ℤ R (A := A) (M := M) (N := N)).toAddEquiv.trans
    (RestrictScalars.addEquiv ℤ R _)).symm.toAddCommGrpIso

private theorem forgetIntIso_hom_tmul (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) (m : M)
    (n : N) :
    letI := moduleRight R M
    letI := moduleLeft R N
    (forgetIntIso R M N).hom (tmul R A m n) = tmul ℤ A m n := by
  let := moduleRight R M
  let := moduleLeft R N
  have := isScalarTower_moduleRight R M
  have := isScalarTower_moduleLeft R N
  simp [forgetIntIso]

variable [Small.{v} A]

/-- The underlying abelian group of the balanced tensor product `M ⊗_A N`, formed over `R`, is
the coend tensor product of the functors on `SingleObj Aᵐᵒᵖ` given by `M` and `N`. -/
noncomputable def tensorObjForgetIso (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj (tensorObj R M N) ≅
      (ModCat.tensor.obj ((moduleCatMulOppositeEquivModCatOp A).functor.obj M)).obj
        ((moduleCatEquivModCat A).functor.obj N) :=
  forgetIntIso R M N ≪≫ (ModuleCat.tensorObjSingleObjIso M N).symm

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
    forgetIntIso_hom_tmul]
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

/-- The comparison `tensorObjForgetIso` is natural in both modules. -/
@[reassoc]
theorem tensorObjForgetIso_hom_naturality {M M' : ModuleCat.{v} Aᵐᵒᵖ} {N N' : ModuleCat.{v} A}
    (f : M ⟶ M') (g : N ⟶ N') :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (tensorHom R f g) ≫
        (tensorObjForgetIso R M' N').hom =
      (tensorObjForgetIso R M N).hom ≫
        (ModCat.tensor.map ((moduleCatMulOppositeEquivModCatOp A).functor.map f)).app
          ((moduleCatEquivModCat A).functor.obj N) ≫
        (ModCat.tensor.obj ((moduleCatMulOppositeEquivModCatOp A).functor.obj M')).map
          ((moduleCatEquivModCat A).functor.map g) := by
  rw [← cancel_mono (ModuleCat.tensorObjSingleObjIso M' N').hom]
  simp only [tensorObjForgetIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ModuleCat.tensorObjSingleObjIso_naturality, Iso.inv_hom_id_assoc]
  refine forget₂_tensorObj_hom_ext R fun m n ↦ ?_
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, forget₂_map_tensorHom_tmul,
    forgetIntIso_hom_tmul, forgetIntIso_hom_tmul]
  simp

variable (A) in
/-- The underlying abelian-group-valued balanced tensor product bifunctor, formed over `R`, is the
coend tensor product bifunctor over `SingleObj Aᵐᵒᵖ`, naturally in both modules. -/
noncomputable def functorForgetIso :
    functor.{v} R A ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      (moduleCatMulOppositeEquivModCatOp.{v} A).functor ⋙ ModCat.tensor ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{v} A).functor :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents (fun N ↦ tensorObjForgetIso R M N) fun {N N'} g ↦ by
      have h := tensorObjForgetIso_hom_naturality R (𝟙 M) g
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp] at h
      exact h)
    fun {M M'} f ↦ by
      ext N : 2
      have h := tensorObjForgetIso_hom_naturality R f (𝟙 N)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
      exact h

@[simp]
theorem functorForgetIso_hom_app_app (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((functorForgetIso R A).hom.app M).app N = (tensorObjForgetIso R M N).hom :=
  (rfl)

@[simp]
theorem functorForgetIso_inv_app_app (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((functorForgetIso R A).inv.app M).app N = (tensorObjForgetIso R M N).inv :=
  (rfl)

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
