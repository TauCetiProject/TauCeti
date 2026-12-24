/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import TauCeti.Algebra.Module.Opposite
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Commutative
import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightExtension

/-!
# Balanced extension of scalars and tensor products over a commutative base ring

Let `A` be a commutative ring. For an `A`-algebra `B`, a `B`-module `X` and an `A`-module `M`, the
tensor product `X ⊗[A] M` is a `B`-module through the factor `X`. This file compares such tensor
products with the balanced extension of scalars `TauCeti.BalancedExtension` along homomorphisms of
possibly noncommutative rings. Each comparison is given on pure tensors and is natural in `X`.

## Main definitions

* `TauCeti.BalancedExtension.tensorRightEquiv`: for a homomorphism `B → C` of `A`-algebras,
  `C ⊗_B (X ⊗[A] M) ≃ₗ[C] (C ⊗_B X) ⊗[A] M`.
* `TauCeti.BalancedExtension.opAlgebraMapTensorProductEquiv`: for a right `A`-module `X`, the
  tensor product `X ⊗_A B` is `X ⊗[A] B`. This identification respects the right `A`-actions.
* `TauCeti.BalancedExtension.opAlgebraMapTensorEquiv`: for commutative `B` and a `B`-module `Q`,
  the projection isomorphism `(X ⊗_A B) ⊗[B] Q ≃+ X ⊗[A] Q`, which respects the right `A`-actions.
* `TauCeti.BalancedExtension.tensorCancelEquiv`: for commutative rings `A → A'` and a module `X`
  over an `A'`-algebra `B`, `X ⊗[A'] (A' ⊗_A M) ≃ₗ[B] X ⊗[A] M`.

A right module over a ring `R` is a module over `Rᵐᵒᵖ`, and `X ⊗_A B` for a right `A`-module `X` is
the balanced extension along `Aᵐᵒᵖ → Bᵐᵒᵖ`.
-/

public section

open TensorProduct

universe u v

namespace TauCeti.BalancedExtension

section Algebra

variable {A : Type u} [CommRing A] {B C : Type v} [Ring B] [Ring C] [Algebra A B] [Algebra A C]
  (f : B →ₐ[A] C) (X : Type*) [AddCommGroup X] [Module A X] [Module B X] [IsScalarTower A B X]
  (M : Type*) [AddCommGroup M] [Module A M]

attribute [local instance] moduleBase

/-- **Extension of scalars commutes with tensoring.** For a homomorphism `f : B →ₐ[A] C` of
`A`-algebras, `C ⊗_B (X ⊗[A] M) ≃ (C ⊗_B X) ⊗[A] M`, sending `c ⊗ (x ⊗ m)` to `(c ⊗ x) ⊗ m`. -/
noncomputable def tensorRightEquiv :
    BalancedExtension (f : B →+* C) (X ⊗[A] M) ≃ₗ[C] BalancedExtension (f : B →+* C) X ⊗[A] M :=
  let i : X →ₗ[A] BalancedExtension (f : B →+* C) X :=
    { toFun := tmul (f : B →+* C) 1
      map_add' := tmul_add 1
      map_smul' := fun a x ↦ (tmul_smul' (φ := f) 1 a x).trans (smul_tmul' a 1 x).symm }
  have hi (x : X) : i x = tmul (f : B →+* C) 1 x := rfl
  let g : X ⊗[A] M →ₛₗ[(f : B →+* C)] BalancedExtension (f : B →+* C) X ⊗[A] M :=
    { i.rTensor M with
      map_smul' := fun b t ↦ by
        -- The underlying function of the semilinear map being defined is `i.rTensor M`.
        change i.rTensor M (b • t) = f b • i.rTensor M t
        induction t using TensorProduct.inductionOn with
        | tmul x m =>
          rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
            TensorProduct.smul_tmul', hi, hi, one_tmul_smul, RingHom.coe_coe]
        | add s t hs ht => rw [smul_add, _root_.map_add, hs, ht, _root_.map_add, smul_add] }
  have hg (x : X) (m : M) : g (x ⊗ₜ m) = tmul (f : B →+* C) 1 x ⊗ₜ m := rfl
  let h : BalancedExtension (f : B →+* C) X →ₗ[C]
      M →ₗ[A] BalancedExtension (f : B →+* C) (X ⊗[A] M) :=
    lift
      { toFun := fun x ↦
          { toFun := fun m ↦ tmul (f : B →+* C) 1 (x ⊗ₜ m)
            map_add' := fun m m' ↦ by rw [TensorProduct.tmul_add, tmul_add]
            map_smul' := fun a m ↦ by
              rw [TensorProduct.tmul_smul, RingHom.id_apply]
              exact (tmul_smul' (φ := f) 1 a _).trans (smul_tmul' a 1 _).symm }
        map_add' := fun x x' ↦ LinearMap.ext fun m ↦
          (congrArg _ (TensorProduct.add_tmul x x' m)).trans (tmul_add _ _ _)
        map_smul' := fun b x ↦ LinearMap.ext fun m ↦ one_tmul_smul b (x ⊗ₜ[A] m) }
  have hh (x : X) (m : M) : h (tmul (f : B →+* C) 1 x) m = tmul (f : B →+* C) 1 (x ⊗ₜ m) := by
    simp only [h, lift_tmul, one_smul, LinearMap.coe_mk, AddHom.coe_mk]
  LinearEquiv.ofLinearMap (lift g) (AlgebraTensorModule.lift h)
    (AlgebraTensorModule.curry_injective <| hom_ext fun x ↦ LinearMap.ext fun m ↦ by
      simp [hh, hg])
    (hom_ext fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul x m => simp [hh, hg]
      | add s t hs ht => rw [tmul_add, _root_.map_add, _root_.map_add, hs, ht])

@[simp]
theorem tensorRightEquiv_tmul (c : C) (x : X) (m : M) :
    tensorRightEquiv f X M (tmul (f : B →+* C) c (x ⊗ₜ m)) = tmul (f : B →+* C) c x ⊗ₜ m := by
  rw [tmul_eq_smul_one_tmul c x, ← TensorProduct.smul_tmul']
  simp only [tensorRightEquiv, LinearEquiv.coe_ofLinearMap, lift_tmul, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.coe_toAddHom, LinearMap.rTensor_tmul]

@[simp]
theorem tensorRightEquiv_symm_tmul (c : C) (x : X) (m : M) :
    (tensorRightEquiv f X M).symm (tmul (f : B →+* C) c x ⊗ₜ m) =
      tmul (f : B →+* C) c (x ⊗ₜ m) := by
  rw [LinearEquiv.symm_apply_eq, tensorRightEquiv_tmul]

variable {X} in
/-- `TauCeti.BalancedExtension.tensorRightEquiv` is natural in the `B`-module. -/
theorem tensorRightEquiv_map_rTensor {X' : Type*} [AddCommGroup X'] [Module A X'] [Module B X']
    [IsScalarTower A B X'] (g : X →ₗ[B] X')
    (t : BalancedExtension (f : B →+* C) (X ⊗[A] M)) :
    tensorRightEquiv f X' M (map (f : B →+* C) (AlgebraTensorModule.rTensor A M g) t) =
      AlgebraTensorModule.rTensor A M (map (f : B →+* C) g) (tensorRightEquiv f X M t) := by
  induction t using induction_on with
  | tmul c t =>
    induction t using TensorProduct.inductionOn with
    | tmul x m => simp
    | add s t hs ht => simp only [tmul_add, _root_.map_add, hs, ht]
  | add s t hs ht => simp only [_root_.map_add, hs, ht]

end Algebra

section OpAlgebraMap

variable (A : Type u) [CommRing A] (B : Type v) [Ring B] [Algebra A B] (X : Type*)
  [AddCommGroup X] [Module A X] [Module Aᵐᵒᵖ X] [IsScalarTower A Aᵐᵒᵖ X]

/-- For a commutative ring `A`, an `A`-algebra `B` and a right `A`-module `X`, the tensor product
`X ⊗_A B`, given by the balanced extension along `Aᵐᵒᵖ → Bᵐᵒᵖ`, is `X ⊗[A] B`. It respects the
right `A`-actions, through `A → B` on the left-hand side and on the factor `X` on the right-hand
side (`TauCeti.BalancedExtension.opAlgebraMapTensorProductEquiv_smul`). -/
noncomputable def opAlgebraMapTensorProductEquiv :
    BalancedExtension (RingHom.op (algebraMap A B)) X ≃+ X ⊗[A] B :=
  have : IsCentralScalar A X := .of_isScalarTower A X
  let e : B ≃ₗ[A] RightBalancedExtension.Scalars (algebraMap A B) :=
    (RightBalancedExtension.Scalars.of (algebraMap A B)).toLinearEquiv fun a b ↦ by
      rw [Algebra.smul_def, RightBalancedExtension.Scalars.smul_of]
  ((RightBalancedExtension.opEquiv (algebraMap A B) X).toAddEquiv.trans
    (BalancedTensorProduct.tensorProductEquiv ℤ A X _).toAddEquiv).trans
      (TensorProduct.congr (.refl A X) e.symm).toAddEquiv

@[simp]
theorem opAlgebraMapTensorProductEquiv_tmul (b : Bᵐᵒᵖ) (x : X) :
    opAlgebraMapTensorProductEquiv A B X (tmul (RingHom.op (algebraMap A B)) b x) =
      x ⊗ₜ b.unop := by
  have : IsCentralScalar A X := .of_isScalarTower A X
  simp [opAlgebraMapTensorProductEquiv, RightBalancedExtension.tmul_def]

@[simp]
theorem opAlgebraMapTensorProductEquiv_symm_tmul (x : X) (b : B) :
    (opAlgebraMapTensorProductEquiv A B X).symm (x ⊗ₜ b) =
      tmul (RingHom.op (algebraMap A B)) (MulOpposite.op b) x := by
  rw [AddEquiv.symm_apply_eq, opAlgebraMapTensorProductEquiv_tmul, MulOpposite.unop_op]

variable {X}

/-- `TauCeti.BalancedExtension.opAlgebraMapTensorProductEquiv` respects the right `A`-actions. -/
theorem opAlgebraMapTensorProductEquiv_smul (a : Aᵐᵒᵖ)
    (t : BalancedExtension (RingHom.op (algebraMap A B)) X) :
    opAlgebraMapTensorProductEquiv A B X (RingHom.op (algebraMap A B) a • t) =
      a • opAlgebraMapTensorProductEquiv A B X t := by
  have : IsCentralScalar A X := .of_isScalarTower A X
  induction t using induction_on with
  | tmul b x =>
    induction a with | _ a
    rw [smul_tmul, opAlgebraMapTensorProductEquiv_tmul, opAlgebraMapTensorProductEquiv_tmul,
      TensorProduct.smul_tmul', op_smul_eq_smul, TensorProduct.smul_tmul, Algebra.smul_def,
      Algebra.commutes]
    simp
  | add s t hs ht => rw [smul_add, _root_.map_add, hs, ht, _root_.map_add, smul_add]

/-- `TauCeti.BalancedExtension.opAlgebraMapTensorProductEquiv` is natural in the right
`A`-module. -/
theorem opAlgebraMapTensorProductEquiv_map {X' : Type*} [AddCommGroup X'] [Module A X']
    [Module Aᵐᵒᵖ X'] [IsScalarTower A Aᵐᵒᵖ X'] (g : X →ₗ[Aᵐᵒᵖ] X')
    (t : BalancedExtension (RingHom.op (algebraMap A B)) X) :
    opAlgebraMapTensorProductEquiv A B X' (map (RingHom.op (algebraMap A B)) g t) =
      AlgebraTensorModule.rTensor A B g (opAlgebraMapTensorProductEquiv A B X t) := by
  induction t using induction_on with
  | tmul b x => simp
  | add s t hs ht => simp only [_root_.map_add, hs, ht]

end OpAlgebraMap

section OpAlgebraMapComm

variable (A : Type u) [CommRing A] (B : Type v) [CommRing B] [Algebra A B] (X : Type*)
  [AddCommGroup X] [Module A X] [Module Aᵐᵒᵖ X] [IsScalarTower A Aᵐᵒᵖ X]
  (Q : Type*) [AddCommGroup Q] [Module B Q] [Module A Q] [IsScalarTower A B Q]

attribute [local instance] moduleBase

/-- For a commutative algebra `B` over a commutative ring `A`, a right `A`-module `X` and a
`B`-module `Q`, the tensor product `(X ⊗_A B) ⊗[B] Q` is `X ⊗[A] Q`. It respects the right
`A`-actions (`TauCeti.BalancedExtension.opAlgebraMapTensorEquiv_smul`). -/
noncomputable def opAlgebraMapTensorEquiv :
    BalancedExtension (RingHom.op (algebraMap A B)) X ⊗[B] Q ≃+ X ⊗[A] Q :=
  let c := (opAlgebraMapTensorProductEquiv A B X).trans (TensorProduct.comm A X B).toAddEquiv
  have hc (b : Bᵐᵒᵖ) (x : X) : c (tmul _ b x) = b.unop ⊗ₜ x :=
    congrArg (TensorProduct.comm A X B) (opAlgebraMapTensorProductEquiv_tmul A B X b x)
  let e : BalancedExtension (RingHom.op (algebraMap A B)) X ≃ₗ[B] B ⊗[A] X :=
    c.toLinearEquiv fun b t ↦ by
      induction t using induction_on with
      | tmul b' x =>
        rw [smul_tmul', hc, hc, TensorProduct.smul_tmul', MulOpposite.unop_smul]
      | add s t hs ht => rw [smul_add, _root_.map_add, hs, ht, _root_.map_add, smul_add]
  (((TensorProduct.congr e (.refl B Q)).trans (TensorProduct.comm B _ Q)).trans
    (AlgebraTensorModule.cancelBaseChange A B B Q X)).toAddEquiv.trans
      (TensorProduct.comm A Q X).toAddEquiv

@[simp]
theorem opAlgebraMapTensorEquiv_tmul (b : Bᵐᵒᵖ) (x : X) (q : Q) :
    opAlgebraMapTensorEquiv A B X Q (tmul (RingHom.op (algebraMap A B)) b x ⊗ₜ[B] q) =
      x ⊗ₜ (b.unop • q) := by
  refine (congrArg (fun t ↦ TensorProduct.comm A Q X
    (AlgebraTensorModule.cancelBaseChange A B B Q X (q ⊗ₜ TensorProduct.comm A X B t)))
      (opAlgebraMapTensorProductEquiv_tmul A B X b x)).trans ?_
  simp

@[simp]
theorem opAlgebraMapTensorEquiv_symm_tmul (x : X) (q : Q) :
    (opAlgebraMapTensorEquiv A B X Q).symm (x ⊗ₜ q) =
      tmul (RingHom.op (algebraMap A B)) 1 x ⊗ₜ[B] q := by
  rw [AddEquiv.symm_apply_eq, opAlgebraMapTensorEquiv_tmul, MulOpposite.unop_one, one_smul]

variable {X}

/-- `TauCeti.BalancedExtension.opAlgebraMapTensorEquiv` respects the right `A`-actions. -/
theorem opAlgebraMapTensorEquiv_smul (a : Aᵐᵒᵖ)
    (t : BalancedExtension (RingHom.op (algebraMap A B)) X ⊗[B] Q) :
    opAlgebraMapTensorEquiv A B X Q (RingHom.op (algebraMap A B) a • t) =
      a • opAlgebraMapTensorEquiv A B X Q t := by
  have : IsCentralScalar A X := .of_isScalarTower A X
  induction t using TensorProduct.inductionOn with
  | tmul t q =>
    induction t using induction_on with
    | tmul b x =>
      induction a with | _ a
      rw [TensorProduct.smul_tmul', smul_tmul, opAlgebraMapTensorEquiv_tmul,
        opAlgebraMapTensorEquiv_tmul, TensorProduct.smul_tmul', op_smul_eq_smul,
        TensorProduct.smul_tmul, ← algebraMap_smul B a (_ : Q), ← mul_smul, mul_comm]
      simp
    | add s t hs ht => rw [TensorProduct.add_tmul, smul_add, _root_.map_add, hs, ht,
        _root_.map_add, smul_add]
  | add s t hs ht => rw [smul_add, _root_.map_add, hs, ht, _root_.map_add, smul_add]

/-- `TauCeti.BalancedExtension.opAlgebraMapTensorEquiv` is natural in the right `A`-module. -/
theorem opAlgebraMapTensorEquiv_rTensor_map {X' : Type*} [AddCommGroup X'] [Module A X']
    [Module Aᵐᵒᵖ X'] [IsScalarTower A Aᵐᵒᵖ X'] (g : X →ₗ[Aᵐᵒᵖ] X')
    (t : BalancedExtension (RingHom.op (algebraMap A B)) X ⊗[B] Q) :
    opAlgebraMapTensorEquiv A B X' Q
        (AlgebraTensorModule.rTensor B Q (map (RingHom.op (algebraMap A B)) g) t) =
      AlgebraTensorModule.rTensor A Q g (opAlgebraMapTensorEquiv A B X Q t) := by
  induction t using TensorProduct.inductionOn with
  | tmul t q =>
    induction t using induction_on with
    | tmul b x => simp
    | add s t hs ht => simp only [TensorProduct.add_tmul, _root_.map_add, hs, ht]
  | add s t hs ht => simp only [_root_.map_add, hs, ht]

end OpAlgebraMapComm

section BaseChange

variable {A : Type u} [CommRing A] (A' : Type v) [CommRing A'] [Algebra A A'] (B : Type*) [Ring B]
  [Algebra A' B] (X : Type*) [AddCommGroup X] [Module A X] [Module A' X] [Module B X]
  [IsScalarTower A A' X] [IsScalarTower A' B X] (M : Type*) [AddCommGroup M] [Module A M]
  [Algebra A B] [IsScalarTower A B X]

/-- For commutative rings `A → A'` and a module `X` over an `A'`-algebra `B`, the cancellation
`X ⊗[A'] (A' ⊗_A M) ≃ X ⊗[A] M`, sending `x ⊗ (a ⊗ m)` to `(a • x) ⊗ m`. -/
noncomputable def tensorCancelEquiv :
    X ⊗[A'] BalancedExtension (algebraMap A A') M ≃ₗ[B] X ⊗[A] M :=
  (AlgebraTensorModule.congr (.refl B X) (tensorProductEquiv A A' M)).trans
    (AlgebraTensorModule.cancelBaseChange A A' B X M)

@[simp]
theorem tensorCancelEquiv_tmul (x : X) (a : A') (m : M) :
    tensorCancelEquiv A' B X M (x ⊗ₜ tmul (algebraMap A A') a m) = (a • x) ⊗ₜ m := by
  simp [tensorCancelEquiv]

@[simp]
theorem tensorCancelEquiv_symm_tmul (x : X) (m : M) :
    (tensorCancelEquiv A' B X M).symm (x ⊗ₜ m) = x ⊗ₜ tmul (algebraMap A A') 1 m := by
  rw [LinearEquiv.symm_apply_eq, tensorCancelEquiv_tmul, one_smul]

variable {X} in
/-- `TauCeti.BalancedExtension.tensorCancelEquiv` is natural in the `B`-module. -/
theorem tensorCancelEquiv_rTensor {X' : Type*} [AddCommGroup X'] [Module A X'] [Module A' X']
    [Module B X'] [IsScalarTower A A' X'] [IsScalarTower A' B X'] [IsScalarTower A B X']
    (g : X →ₗ[B] X') (t : X ⊗[A'] BalancedExtension (algebraMap A A') M) :
    tensorCancelEquiv A' B X' M (AlgebraTensorModule.rTensor A' _ g t) =
      AlgebraTensorModule.rTensor A M g (tensorCancelEquiv A' B X M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x t =>
    induction t using induction_on with
    | tmul a m => simp [LinearMap.map_smul_of_tower]
    | add s t hs ht => simp only [TensorProduct.tmul_add, _root_.map_add, hs, ht]
  | add s t hs ht => simp only [_root_.map_add, hs, ht]

end BaseChange

end TauCeti.BalancedExtension
