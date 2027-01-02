/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.External.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit

/-!
# Interchange of external and balanced tensor products

Balancing two external products over the tensor of their base algebras balances
each pair of factors over its own base. The inverse descends first through the
relations of the first algebra and then through those of the second.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External

namespace TauCeti.BalancedTensorProduct.External

section Interchange

variable (k A B : Type*) [CommRing k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
variable (M L N P : Type*)
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommGroup L] [Module k L] [Module Bᵐᵒᵖ L] [IsScalarTower k Bᵐᵒᵖ L]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommGroup P] [Module k P] [Module B P] [IsScalarTower k B P]

local notation "C" => A ⊗[k] B

local notation "X" => BalancedTensorProduct k A M N
local notation "Y" => BalancedTensorProduct k B L P
local notation "Z" => BalancedTensorProduct k C (M ⊗[k] L) (N ⊗[k] P)

private def extract : Z →ₗ[k] X ⊗[k] Y :=
  lift (TensorProduct.curry <| TensorProduct.map (mkQ k A) (mkQ k B) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k M L N P).toLinearMap) (by
    intro c x y
    induction c using TensorProduct.inductionOn with
    | add c d hc hd => simp only [op_add, add_smul, map_add, LinearMap.add_apply, hc, hd]
    | tmul a b =>
      induction x using TensorProduct.inductionOn with
      | add x z hx hz => simp only [smul_add, map_add, LinearMap.add_apply, hx, hz]
      | tmul m l =>
        induction y using TensorProduct.inductionOn with
        | add y z hy hz => simp only [smul_add, map_add, hy, hz]
        | tmul n p => simp [balance])

private def first : X →ₗ[k] (L ⊗[k] P) →ₗ[k] Z :=
  lift (TensorProduct.curry <| TensorProduct.curry <|
    mkQ k C ∘ₗ (TensorProduct.tensorTensorTensorComm k M N L P).toLinearMap) (by
    intro a m n
    apply TensorProduct.ext'
    intro l p
    simpa using balance k C (a ⊗ₜ[k] (1 : B)) (m ⊗ₜ[k] l) (n ⊗ₜ[k] p))

private def insert : X ⊗[k] Y →ₗ[k] Z :=
  TensorProduct.lift (lift (TensorProduct.curry (first k A B M L N P).flip) (by
    intro b l p
    apply hom_ext
    intro m n
    simpa [first] using balance k C ((1 : A) ⊗ₜ[k] b) (m ⊗ₜ[k] l) (n ⊗ₜ[k] p))).flip

private theorem extract_tmul (m : M) (l : L) (n : N) (p : P) :
    extract k A B M L N P (tmul k C (m ⊗ₜ[k] l) (n ⊗ₜ[k] p)) =
      tmul k A m n ⊗ₜ[k] tmul k B l p := by simp [extract]

private theorem insert_tmul (m : M) (l : L) (n : N) (p : P) :
    insert k A B M L N P (tmul k A m n ⊗ₜ[k] tmul k B l p) =
      tmul k C (m ⊗ₜ[k] l) (n ⊗ₜ[k] p) := by simp [insert, first]

/-- Balancing over the external algebra balances the corresponding factors separately. -/
def interchange : Z ≃ₗ[k] X ⊗[k] Y :=
  LinearEquiv.ofLinearMap (extract k A B M L N P) (insert k A B M L N P)
    (by
      apply TensorProduct.ext'
      intro x y
      induction x using induction_on with
      | ha x z hx hz => simp_all only [TensorProduct.add_tmul, map_add]
      | ht m n =>
        induction y using induction_on with
        | ha y z hy hz => simp_all only [TensorProduct.tmul_add, map_add]
        | ht l p => simp [extract_tmul, insert_tmul])
    (by
      apply hom_ext
      intro x y
      induction x using TensorProduct.inductionOn with
      | add x z hx hz => simp_all only [add_tmul, map_add]
      | tmul m l =>
        induction y using TensorProduct.inductionOn with
        | add y z hy hz => simp_all only [tmul_add, map_add]
        | tmul n p => simp [extract_tmul, insert_tmul])

/-- Interchange pairs the corresponding module factors on elementary tensors. -/
@[simp] theorem interchange_tmul (m : M) (l : L) (n : N) (p : P) :
    interchange k A B M L N P (tmul k C (m ⊗ₜ[k] l) (n ⊗ₜ[k] p)) =
      tmul k A m n ⊗ₜ[k] tmul k B l p := by simp [interchange, extract_tmul]

/-- The inverse repacks the two balanced pairs as a single balanced tensor. -/
@[simp] theorem interchange_symm_tmul (m : M) (l : L) (n : N) (p : P) :
    (interchange k A B M L N P).symm (tmul k A m n ⊗ₜ[k] tmul k B l p) =
      tmul k C (m ⊗ₜ[k] l) (n ⊗ₜ[k] p) := by simp [interchange, insert_tmul]

end Interchange

section Mixed

variable (k A B : Type*) [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable (M L N P : Type*)
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommGroup L] [Module k L] [Module Bᵐᵒᵖ L] [IsScalarTower k Bᵐᵒᵖ L]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommGroup P] [Module k P] [Module B P] [IsScalarTower k B P]

local notation "C" => A ⊗[k] B

/-- Balancing `M ⊗[k] B` against `A ⊗[k] P` over `A ⊗[k] B` is
`k`-linearly equivalent to `M ⊗[k] P`. -/
def mixedForward : BalancedTensorProduct k C (M ⊗[k] B) (A ⊗[k] P) ≃ₗ[k] M ⊗[k] P :=
  (interchange k A B M B A P).trans (TensorProduct.congr (rid k A M) (lid k B P))

/-- The forward mixed comparison absorbs the right `A` action and the left `B` action. -/
@[simp] theorem mixedForward_tmul (m : M) (b : B) (a : A) (p : P) :
    mixedForward k A B M P (tmul k C (m ⊗ₜ[k] b) (a ⊗ₜ[k] p)) = (op a • m) ⊗ₜ[k] (b • p) := by
  simp [mixedForward]

/-- The inverse inserts units in the two base factors. -/
@[simp] theorem mixedForward_symm_tmul (m : M) (p : P) :
    (mixedForward k A B M P).symm (m ⊗ₜ[k] p) =
      tmul k C (m ⊗ₜ[k] (1 : B)) ((1 : A) ⊗ₜ[k] p) := by
  apply (mixedForward k A B M P).injective
  simp

/-- Balancing `A ⊗[k] L` against `N ⊗[k] B` over `A ⊗[k] B` is
`k`-linearly equivalent to `N ⊗[k] L`. -/
def mixedReverse : BalancedTensorProduct k C (A ⊗[k] L) (N ⊗[k] B) ≃ₗ[k] N ⊗[k] L :=
  (interchange k A B A L N B).trans (TensorProduct.congr (lid k A N) (rid k B L))

/-- The reverse mixed comparison absorbs the left `A` action and the right `B` action. -/
@[simp] theorem mixedReverse_tmul (a : A) (l : L) (n : N) (b : B) :
    mixedReverse k A B L N (tmul k C (a ⊗ₜ[k] l) (n ⊗ₜ[k] b)) = (a • n) ⊗ₜ[k] (op b • l) := by
  simp [mixedReverse]

/-- The inverse inserts units in the base factors in the reversed order. -/
@[simp] theorem mixedReverse_symm_tmul (n : N) (l : L) :
    (mixedReverse k A B L N).symm (n ⊗ₜ[k] l) =
      tmul k C ((1 : A) ⊗ₜ[k] l) (n ⊗ₜ[k] (1 : B)) := by
  apply (mixedReverse k A B L N).injective
  simp

end Mixed

end TauCeti.BalancedTensorProduct.External
