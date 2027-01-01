/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Opposite.DirectSum
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Uncurry

/-!
# Maps out of a balanced tensor with a direct sum

For a family of `(E,D)`-bimodules, an `E`-linear map out of `(⨁ i, M i) ⊗[D] X`
amounts to one map out of each `M i ⊗[D] X`. This is the universal property needed
to combine parallel arrows. Currying via `BalancedTensorProduct.uncurryEquiv` reduces
it to `OppositeDual.restrictCurried`. After currying, `D` acts on `M i →ₗ[E] Y`
by precomposition with the right action on `M i`. The two scalar towers make
balancing over `D` imply balancing over the ground ring `k`. Linearity over `k`
is pointwise on `Y`, so no `k`-algebra structure on `D` is required.
-/

public noncomputable section

namespace TauCeti.BalancedTensorProduct

open _root_.DirectSum MulOpposite OppositeDual

attribute [local instance 100] homModule homModule_smulCommClass leftModule

variable (k D E : Type*) [CommRing k] [Semiring D] [Semiring E] [SMul k D]
  {ι : Type*} (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
  [∀ i, Module E (M i)] [∀ i, Module Dᵐᵒᵖ (M i)]
  [∀ i, SMulCommClass E Dᵐᵒᵖ (M i)] [∀ i, IsScalarTower k Dᵐᵒᵖ (M i)]
  (X Y : Type*) [AddCommGroup X] [Module k X] [Module D X] [IsScalarTower k D X]
  [AddCommMonoid Y] [Module E Y] [Module k Y] [SMulCommClass E k Y]

/-- Restrict a map on the balanced tensor with a direct sum to all its summands.
The indexing type need not be finite. -/
def directSumLeftHomEquiv :
    let _ : ∀ i, SMulCommClass E k (M i) := fun _ ↦ smulCommClass_of_isScalarTower Dᵐᵒᵖ
    (BalancedTensorProduct k D (⨁ i, M i) X →ₗ[E] Y) ≃ₗ[k]
      (∀ i, BalancedTensorProduct k D (M i) X →ₗ[E] Y) := by
  intro hcomm
  exact (uncurryEquiv k D E (⨁ i, M i) X Y).symm ≪≫ₗ
    restrictCurried D E M Y k X ≪≫ₗ
    (LinearEquiv.linearMapPi (R := D) (M₂ := X) (φ := fun i ↦ M i →ₗ[E] Y) k).symm ≪≫ₗ
    LinearEquiv.piCongrRight fun i ↦ uncurryEquiv k D E (M i) X Y

/-- Restriction to one summand evaluates on a pure tensor by inclusion. -/
@[simp]
theorem directSumLeftHomEquiv_tmul [DecidableEq ι]
    (f : letI : SMulCommClass E k (⨁ i, M i) := smulCommClass_of_isScalarTower Dᵐᵒᵖ
         BalancedTensorProduct k D (⨁ i, M i) X →ₗ[E] Y) (i : ι) (m : M i) (x : X) :
    directSumLeftHomEquiv k D E M X Y f i (tmul k D m x) =
      f (tmul k D (DirectSum.of M i m) x) := by
  simp only [directSumLeftHomEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    uncurryEquiv_tmul, LinearEquiv.linearMapPi_symm_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, restrictCurried_apply, restrictSummands_apply, uncurryEquiv_symm_apply]

/-- Assembling a family recovers the prescribed value on each included pure tensor. -/
@[simp]
theorem directSumLeftHomEquiv_symm_tmul [DecidableEq ι]
    (f : ∀ i, letI : SMulCommClass E k (M i) := smulCommClass_of_isScalarTower Dᵐᵒᵖ
              BalancedTensorProduct k D (M i) X →ₗ[E] Y) (i : ι) (m : M i) (x : X) :
    (directSumLeftHomEquiv k D E M X Y).symm f (tmul k D (DirectSum.of M i m) x) =
      f i (tmul k D m x) := by
  rw [← directSumLeftHomEquiv_tmul, LinearEquiv.apply_symm_apply]

end TauCeti.BalancedTensorProduct
