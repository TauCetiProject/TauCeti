/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Uncurry
import Mathlib.LinearAlgebra.Pi
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Maps out of a balanced tensor with a direct sum

For a family of `(E,D)`-bimodules, an `E`-linear map out of `(⨁ i, M i) ⊗[D] X`
amounts to one map out of each `M i ⊗[D] X`. This is the universal property needed
to combine parallel arrows. Currying via `BalancedTensorProduct.uncurryEquiv` reduces
it to restriction along the summand inclusions. After currying, `D` acts on `M i →ₗ[E] Y`
by precomposition with the right action on `M i`. No common field is required.
-/

public noncomputable section

namespace TauCeti.BalancedTensorProduct

open _root_.DirectSum MulOpposite OppositeDual

attribute [local instance 100] homModule homModule_smulCommClass leftModule

variable (D E : Type*) [Ring D] [Semiring E] {ι : Type*} (M : ι → Type*)
  [∀ i, AddCommGroup (M i)] [∀ i, Module E (M i)] [∀ i, Module Dᵐᵒᵖ (M i)]
  [∀ i, SMulCommClass E Dᵐᵒᵖ (M i)]
  (X Y : Type*) [AddCommGroup X] [Module D X] [AddCommGroup Y] [Module E Y]

/-- Restrict a map on the balanced tensor with a direct sum to all its summands.
The indexing type need not be finite. -/
def directSumLeftHomEquiv :
    (BalancedTensorProduct ℤ D (⨁ i, M i) X →ₗ[E] Y) ≃ₗ[ℤ]
      (∀ i, BalancedTensorProduct ℤ D (M i) X →ₗ[E] Y) := by
  classical
  let e : ((⨁ i, M i) →ₗ[E] Y) ≃ₗ[D] (∀ i, M i →ₗ[E] Y) :=
    (DFinsupp.lsum (M := M) (N := Y) (R := E) ℕ).symm.toAddEquiv.toLinearEquiv
      fun d f ↦ funext fun i ↦ LinearMap.ext fun m ↦ by
        -- Unfold the inverse of `lsum` to see restriction along each inclusion.
        change (d • f) (DirectSum.of M i m) = (d • f.comp (lof E ι M i)) m
        simp only [homModule_smul_apply, LinearMap.comp_apply]
        rw [lof_eq_of, of_smul]
  exact (uncurryEquiv ℤ D E (⨁ i, M i) X Y).symm ≪≫ₗ
    LinearEquiv.homCongrRight ℤ (S := X) e ≪≫ₗ
    (LinearEquiv.linearMapPi (R := D) (M₂ := X) (φ := fun i ↦ M i →ₗ[E] Y) ℤ).symm ≪≫ₗ
    LinearEquiv.piCongrRight fun i ↦ uncurryEquiv ℤ D E (M i) X Y

/-- Restriction to one summand evaluates on a pure tensor by inclusion. -/
@[simp]
theorem directSumLeftHomEquiv_tmul [DecidableEq ι]
    (f : BalancedTensorProduct ℤ D (⨁ i, M i) X →ₗ[E] Y) (i : ι) (m : M i) (x : X) :
    directSumLeftHomEquiv D E M X Y f i (tmul ℤ D m x) =
      f (tmul ℤ D (DirectSum.of M i m) x) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) (inferInstance : DecidableEq ι)
  classical
  simp only [directSumLeftHomEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    uncurryEquiv_tmul, LinearEquiv.linearMapPi_symm_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearEquiv.homCongrRight_apply]
  exact uncurryEquiv_symm_apply ℤ D E (⨁ i, M i) X Y f x (DirectSum.of M i m)

/-- Assembling a family recovers the prescribed value on each included pure tensor. -/
@[simp]
theorem directSumLeftHomEquiv_symm_tmul [DecidableEq ι]
    (f : ∀ i, BalancedTensorProduct ℤ D (M i) X →ₗ[E] Y) (i : ι) (m : M i) (x : X) :
    (directSumLeftHomEquiv D E M X Y).symm f (tmul ℤ D (DirectSum.of M i m) x) =
      f i (tmul ℤ D m x) := by
  rw [← directSumLeftHomEquiv_tmul, LinearEquiv.apply_symm_apply]

end TauCeti.BalancedTensorProduct
