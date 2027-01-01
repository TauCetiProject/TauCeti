/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Uncurry
import Mathlib.LinearAlgebra.Pi

/-!
# Maps out of a balanced tensor with a direct sum

For a family of `(E,D)`-bimodules, an `E`-linear map out of `(⨁ i, M i) ⊗[D] X`
amounts to one map out of each `M i ⊗[D] X`. This is the universal property needed
to combine parallel arrows. Currying via `BalancedTensorProduct.uncurryEquiv` reduces
it to restriction along the summand inclusions. After currying, `D` acts on `M i →ₗ[E] Y`
by precomposition with the right action on `M i`. The two scalar towers make
balancing over `D` imply balancing over the ground ring `k`. Linearity over `k`
is pointwise on `Y`, so no `k`-algebra structure on `D` is required.
-/

public noncomputable section

namespace TauCeti.BalancedTensorProduct

open _root_.DirectSum MulOpposite OppositeDual

attribute [local instance 100] homModule homModule_smulCommClass leftModule

section Restriction

variable (D E : Type*) [Semiring D] [Semiring E] {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module E (M i)] [∀ i, Module Dᵐᵒᵖ (M i)]
  [∀ i, SMulCommClass E Dᵐᵒᵖ (M i)] (Y : Type*) [AddCommMonoid Y] [Module E Y]

-- The inverse of `lsum` restricts along `lof`. It also preserves the precomposition action.
private def restrictSummands :
    ((⨁ i, M i) →ₗ[E] Y) ≃ₗ[D] (∀ i, M i →ₗ[E] Y) where
  toFun f i := f.comp (lof E ι M i)
  __ := (DFinsupp.lsum (M := M) (N := Y) (R := E) ℕ).symm.toAddEquiv
  map_smul' d f := funext fun i ↦ LinearMap.ext fun m ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, homModule_smul_apply, LinearMap.comp_apply,
      lof_eq_of, of_smul]

private theorem restrictSummands_apply (f : (⨁ i, M i) →ₗ[E] Y) (i : ι) (m : M i) :
    restrictSummands D E M Y f i m = f (DirectSum.of M i m) :=
  congrArg f (lof_eq_of E ι M i m)

variable (k X : Type*) [Semiring k] [Module k Y] [SMulCommClass E k Y]
  [AddCommMonoid X] [Module D X]

-- Postcomposition preserves the pointwise action on Y even when the maps need not be k-linear.
private def restrictCurried :
    (X →ₗ[D] (⨁ i, M i) →ₗ[E] Y) ≃ₗ[k] (X →ₗ[D] ∀ i, M i →ₗ[E] Y) where
  toFun f := (restrictSummands D E M Y).toLinearMap.comp f
  __ := LinearEquiv.arrowCongrAddEquiv (LinearEquiv.refl D X) (restrictSummands D E M Y)
  map_smul' r f := LinearMap.ext fun x ↦ funext fun i ↦ LinearMap.ext fun m ↦ by
    simp only [RingHom.id_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.smul_apply, Pi.smul_apply, restrictSummands_apply]

private theorem restrictCurried_apply (f : X →ₗ[D] (⨁ i, M i) →ₗ[E] Y) (x : X) :
    restrictCurried D E M Y k X f x = restrictSummands D E M Y (f x) := (rfl)

end Restriction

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
  classical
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
  cases Subsingleton.elim (Classical.typeDecidableEq ι) (inferInstance : DecidableEq ι)
  classical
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
