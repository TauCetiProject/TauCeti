/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# Balanced tensor products with a finite projective module as homomorphisms from the dual

Let `M` be a finite projective right module over a ring `R`, and let `M* = Hom_{Rᵐᵒᵖ}(M, R)` be its
dual, a left `R`-module. For every left `R`-module `N`, the map `m ⊗ x ↦ (φ ↦ φ m • x)` is an
isomorphism `M ⊗_R N ≃ Hom_R(M*, N)`.

## Main definitions

* `TauCeti.BalancedTensorProduct.toHomDual`: the map `M ⊗_R N → Hom_R(M*, N)`.
* `TauCeti.BalancedTensorProduct.homDualEquiv`: the isomorphism for finite projective `M`.

## References

* B. Conrad, *Gross–Zagier revisited*, §7, Theorem 7.2 and its proof.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.BalancedTensorProduct

variable (k R M N : Type*) [CommRing k] [Ring R] [SMul k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]

/-- The map `M ⊗_R N → Hom_R(M*, N)` which sends `m ⊗ x` to `φ ↦ φ m • x`, for a right module `M`
with dual `M* = Hom_{Rᵐᵒᵖ}(M, R)` and a left module `N`. -/
def toHomDual : BalancedTensorProduct k R M N →+ (BimoduleRightDual R M →ₗ[R] N) :=
  liftAddHom
    { toFun m :=
        { toFun x :=
            { toFun φ := φ m • x
              map_add' φ ψ := by simp [add_smul]
              map_smul' r φ := by simp [mul_smul] }
          map_zero' := by ext φ; simp
          map_add' x y := by ext φ; simp }
      map_zero' := by ext x φ; simp
      map_add' m m' := by ext x φ; simp [add_smul] }
    fun r m x ↦ by ext φ; simp [mul_smul]

@[simp]
theorem toHomDual_tmul_apply (m : M) (x : N) (φ : BimoduleRightDual R M) :
    toHomDual k R M N (tmul k R m x) φ = φ m • x := by
  simp [toHomDual]

variable [Module.Finite Rᵐᵒᵖ M] [Module.Projective Rᵐᵒᵖ M]

/-- For a finite projective right module `M`, the map `M ⊗_R N → Hom_R(M*, N)` is bijective. -/
theorem bijective_toHomDual : Function.Bijective (toHomDual k R M N) := by
  obtain ⟨n, v, f, h⟩ := BimoduleRightDual.exists_sum_op_dual_smul_eq (S := R) (V := M)
  refine Function.bijective_iff_has_inverse.2
    ⟨fun g ↦ ∑ i, tmul k R (v i) (g (f i)), fun z ↦ ?_, fun g ↦ LinearMap.ext fun φ ↦ ?_⟩
  · induction z using BalancedTensorProduct.induction_on with
    | ht m x =>
      simp only [toHomDual_tmul_apply, ← balance, ← sum_tmul, h]
    | ha x y hx hy =>
      simp only [map_add, LinearMap.add_apply, tmul_add, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
  · simp only [map_sum, LinearMap.sum_apply, toHomDual_tmul_apply, ← map_smul]
    rw [← map_sum, BimoduleRightDual.sum_apply_smul_eq_of_sum_op_smul_eq v f h]

/-- **`M ⊗_R N ≃ Hom_R(M*, N)`** for a finite projective right module `M` and a left module `N`. -/
def homDualEquiv : BalancedTensorProduct k R M N ≃+ (BimoduleRightDual R M →ₗ[R] N) :=
  .ofBijective (toHomDual k R M N) (bijective_toHomDual k R M N)

@[simp]
theorem homDualEquiv_apply (z : BalancedTensorProduct k R M N) :
    homDualEquiv k R M N z = toHomDual k R M N z :=
  (rfl)

end TauCeti.BalancedTensorProduct

end
