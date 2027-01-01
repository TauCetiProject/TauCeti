/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# Outer right actions under left tensoring

Left tensoring an equivariant map preserves equivariance for an action on the right factor.
-/

public section

namespace TauCeti.BalancedTensorProduct

variable (k : Type*) {A : Type*} (M : Type*) {N : Type*} [CommRing k] [Semiring A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N]

attribute [local instance 100] leftModule rightModule

/-- Tensoring on the left carries equivariance of the second factor over to the
outer right action, while retaining linearity over the outer left scalars. -/
theorem lTensorLeft_smul_right (S T : Type*) [Semiring S] [Semiring T] [Module S M]
    [SMulCommClass S k M] [SMulCommClass S Aᵐᵒᵖ M]
    {N' : Type*} [AddCommGroup N'] [Module k N'] [Module A N']
    [Module T N] [SMulCommClass T k N] [SMulCommClass A T N]
    [Module T N'] [SMulCommClass T k N'] [SMulCommClass A T N']
    [LinearMap.CompatibleSMul N N' k A] (g : N →ₗ[A] N')
    (hg : ∀ (t : T) n, g (t • n) = t • g n) (t : T) (z : BalancedTensorProduct k A M N) :
    lTensorLeft k M S g (t • z) = t • lTensorLeft k M S g z := by
  rw [lTensorLeft_apply, lTensorLeft_apply, lTensor_eq_map]
  exact map_smul_right T LinearMap.id (g.restrictScalars k) (fun _ _ ↦ rfl) g.map_smul hg t z

end TauCeti.BalancedTensorProduct
