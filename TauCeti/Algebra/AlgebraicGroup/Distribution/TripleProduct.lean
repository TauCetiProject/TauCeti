/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Product
import Mathlib.RingTheory.FiniteStability

/-!
# Exterior products of three distributions

Iterating the exterior product identifies the tensor product of three distribution spaces
with distributions on the product. Over a field, finite type for the first two coordinate
algebras supplies the finite projective jets needed in the two tensor comparisons.
-/

public section

open TensorProduct WithConv

namespace TauCeti.Bialgebra

variable (k A B C : Type*) [Field k] [CommRing A] [CommRing B] [CommRing C]
  [Bialgebra k A] [Bialgebra k B] [Bialgebra k C]
  [Algebra.FiniteType k A] [Algebra.FiniteType k B]

/-- Exterior product of distributions on a product of three affine monoid schemes over a field. -/
noncomputable def distributionAlgebraTripleTensorEquiv :
    ((distributionAlgebra k A ⊗[k] distributionAlgebra k B) ⊗[k] distributionAlgebra k C)
      ≃ₗ[k] distributionAlgebra k ((A ⊗[k] B) ⊗[k] C) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let : Algebra.FiniteType k (A ⊗[k] B) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let : IsNoetherianRing (A ⊗[k] B) := Algebra.FiniteType.isNoetherianRing k _
  let : ∀ n, Module.Finite k (A ⧸ (AugmentationIdeal k A ^ (n + 1))) :=
    fun n ↦ moduleFinite_quotient_augmentationIdeal_pow (IsNoetherian.noetherian _) (n + 1)
  let : ∀ n, Module.Finite k ((A ⊗[k] B) ⧸ (AugmentationIdeal k (A ⊗[k] B) ^ (n + 1))) :=
    fun n ↦ moduleFinite_quotient_augmentationIdeal_pow (IsNoetherian.noetherian _) (n + 1)
  exact (TensorProduct.congr (distributionAlgebraTensorEquiv k A B).toLinearEquiv
    (LinearEquiv.refl k (distributionAlgebra k C))).trans
      (distributionAlgebraTensorEquiv k (A ⊗[k] B) C).toLinearEquiv

/-- On pure tensors the triple tensor comparison is the iterated exterior product. -/
@[simp]
theorem coe_distributionAlgebraTripleTensorEquiv_tmul
    (μ : distributionAlgebra k A) (ν : distributionAlgebra k B) (ξ : distributionAlgebra k C) :
    (distributionAlgebraTripleTensorEquiv k A B C ((μ ⊗ₜ[k] ν) ⊗ₜ[k] ξ) :
      ConvolutionDual k ((A ⊗[k] B) ⊗[k] C)) =
      mulTensor (mulTensor μ.val ν.val) ξ.val := by
  simp only [distributionAlgebraTripleTensorEquiv, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, AlgEquiv.toLinearEquiv_apply,
    distributionAlgebraTensorEquiv_apply, coe_distributionAlgebraTensor_tmul]

end TauCeti.Bialgebra
