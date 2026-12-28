/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Projectivity of tensor products over a smaller ring

Mathlib's `Module.Projective.tensorProduct` gives projectivity of `M ⊗[R] N` over an algebra above
the base `R` of the tensor product. This file treats a ring `R` below the base `B`: if `A` is a
projective `B`-module and `M` is a `B`-module which is projective over `R`, then `A ⊗[B] M` is
projective over `R`. The flat counterpart is `Module.Flat.tensorProduct_of_flat`.

## Main results

* `Module.Projective.tensorProduct_of_projective`: if `A` is projective over `B` and `M` is
  projective over `R`, then `A ⊗[B] M` is projective over `R`.
-/

public section

namespace Module

open TensorProduct

variable {R B M : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
  [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]

/-- If `A` is a projective `B`-module and `M` is a `B`-module which is projective over `R`, then
`A ⊗[B] M` is projective over `R`: it is a retract of `A →₀ M`, the tensor product of `A →₀ B`
with `M`. Neither module need be finite, and `B` need not be projective over `R`.
Compare Mathlib's instance `Module.Projective.tensorProduct`, where the semiring acting on the left
factor is an algebra over the base of the tensor product rather than below it. -/
theorem Projective.tensorProduct_of_projective (A : Type*) [AddCommMonoid A] [Module R A]
    [Module B A] [IsScalarTower R B A] [Projective B A] [Projective R M] :
    Projective R (A ⊗[B] M) := by
  classical
  obtain ⟨s, hs⟩ := projective_def'.mp ‹Projective B A›
  let e := finsuppScalarLeft B M A
  have hse : (Finsupp.linearCombination B id).rTensor M ∘ₗ e.symm.toLinearMap ∘ₗ e.toLinearMap ∘ₗ
      s.rTensor M = LinearMap.id := LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      ← LinearMap.rTensor_comp_apply, hs, LinearMap.rTensor_id, LinearMap.id_apply]
  exact .of_split ((e.toLinearMap ∘ₗ s.rTensor M).restrictScalars R)
    (((Finsupp.linearCombination B id).rTensor M ∘ₗ e.symm.toLinearMap).restrictScalars R)
    (congrArg (LinearMap.restrictScalars R) hse)

end Module
