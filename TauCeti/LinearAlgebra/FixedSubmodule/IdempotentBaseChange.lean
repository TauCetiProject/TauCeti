/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of the image of an idempotent

Let `A` be a commutative semiring, let `B` be an `A`-algebra, and let `e` be an
`A`-linear endomorphism of an `A`-module `M` with `e ∘ e = e`. Scalar extension to `B` maps
`range e` onto `range (e.baseChange B)`. This file constructs the induced `B`-linear equivalence
`B ⊗[A] range e ≃ₗ[B] range (e.baseChange B)`. The result needs neither flatness nor finite
generation.

The forward map is the scalar extension of the inclusion of `range e`. The inverse map is the
scalar extension of `e.rangeRestrict`.

## Main definitions

* `LinearMap.idempotentRangeBaseChangeEquiv`: the `B`-linear equivalence
  `B ⊗[A] range e ≃ₗ[B] range (e.baseChange B)`.

## Main results

* `LinearMap.idempotentRangeBaseChangeEquiv_apply_tmul`: the forward map sends `b ⊗ₜ y` to
  `b ⊗ₜ (y : M)`.
* `LinearMap.idempotentRangeBaseChangeEquiv_symm_apply`: the inverse map is the scalar extension
  of `e.rangeRestrict`.

## References

* None. The result is elementary linear algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]

/-- Let `he : e.comp e = e`. Scalar extension to an `A`-algebra `B` gives the
`B`-linear equivalence `B ⊗[A] range e ≃ₗ[B] range (e.baseChange B)`. The forward map is
induced by the inclusion of `range e`. The inverse map is induced by `e.rangeRestrict`. -/
@[expose] def _root_.LinearMap.idempotentRangeBaseChangeEquiv (e : M →ₗ[A] M) (B : Type*)
    [Semiring B] [Algebra A B] (he : e.comp e = e) :
    B ⊗[A] LinearMap.range e ≃ₗ[B] LinearMap.range (e.baseChange B) := by
  have hes : e.comp (LinearMap.range e).subtype = (LinearMap.range e).subtype :=
    LinearMap.ext fun y => by
      obtain ⟨_, x, rfl⟩ := y
      exact LinearMap.congr_fun he x
  have hpι : e.rangeRestrict.comp (LinearMap.range e).subtype = LinearMap.id :=
    LinearMap.ext fun y => by
      obtain ⟨_, x, rfl⟩ := y
      exact Subtype.ext (LinearMap.congr_fun he x)
  have hsub : (LinearMap.range e).subtype.comp e.rangeRestrict = e :=
    LinearMap.ext fun _ => rfl
  have F1 : (LinearMap.baseChange B e.rangeRestrict).comp
      (LinearMap.baseChange B (LinearMap.range e).subtype) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hpι, LinearMap.baseChange_id]
  have F2 : (LinearMap.baseChange B e).comp
      (LinearMap.baseChange B (LinearMap.range e).subtype) =
      LinearMap.baseChange B (LinearMap.range e).subtype := by
    rw [← LinearMap.baseChange_comp, hes]
  have F3 : (LinearMap.baseChange B (LinearMap.range e).subtype).comp
      (LinearMap.baseChange B e.rangeRestrict) = LinearMap.baseChange B e := by
    rw [← LinearMap.baseChange_comp, hsub]
  have F4 : (LinearMap.baseChange B e).comp (LinearMap.baseChange B e) =
      LinearMap.baseChange B e := by
    rw [← LinearMap.baseChange_comp, he]
  refine LinearEquiv.ofLinearMap
    ((LinearMap.baseChange B (LinearMap.range e).subtype).codRestrict
      (LinearMap.range (e.baseChange B)) fun x =>
        LinearMap.mem_range.mpr ⟨LinearMap.baseChange B (LinearMap.range e).subtype x,
          LinearMap.congr_fun F2 x⟩)
    ((LinearMap.baseChange B e.rangeRestrict).comp (LinearMap.range (e.baseChange B)).subtype)
    ?_ ?_
  · refine LinearMap.ext fun y => Subtype.ext ?_
    obtain ⟨_, z, rfl⟩ := y
    exact (LinearMap.congr_fun F3 (LinearMap.baseChange B e z)).trans (LinearMap.congr_fun F4 z)
  · exact LinearMap.ext fun x => LinearMap.congr_fun F1 x

/-- The forward map of `LinearMap.idempotentRangeBaseChangeEquiv` sends a pure tensor `b ⊗ₜ y`
to `b ⊗ₜ (y : M)`. -/
@[simp]
theorem _root_.LinearMap.idempotentRangeBaseChangeEquiv_apply_tmul (e : M →ₗ[A] M)
    (B : Type*) [Semiring B] [Algebra A B] (he : e.comp e = e) (b : B)
    (y : LinearMap.range e) :
    (LinearMap.idempotentRangeBaseChangeEquiv e B he (b ⊗ₜ[A] y) : B ⊗[A] M) =
      b ⊗ₜ[A] (y : M) := by
  simp [LinearMap.idempotentRangeBaseChangeEquiv, LinearMap.baseChange_tmul]

/-- The inverse map of `LinearMap.idempotentRangeBaseChangeEquiv` is the scalar extension of
`e.rangeRestrict`. -/
@[simp]
theorem _root_.LinearMap.idempotentRangeBaseChangeEquiv_symm_apply (e : M →ₗ[A] M)
    (B : Type*) [Semiring B] [Algebra A B] (he : e.comp e = e)
    (x : LinearMap.range (e.baseChange B)) :
    (LinearMap.idempotentRangeBaseChangeEquiv e B he).symm x =
      LinearMap.baseChange B e.rangeRestrict (x : B ⊗[A] M) :=
  rfl

end TauCeti
