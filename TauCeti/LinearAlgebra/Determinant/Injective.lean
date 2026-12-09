/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Endomorphisms whose range contains a multiple of the module

Let `M` be a free module of finite rank over a commutative ring `R`, and `c ∈ R` a
non-zero-divisor. An endomorphism `f` of `M` whose range contains `c • M` is injective: lifting
`c • bᵢ` along `f` for a basis `(bᵢ)` gives `g` with `f ∘ g = c • id`, so `det f` divides
`c ^ rank M` and is a non-zero-divisor, and `LinearMap.injective_of_det_mem_nonZeroDivisors`
applies. Equivalently, a map between free modules of the same finite rank whose cokernel is killed
by a non-zero-divisor is injective. This is how one sees that the linearized Frobenius of a Kisin
module of finite `E`-height is injective.

## Main results

* `LinearMap.injective_of_smul_mem_range`: an endomorphism of a free module of finite rank whose
  range contains `c • M` for a non-zero-divisor `c` is injective.
-/

public section

open Module

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An endomorphism of a free module of finite rank whose range contains `c • M`, for a
non-zero-divisor `c`, is injective: its determinant divides a power of `c`. -/
theorem injective_of_smul_mem_range [Module.Free R M] [Module.Finite R M] {f : M →ₗ[R] M}
    {c : R} (hc : c ∈ nonZeroDivisors R) (hf : ∀ x, c • x ∈ range f) :
    Function.Injective f := by
  let b := Free.chooseBasis R M
  choose y hy using fun i ↦ hf (b i)
  -- `f ∘ g = c • id` for the map `g` sending `bᵢ` to a preimage of `c • bᵢ`.
  have hdet := congrArg LinearMap.det (b.ext (f₁ := f ∘ₗ b.constr R y)
    (f₂ := c • LinearMap.id) fun i ↦ by simp [hy])
  rw [det_comp, det_smul, det_id, mul_one] at hdet
  exact injective_of_det_mem_nonZeroDivisors
    (mul_mem_nonZeroDivisors.mp (hdet ▸ pow_mem hc _)).1

end LinearMap
