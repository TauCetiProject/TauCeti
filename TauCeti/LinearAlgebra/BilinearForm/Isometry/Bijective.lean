/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.FiniteType

/-!
# Isometric endomorphisms of a form with bijective Gram map

An endomorphism `f` of a finite module `M` over a commutative ring which preserves a bilinear form
`B` with bijective Gram map `M → M^*` is bijective: it has the left inverse `B⁻¹ fᵀ B`, which is a
surjective endomorphism of `M` and hence bijective. No assumption on zero divisors is made. Over a
domain, for a finite free module, it is enough that `B` is left-separating, see
`TauCeti.BilinForm.IsIsometry.bijective`.

## Main results

* `TauCeti.BilinForm.IsIsometry.bijective_of_bijective`: the statement above.
-/

public section

open Function Module

namespace TauCeti.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  {B : LinearMap.BilinForm R M} {f : M →ₗ[R] M}

/-- An isometric endomorphism of a finite module, for a bilinear form with bijective Gram map, is
bijective. -/
theorem IsIsometry.bijective_of_bijective (hf : IsIsometry B f) (hB : Bijective B) :
    Bijective f := by
  let e : M ≃ₗ[R] Dual R M := .ofBijective B hB
  let h : M →ₗ[R] M := e.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ e.toLinearMap
  have hinv : LeftInverse h f := fun x ↦ e.injective <| LinearMap.ext fun y ↦ by
    simp [h, e, hf.apply x y]
  -- The left inverse is surjective, hence bijective.
  have hbij := OrzechProperty.bijective_of_surjective_endomorphism h hinv.surjective
  exact ⟨hinv.injective, (hinv.rightInverse_of_injective hbij.1).surjective⟩

end TauCeti.BilinForm
