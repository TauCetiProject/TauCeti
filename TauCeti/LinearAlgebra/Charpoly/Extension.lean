/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.LinearAlgebra.Prod.Shear
import Mathlib.Algebra.Exact.Basic
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# The characteristic polynomial of an extension of an endomorphism

Let `M` be identified with a product `V × W` of finite free modules. An endomorphism of `M` that
extends an endomorphism `a` of `V` is block upper triangular, with diagonal blocks `a` and an
endomorphism of `W`. Its characteristic polynomial is the product of those of the two diagonal
blocks, and does not depend on the off-diagonal one.

## Main results

* `LinearEquiv.charpoly_endExtensionEquiv`: the characteristic polynomial of the endomorphism given
  by `LinearEquiv.endExtensionEquiv`.
-/

public section

namespace LinearEquiv

variable {K V W M : Type*} [CommRing K] [AddCommGroup V] [Module K V] [Module.Free K V]
  [Module.Finite K V] [AddCommGroup W] [Module K W] [Module.Free K W] [Module.Finite K W]
  [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M]

/-- The endomorphism of `M ≃ V × W` with blocks `b.1 : W → V` and `b.2 : W → W` that extends the
endomorphism `a` of `V` has characteristic polynomial `χ_a χ_{b.2}`. -/
@[simp]
theorem charpoly_endExtensionEquiv (e : (V × W) ≃ₗ[K] M) (a : Module.End K V)
    (b : (W →ₗ[K] V) × Module.End K W) :
    (e.endExtensionEquiv a b).val.charpoly = a.charpoly * b.2.charpoly := by
  refine LinearMap.charpoly_eq_mul_of_exact (i := e.toLinearMap ∘ₗ LinearMap.inl K V W)
    (π := LinearMap.snd K V W ∘ₗ e.symm.toLinearMap)
    (e.injective.comp (LinearMap.inl_injective (R := K)))
    ((LinearMap.snd_surjective (R := K)).comp e.symm.surjective)
    ((LinearEquiv.conj_exact_iff_exact _ _ e).mpr Function.Exact.inl_snd)
    (e.endExtensionEquiv a b).property (LinearMap.ext fun v ↦ ?_)
  obtain ⟨x, rfl⟩ := e.surjective v
  simp

end LinearEquiv
