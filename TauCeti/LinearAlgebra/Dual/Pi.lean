/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi

/-!
# Duality for finite products

A functional obtained by summing a finite family of independent component functionals
gives a duality on the product.
-/

public section

namespace TauCeti

/-- A pairing that is the sum of bijective component pairings is bijective on a finite product. -/
theorem bijective_of_sum_component_dualPairings {K : Type*} [Semiring K]
    {I : Type*} [Fintype I] {A V : Type*} {B M : I → Type*}
    [AddCommMonoid V] [Module K V] [∀ i, AddCommMonoid (M i)] [∀ i, Module K (M i)]
    (e : A ≃ ∀ i, B i) (H : V ≃ₗ[K] ∀ i, M i)
    (T : ∀ i, B i ≃ Module.Dual K (M i)) (f : A → Module.Dual K V)
    (hf : ∀ a x, f a x = ∑ i, T i (e a i) (H x i)) : Function.Bijective f := by
  classical
  let s := LinearMap.lsum (M := K) K M ℕ
  let b := Equiv.piCongrRight T
  let transport := (H.symm.congrLeft K ℕ).toEquiv
  have h (a : A) : f a = transport (s (b (e a))) := by
    ext x
    have htransport (ℓ : Module.Dual K (∀ i, M i)) : transport ℓ x = ℓ (H x) := by
      simp [transport, LinearEquiv.congrLeft_apply]
    simp only [hf, htransport, b, s, LinearMap.lsum_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, Equiv.piCongrRight_apply, Pi.map_apply, LinearMap.comp_apply]
  rw [funext h]
  exact (transport.bijective.comp s.bijective).comp (b.bijective.comp e.bijective)

end TauCeti
