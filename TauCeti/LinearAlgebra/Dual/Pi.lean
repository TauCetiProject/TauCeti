/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Pi

/-!
# Duality for finite products

A functional obtained by summing a finite family of independent component functionals
gives a duality on the product. `TauCeti.sumComponentForms` is the linear form on a finite product
that sums linear forms on the factors.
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

section SumComponentForms

variable {R M ι : Type*} {N : ι → Type*} [Semiring R] [Fintype ι] [AddCommMonoid M] [Module R M]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]

/-- The sum of linear forms on the factors of a finite product decomposition `e : M ≃ ∀ i, N i`:
the form `x ↦ ∑ i, f i (e x i)` on `M`. -/
def sumComponentForms (e : M ≃ₗ[R] ∀ i, N i) (f : ∀ i, Module.Dual R (N i)) :
    Module.Dual R M :=
  ∑ i, (f i).comp ((LinearMap.proj i).comp e.toLinearMap)

/-- The sum of linear forms on the factors evaluates componentwise. -/
@[simp]
theorem sumComponentForms_apply (e : M ≃ₗ[R] ∀ i, N i) (f : ∀ i, Module.Dual R (N i))
    (x : M) : sumComponentForms e f x = ∑ i, f i (e x i) := by
  simp only [sumComponentForms, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap]

/-- The sum of linear forms on the factors is surjective as soon as one of the forms is. -/
theorem sumComponentForms_surjective (e : M ≃ₗ[R] ∀ i, N i)
    (f : ∀ i, Module.Dual R (N i)) (i : ι) (hf : Function.Surjective (f i)) :
    Function.Surjective (sumComponentForms e f) := by
  classical
  intro c
  obtain ⟨a, rfl⟩ := hf c
  refine ⟨e.symm (Pi.single i a), ?_⟩
  rw [sumComponentForms_apply, LinearEquiv.apply_symm_apply,
    Fintype.sum_eq_single i (fun j hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero]),
    Pi.single_eq_same]

end SumComponentForms

end TauCeti
