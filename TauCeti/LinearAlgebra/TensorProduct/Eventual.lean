/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.LinearAlgebra.Span.Eventual

/-!
# Eventual triviality after extension of scalars

`Filter.eventually_eq_one_of_span_eq_top_of_commute` tests an endomorphism on the
pure tensors of a finite generating set over a second semiring.

## Provenance

Generalized from the inertia argument in Tau Ceti's period ring theory, adapted from
`grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Crystalline/Regularity.lean`.
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

/-- Suppose `V` is finite over `R` and `D` spans `B ⊗[A] V` over `B`. If each element of
`D` is eventually fixed by `σ g`, then eventually every `B`-linear map agreeing with `σ g`
on `D` and commuting with the base change of the `R`-action is the identity. -/
theorem Filter.eventually_eq_one_of_span_eq_top_of_commute
    {A B R G V : Type*} [CommSemiring A] [Semiring B] [Algebra A B] [Semiring R]
    [AddCommMonoid V] [Module A V] [Module R V] [SMulCommClass R A V] [Module.Finite R V]
    {l : Filter G} {D : Set (B ⊗[A] V)} (hD : Submodule.span B D = ⊤)
    (σ : G → (B ⊗[A] V) → (B ⊗[A] V)) (hf : ∀ d ∈ D, ∀ᶠ g in l, σ g d = d) :
    ∀ᶠ g in l, ∀ β : Module.End B (B ⊗[A] V),
      (∀ r : R, Commute ((DistribSMul.toLinearMap A V r).baseChange B) β) →
      (∀ d ∈ D, β d = σ g d) → β = 1 := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := V)
  filter_upwards [Filter.eventually_forall_apply_eq_of_subset_span (B := B) σ hf
    (S.image ((1 : B) ⊗ₜ[A] ·)) (by rw [hD]; exact fun _ _ ↦ Submodule.mem_top)]
    with g hg β hc hβ
  refine LinearMap.ext_one_tmul fun x ↦ ?_
  have hx : x ∈ Submodule.span R (S : Set V) := hS.symm ▸ Submodule.mem_top
  have h1 : β ((1 : B) ⊗ₜ[A] x) = (1 : B) ⊗ₜ[A] x :=
    Submodule.span_induction
      (fun v hv ↦ hg β hβ _ (Finset.mem_image_of_mem _ hv)) (by simp)
      (fun _ _ _ _ hx₁ hx₂ ↦ by rw [tmul_add, map_add, hx₁, hx₂])
      (fun r x₁ _ hx₁ ↦ by
        have hc := LinearMap.congr_fun (hc r).eq ((1 : B) ⊗ₜ[A] x₁)
        simpa only [mul_apply_eq_comp, LinearMap.baseChange_tmul,
          DistribSMul.toLinearMap_apply, hx₁] using hc.symm) hx
  exact h1
