/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Exact pairs for group homomorphisms and semilinear equivalences

For a monoid homomorphism `f : G →* M` out of a group `G`, the kernel inclusion `f.ker.subtype`
and `f` form an exact pair (`MonoidHom.mulExact_subtype_ker_map`), with additive counterpart
`AddMonoidHom.exact_subtype_ker_map`.

An exact pair of linear maps `M₁ → M₂ → M₃` stays exact after conjugating each term by a
semilinear equivalence over a ring isomorphism (`Function.Exact.conj_semilinearEquiv`); this
transports resolutions from one ring to an isomorphic one.
-/

public section

namespace MonoidHom

/-- The kernel inclusion `f.ker.subtype` and `f` form an exact pair. -/
@[to_additive
  /-- The kernel inclusion `f.ker.subtype` and `f` form an exact pair. -/]
theorem mulExact_subtype_ker_map {G M : Type*} [Group G] [MulOneClass M] (f : G →* M) :
    Function.MulExact f.ker.subtype f :=
  fun y ↦ ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩

end MonoidHom

namespace Function.Exact

variable {R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S} {τ : S →+* R}
  [RingHomInvPair σ τ] [RingHomInvPair τ σ] {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid N₁] [AddCommMonoid N₂]
  [AddCommMonoid N₃] [Module R M₁] [Module R M₂] [Module R M₃] [Module S N₁] [Module S N₂]
  [Module S N₃]

/-- **Exactness transports along semilinear equivalences.** If `M₁ → M₂ → M₃` is exact and
`eᵢ : Mᵢ ≃ Nᵢ` are `σ`-semilinear equivalences, the conjugated pair `N₁ → N₂ → N₃` is exact. -/
theorem conj_semilinearEquiv {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (h : Exact f g)
    (e₁ : M₁ ≃ₛₗ[σ] N₁) (e₂ : M₂ ≃ₛₗ[σ] N₂) (e₃ : M₃ ≃ₛₗ[σ] N₃) :
    Exact (e₂.toLinearMap ∘ₛₗ f ∘ₛₗ e₁.symm.toLinearMap)
      (e₃.toLinearMap ∘ₛₗ g ∘ₛₗ e₂.symm.toLinearMap) :=
  of_ladder_addEquiv_of_exact e₁.toAddEquiv e₂.toAddEquiv e₃.toAddEquiv
    (f₁₂ := f.toAddMonoidHom) (f₂₃ := g.toAddMonoidHom)
    (g₁₂ := (e₂.toLinearMap ∘ₛₗ f ∘ₛₗ e₁.symm.toLinearMap).toAddMonoidHom)
    (g₂₃ := (e₃.toLinearMap ∘ₛₗ g ∘ₛₗ e₂.symm.toLinearMap).toAddMonoidHom) (by ext; simp)
    (by ext; simp) h

end Function.Exact
