/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Topology.Defs.Basic

/-!
# Transporting weak continuity along representation equivalences

Given an equivariant linear equivalence `e : Representation.Equiv ρ₁ ρ₂` between representations of
a topological monoid `G` on `k`-modules `V₁` and `V₂`, weak continuity against `k`-linear maps into
a topological `k`-module `E` transfers across `e`
(`Representation.Equiv.continuous_linearMap_apply_iff`).

## Provenance

* Inspired by the Galois-action continuity transport in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

section ContinuousAction

variable {k G V₁ V₂ E : Type*} [Semiring k] [Monoid G] [TopologicalSpace G]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  [AddCommMonoid E] [Module k E] [TopologicalSpace E]
  {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}

/-- If `g ↦ (l ∘ e) (ρ₁ g (e⁻¹ y))` is continuous for an equivariant linear equivalence
`e : Representation.Equiv ρ₁ ρ₂`, then `g ↦ l (ρ₂ g y)` is continuous. -/
theorem Representation.Equiv.continuous_linearMap_apply (e : Representation.Equiv ρ₁ ρ₂)
    {y : V₂} {l : V₂ →ₗ[k] E}
    (h : Continuous fun g : G ↦ (l.comp e.toLinearMap) (ρ₁ g (e.symm y))) :
    Continuous fun g : G ↦ l (ρ₂ g y) := by
  have heq : (fun g : G ↦ l (ρ₂ g y)) = fun g : G ↦ (l.comp e.toLinearMap) (ρ₁ g (e.symm y)) := by
    funext g
    have hρ := Representation.IntertwiningMap.isIntertwining ρ₁ ρ₂ e.toIntertwiningMap g (e.symm y)
    rw [Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.apply_symm_apply] at hρ
    rw [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap, hρ]
  rwa [heq]

/-- Weak continuity of a representation against `k`-linear maps into a topological `k`-module `E` is
invariant under equivariant linear equivalences. -/
theorem Representation.Equiv.continuous_linearMap_apply_iff (e : Representation.Equiv ρ₁ ρ₂) :
    (∀ (x : V₁) (l : V₁ →ₗ[k] E), Continuous fun g : G ↦ l (ρ₁ g x)) ↔
      (∀ (y : V₂) (l : V₂ →ₗ[k] E), Continuous fun g : G ↦ l (ρ₂ g y)) :=
  ⟨fun h y l ↦ e.continuous_linearMap_apply (h (e.symm y) (l.comp e.toLinearMap)),
   fun h x l ↦ e.symm.continuous_linearMap_apply (h (e x) (l.comp e.symm.toLinearMap))⟩

end ContinuousAction
