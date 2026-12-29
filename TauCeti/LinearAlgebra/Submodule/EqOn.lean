/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Pointwise equality on generated submodules

Additive monoid homomorphisms agree on a supremum of submodules exactly when they agree on
every member of the family (`Submodule.eqOn_iSup_iff`). In particular, a spanning family
determines such a map (`Submodule.hom_ext_of_iSup_eq_top`).

For a single new generator it suffices to compare the maps at that generator and on the
original submodule if both maps also respect scalar multiplication through the same function
(`Submodule.eqOn_sup_span_singleton_iff`). This applies in particular to semilinear maps.
-/

public section

namespace Submodule

variable {R M N F G : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [FunLike F M N] [FunLike G M N]

section Family

variable [AddZero N] [AddMonoidHomClass F M N] {ι : Sort*} {A : ι → Submodule R M}

/-- Two additive monoid homomorphisms agree on the supremum of a family of submodules
if and only if they agree on each member. -/
theorem eqOn_iSup_iff [AddMonoidHomClass G M N] {f : F} {g : G} :
    Set.EqOn f g ↑(⨆ i, A i) ↔ ∀ i, Set.EqOn f g (A i) := by
  refine ⟨fun h i _ hx ↦ h (mem_iSup_of_mem i hx), ?_⟩
  intro h x hx
  refine iSup_induction A (motive := fun y ↦ f y = g y) hx (fun i _ hy ↦ h i hy) ?_ ?_
  · rw [map_zero, map_zero]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz]

/-- Additive monoid homomorphisms are determined by their values on any spanning family of
submodules. -/
theorem hom_ext_of_iSup_eq_top (hA : ⨆ i, A i = ⊤) {f g : F}
    (h : ∀ i, ∀ x ∈ A i, f x = g x) : f = g :=
  DFunLike.ext _ _ fun x ↦ eqOn_iSup_iff.2 h (eq_top_iff'.mp hA x)

end Family

/-- Two additive maps compatible with scalar multiplication through the same `σ` agree on
`W ⊔ R ∙ x` if and only if they agree on `W` and at `x`. -/
theorem eqOn_sup_span_singleton_iff {S : Type*} [Add N] [SMul S N] {σ : R → S}
    [AddHomClass F M N] [MulActionSemiHomClass F σ M N]
    [AddHomClass G M N] [MulActionSemiHomClass G σ M N]
    {f : F} {g : G} {W : Submodule R M} {x : M} :
    Set.EqOn f g ↑(W ⊔ span R {x}) ↔ Set.EqOn f g W ∧ f x = g x := by
  refine ⟨fun h ↦ ⟨fun _ hy ↦ h (mem_sup_left hy),
    h (mem_sup_right (mem_span_singleton_self x))⟩, ?_⟩
  rintro ⟨hW, hx⟩ y hy
  obtain ⟨w, hw, z, hz, rfl⟩ := mem_sup.mp hy
  obtain ⟨r, rfl⟩ := mem_span_singleton.mp hz
  rw [map_add, map_add, hW hw, map_smulₛₗ, map_smulₛₗ, hx]

end Submodule
