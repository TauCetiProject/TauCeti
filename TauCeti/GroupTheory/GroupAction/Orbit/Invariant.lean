/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Invariance and saturation under a group action

An invariant block is exactly a set that equals its saturation under the orbit quotient.
This identifies invariance under the action with invariance for the associated setoid.

Invariant functions detect invariant sets and orbits. Let `ψ : N → M` be a map into a `G`-set, let
`A ⊆ M` and `B ⊆ N`, and compare invariant functions on `M` along `A` with their restrictions along
`ψ` to `B`. If agreement on `A` implies agreement of the restrictions, then `ψ` maps `B` into every
invariant set containing `A` (`TauCeti.mapsTo_of_forall_eqOn_comp`). If agreement of the
restrictions implies agreement on `A`, then `ψ '' B` meets the orbit of every point of `A`
(`TauCeti.exists_mem_orbit_of_forall_eqOn`).
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

/-- A set is invariant under a group action exactly when it equals the pullback of its image in
the orbit quotient. -/
@[to_additive isInvariantBlock_iff_preimage_image_addQuotientMk /-- A set is invariant under an
additive group action exactly when it equals the pullback of its image in the orbit quotient. -/]
theorem isInvariantBlock_iff_preimage_image_quotientMk {G X : Type*} [Group G] [MulAction G X]
    {A : Set X} :
    MulAction.IsInvariantBlock G A ↔
      Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' A) = A := by
  refine ⟨fun hA => (subset_preimage_image _ _).antisymm' ?_, fun hA g => ?_⟩
  · rintro x ⟨a, ha, hax⟩
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
      (Quotient.exact hax.symm))
    exact hA g (smul_mem_smul_set ha)
  · rintro _ ⟨a, ha, rfl⟩
    rw [← hA]
    exact ⟨a, ha, (Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit a g))).symm⟩

section InvariantFunctions

variable {G M N : Type*} (R : Type*) [Nontrivial R] [Group G] [MulAction G M] {A : Set M}
  {B : Set N} {ψ : N → M}

/-- If invariant functions which agree on `A` have restrictions along `ψ` which agree on `B`, then
`ψ` maps `B` into every invariant set containing `A`. -/
theorem mapsTo_of_forall_eqOn_comp
    (hAB : ∀ f₁ f₂ : M → R, (∀ (g : G) x, f₁ (g • x) = f₁ x) → (∀ (g : G) x, f₂ (g • x) = f₂ x) →
      EqOn f₁ f₂ A → EqOn (f₁ ∘ ψ) (f₂ ∘ ψ) B)
    {T : Set M} (hT : ∀ (g : G), ∀ x ∈ T, g • x ∈ T) (hAT : A ⊆ T) : MapsTo ψ B T := by
  classical
  obtain ⟨r, s, hrs⟩ := exists_pair_ne R
  have hT' (g : G) (x : M) : g • x ∈ T ↔ x ∈ T :=
    ⟨fun h ↦ by simpa using hT g⁻¹ _ h, hT g x⟩
  intro v hv
  by_contra hvT
  -- Compare the function with value `r` on `T` and `s` off `T` with the constant `r`.
  have h := hAB (fun x ↦ if x ∈ T then r else s) (fun _ ↦ r) (fun g x ↦ by simp only [hT'])
    (fun _ _ ↦ rfl) (fun x hx ↦ by simp [hAT hx]) hv
  exact hrs (by simpa [hvT] using h.symm)

/-- If invariant functions whose restrictions along `ψ` agree on `B` agree on `A`, then the image of
`B` under `ψ` meets the orbit of every point of `A`. -/
theorem exists_mem_orbit_of_forall_eqOn
    (hAB : ∀ f₁ f₂ : M → R, (∀ (g : G) x, f₁ (g • x) = f₁ x) → (∀ (g : G) x, f₂ (g • x) = f₂ x) →
      EqOn (f₁ ∘ ψ) (f₂ ∘ ψ) B → EqOn f₁ f₂ A)
    {x : M} (hx : x ∈ A) : ∃ v ∈ B, ψ v ∈ MulAction.orbit G x := by
  classical
  obtain ⟨r, s, hrs⟩ := exists_pair_ne R
  by_contra! hv
  have horb (g : G) (y : M) : g • y ∈ MulAction.orbit G x ↔ y ∈ MulAction.orbit G x := by
    rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]
  -- Compare the function with value `r` on the orbit of `x` and `s` off it with the constant `s`.
  have h := hAB (fun y ↦ if y ∈ MulAction.orbit G x then r else s) (fun _ ↦ s)
    (fun g y ↦ by simp only [horb]) (fun _ _ ↦ rfl) (fun v hvB ↦ by simp [hv v hvB]) hx
  exact hrs (by simpa [MulAction.mem_orbit_self] using h)

end InvariantFunctions

end TauCeti
