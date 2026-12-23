/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.Algebra.Module.Trace.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Generation by a projective module

A projective module generates a module exactly when it generates its projective cover.
Consequently any ideal annihilating the generator also annihilates the cover.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {R : Type*} [Semiring R] {U : Type*} [AddCommMonoid U] [Module R U]

section

variable {P : Type*} [AddCommMonoid P] [Module R P] {M : Type*} [AddCommMonoid M] [Module R M]

/-- An ideal killing a module kills its trace in any target. -/
theorem Module.smul_trace_eq_bot {I : Ideal R} (h : I • (⊤ : Submodule R U) = ⊥)
    (M : Type*) [AddCommMonoid M] [Module R M] : I • trace R U M = ⊥ := by
  have hle : trace R U M ≤ ⨆ f : U →ₗ[R] M, LinearMap.range f :=
    (trace_le_iff _).mpr fun f ↦ le_iSup _ f
  refine eq_bot_mono (Submodule.smul_mono (le_refl I) hle) ?_
  rw [Submodule.smul_iSup]
  refine iSup_eq_bot.mpr fun f ↦ ?_
  rw [← Submodule.map_top, ← Submodule.map_smul'', h, Submodule.map_bot]

/-- For a projective source, taking its trace commutes with passage to a quotient. -/
theorem Module.map_trace_of_surjective [Module.Projective R U] {p : P →ₗ[R] M}
    (hp : Function.Surjective p) : (trace R U P).map p = trace R U M := by
  refine le_antisymm (map_trace_le p) ((trace_le_iff _).mpr fun f ↦ ?_)
  obtain ⟨g, rfl⟩ := Module.projective_lifting_property p f hp
  rw [LinearMap.range_comp]
  exact Submodule.map_mono (range_le_trace g)

end

variable {P : Type*} [AddCommGroup P] [Module R P] {M : Type*} [AddCommGroup M] [Module R M]

/-- Generation by a projective module passes both ways across a projective cover. -/
theorem IsProjectiveCover.trace_eq_top_iff [Module.Projective R U] {p : P →ₗ[R] M}
    (hp : IsProjectiveCover p) : Module.trace R U P = ⊤ ↔ Module.trace R U M = ⊤ := by
  rw [← Module.map_trace_of_surjective hp.surjective]
  refine ⟨fun h ↦ by rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr hp.surjective],
    fun h ↦ ?_⟩
  have hs : Function.Surjective (p ∘ₗ (Module.trace R U P).subtype) := by
    rwa [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype]
  simpa only [Submodule.range_subtype] using
    LinearMap.range_eq_top.mpr (hp.isSuperfluous_ker.surjective_of_surjective_comp hs)

end TauCeti
