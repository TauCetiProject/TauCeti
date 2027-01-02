/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Module.Submodule.Superfluous
public import TauCeti.Algebra.Module.Trace.Basic

/-!
# Generation by a projective module

The trace of a projective module in any target is the product of its trace ideal
with that target (`Module.trace_eq_smul_top`).

Generation by a projective module is preserved and reflected by a surjection with
superfluous kernel. In particular this applies to a projective cover.
The Loewy length argument in `ProjectiveCover/Loewy` combines this transfer of generation
with `Module.smul_trace_eq_bot` to control the radical powers that annihilate the cover.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {R : Type*} [Semiring R] {U : Type*} [AddCommMonoid U] [Module R U]

section

variable {P : Type*} [AddCommMonoid P] [Module R P] {M : Type*} [AddCommMonoid M] [Module R M]

/-- For a projective source, taking its trace commutes with passage to a quotient. -/
theorem Module.map_trace_of_surjective [Module.Projective R U] {p : P →ₗ[R] M}
    (hp : Function.Surjective p) : (trace R U P).map p = trace R U M := by
  refine le_antisymm (map_trace_le p) ((trace_le_iff _).mpr fun f ↦ ?_)
  obtain ⟨g, rfl⟩ := Module.projective_lifting_property p f hp
  rw [LinearMap.range_comp]
  exact Submodule.map_mono (range_le_trace g)

variable (R U M) in
/-- The trace of a projective module in any target is the action of its trace ideal
on that target. -/
theorem Module.trace_eq_smul_top [Module.Projective R U] :
    trace R U M = (trace R U R : Ideal R) • (⊤ : Submodule R M) := by
  refine le_antisymm ((trace_le_iff _).mpr ?_) (Submodule.smul_le.mpr ?_)
  · intro f
    -- Lift to the free module on M. Each coordinate of the lift lands in the trace ideal.
    obtain ⟨g, rfl⟩ := Module.projective_lifting_property (Finsupp.linearCombination R id) f
      (Finsupp.linearCombination_id_surjective R M)
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
    exact range_le_trace (FunLike.evalLinearMap R (M →₀ R) m ∘ₗ g) ⟨x, rfl⟩
  · intro a ha m _
    exact map_trace_le (LinearMap.toSpanSingleton R M m) ⟨a, ha, rfl⟩

end

variable {P : Type*} [AddCommGroup P] [Module R P] {M : Type*} [AddCommGroup M] [Module R M]

/-- A projective module generates the source of a surjection with superfluous kernel
if and only if it generates the target. -/
theorem IsSuperfluous.trace_eq_top_iff [Module.Projective R U] {p : P →ₗ[R] M}
    (hker : IsSuperfluous (LinearMap.ker p)) (hp : Function.Surjective p) :
    Module.trace R U P = ⊤ ↔ Module.trace R U M = ⊤ := by
  rw [← Module.map_trace_of_surjective hp]
  refine ⟨fun h ↦ by rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr hp],
    fun h ↦ ?_⟩
  have hs : Function.Surjective (p ∘ₗ (Module.trace R U P).subtype) := by
    rwa [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype]
  simpa only [Submodule.range_subtype] using
    LinearMap.range_eq_top.mpr (hker.surjective_of_surjective_comp hs)

end TauCeti
