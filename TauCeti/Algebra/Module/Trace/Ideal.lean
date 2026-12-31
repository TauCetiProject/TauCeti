/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Algebra.Module.Trace.Basic

/-!
# Ideals annihilating module traces

An ideal annihilating a module also annihilates each of its traces, independently of
the target module. This applies in particular to powers of the Jacobson radical.
-/

public section

open scoped Pointwise

namespace TauCeti.Module

variable {R : Type*} [Semiring R] {U : Type*} [AddCommMonoid U] [Module R U]

/-- An ideal killing a module kills its trace in any target. -/
theorem smul_trace_eq_bot {I : Ideal R} (h : I • (⊤ : Submodule R U) = ⊥)
    (M : Type*) [AddCommMonoid M] [Module R M] : I • trace R U M = ⊥ := by
  have hle : trace R U M ≤ ⨆ f : U →ₗ[R] M, LinearMap.range f :=
    (trace_le_iff _).mpr fun f ↦ le_iSup _ f
  refine eq_bot_mono (Submodule.smul_mono (le_refl I) hle) ?_
  rw [Submodule.smul_iSup]
  refine iSup_eq_bot.mpr fun f ↦ ?_
  rw [← Submodule.map_top, ← Submodule.map_smul'', h, Submodule.map_bot]

end TauCeti.Module
