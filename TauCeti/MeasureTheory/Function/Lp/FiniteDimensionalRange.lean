/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Submodule
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite-dimensional ranges of simple Bochner functions

A finite-dimensional family of simple Bochner functions takes values in a common
finite-dimensional subspace of the fibre. This permits simultaneous transport of the
whole family through an almost isometric embedding of that subspace.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

attribute [local instance] Lp.simpleFunc.normedSpace

namespace LinearMap

variable {𝕜 E V Ω : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] [MeasurableSpace Ω]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}

/-- A finite-dimensional linear family of simple Bochner functions has its values almost
everywhere in one finite-dimensional subspace of the fibre. The measure and exponent,
including exponent infinity, are arbitrary. -/
theorem exists_finiteDimensional_forall_mem_lp (U : V →ₗ[𝕜] Lp.simpleFunc E p μ) :
    ∃ S : Submodule 𝕜 E, FiniteDimensional 𝕜 S ∧
      ∀ x, (U x : Lp E p μ) ∈ S.lp p μ := by
  classical
  let b := Module.finBasis 𝕜 V
  let A : Set E := ⋃ i, Set.range (Lp.simpleFunc.toSimpleFunc (U (b i)))
  have hA : A.Finite :=
    Set.finite_iUnion fun i ↦ (Lp.simpleFunc.toSimpleFunc (U (b i))).finite_range
  let S := Submodule.span 𝕜 A
  refine ⟨S, FiniteDimensional.span_of_finite 𝕜 hA, ?_⟩
  have hb (i) : (U (b i) : Lp E p μ) ∈ S.lp p μ := by
    rw [Submodule.mem_lp_iff]
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (U (b i))] with ω hω
    rw [← hω]
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨ω, rfl⟩⟩)
  intro x
  rw [← b.sum_repr x, map_sum]
  simpa using (Submodule.sum_mem (S.lp p μ)
    (fun i _ ↦ Submodule.smul_mem _ (b.repr x i) (hb i)))

end LinearMap
