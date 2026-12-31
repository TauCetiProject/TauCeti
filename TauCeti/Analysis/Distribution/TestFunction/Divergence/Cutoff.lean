/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Divergence of cutoffs of the identity field

A test vector field on an open set can be chosen to agree with the identity near any point of
that set. Its divergence there is the dimension of the space.
-/

public section

open Module TopologicalSpace
open scoped ContDiff Distributions Topology

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

/-- Near each point of an open set, some test vector field has divergence equal to the
dimension. -/
theorem exists_divergenceCLM_eventuallyEq_finrank {x : E} (hx : x ∈ Ω) :
    ∃ φ : 𝓓(Ω, E), divergenceCLM φ =ᶠ[𝓝 x] fun _ ↦ (finrank ℝ E : ℝ) := by
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_eventually_eq_one_nhds (n := ⊤) hx
  let φ : 𝓓(Ω, E) := TauCeti.smulTestField (b := id) contDiffOn_id ψ
  have hφ : ⇑φ =ᶠ[𝓝 x] id := hψ.mono fun y hy ↦ by simp [φ, hy]
  refine ⟨φ, (hφ.fderiv (𝕜 := ℝ)).mono fun y hy ↦ ?_⟩
  rw [divergenceCLM_apply, hy, fderiv_id]
  exact LinearMap.trace_id ℝ E

end TestFunction
