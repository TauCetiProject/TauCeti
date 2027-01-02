/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Derivative bounds on compact sets from local Lipschitz bounds

If a map is Lipschitz near every point of a compact set `K`, then its derivative is bounded on `K`
(`IsCompact.exists_forall_norm_fderiv_le_of_lipschitzOnWith`). No condition is needed away from `K`,
and the map need not be differentiable: at the points where it is not, the value of `fderiv` is `0`.
The case of a locally Lipschitz map is
`LocallyLipschitz.exists_forall_norm_fderiv_le_of_isCompact`, and that of a map locally Lipschitz on
an open set containing `K` is `LocallyLipschitzOn.exists_forall_norm_fderiv_le_of_isCompact`.
-/

public section

open scoped NNReal Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {K : Set E}

/-- The derivative of a map that is Lipschitz near every point of a compact set is bounded on that
set. At points where the map is not differentiable the value of `fderiv` is `0`. -/
theorem IsCompact.exists_forall_norm_fderiv_le_of_lipschitzOnWith (hK : IsCompact K)
    (hf : ∀ x ∈ K, ∃ C : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith C f V) :
    ∃ C : ℝ≥0, ∀ x ∈ K, ‖fderiv 𝕜 f x‖ ≤ C := by
  obtain ⟨C, U, hU, hC⟩ := hK.exists_mem_nhdsSet_lipschitzOnWith hf
  exact ⟨C, fun x hx ↦ norm_fderiv_le_of_lipschitzOn 𝕜 (mem_nhdsSet_iff_forall.1 hU x hx) hC⟩

/-- The derivative of a locally Lipschitz map is bounded on every compact set. -/
theorem LocallyLipschitz.exists_forall_norm_fderiv_le_of_isCompact (hf : LocallyLipschitz f)
    (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ x ∈ K, ‖fderiv 𝕜 f x‖ ≤ C :=
  hK.exists_forall_norm_fderiv_le_of_lipschitzOnWith fun x _ ↦ hf x

/-- The derivative of a map that is locally Lipschitz on an open set is bounded on every compact
subset. -/
theorem LocallyLipschitzOn.exists_forall_norm_fderiv_le_of_isCompact {U : Set E}
    (hf : LocallyLipschitzOn U f) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ≥0, ∀ x ∈ K, ‖fderiv 𝕜 f x‖ ≤ C :=
  hK.exists_forall_norm_fderiv_le_of_lipschitzOnWith fun x hx ↦ by
    simpa only [hU.nhdsWithin_eq (hKU hx)] using hf (hKU hx)
