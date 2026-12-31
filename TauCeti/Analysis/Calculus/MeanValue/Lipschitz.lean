/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Lipschitz constants from real derivative bounds

A differentiable map whose derivative satisfies `‖f′ x‖ ≤ C` for a real `C` is
`C.toNNReal`-Lipschitz (`TauCeti.lipschitzWith_of_norm_fderiv_le`). This is Mathlib's
`lipschitzWith_of_nnNorm_fderiv_le` with the bound on the real norm, the form in which derivative
bounds usually arise; it saves converting the bound to an `ℝ≥0` constant at each use.

The `HasFDerivAt` form with an `ℝ≥0` constant is `TauCeti.lipschitzWith_of_norm_hasFDerivAt_le` in
`TauCeti.Analysis.Calculus.MeanValue`.

Likewise, a map differentiable on an open convex set `U`, with derivative of norm at most `C`
there, is `C`-Lipschitz on `U` (`DifferentiableOn.lipschitzOnWith_of_norm_fderiv_le`): this is
Mathlib's `Convex.lipschitzOnWith_of_nnNorm_fderiv_le`, with the pointwise differentiability read
off from differentiability on the open set and the bound stated on the real norm.

In the other direction, the derivative of a locally Lipschitz map is bounded on every compact set
(`LocallyLipschitz.exists_forall_norm_fderiv_le_of_isCompact`).

These lemmas are kept in a separate module depending only on Mathlib's mean value theorem and on
topological facts about Lipschitz maps, so that their users need not import that larger file.
-/

public section

namespace TauCeti

/-- The mean value theorem with a real derivative bound: a differentiable map with `‖f′ x‖ ≤ C`
at every point is `C.toNNReal`-Lipschitz. This is Mathlib's `lipschitzWith_of_nnNorm_fderiv_le`,
stated with the real norm. -/
theorem lipschitzWith_of_norm_fderiv_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E → F} (hf : Differentiable 𝕜 f) {C : ℝ}
    (hC : ∀ x, ‖fderiv 𝕜 f x‖ ≤ C) : LipschitzWith C.toNNReal f :=
  lipschitzWith_of_nnNorm_fderiv_le hf fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact le_max_of_le_left (hC x)

end TauCeti

/-- **A map with bounded derivative is Lipschitz.** On an open convex set `U`, a map that is
differentiable on `U` with derivative of norm at most `C` there is `C`-Lipschitz on `U`. -/
theorem DifferentiableOn.lipschitzOnWith_of_norm_fderiv_le {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {U : Set E} {C : NNReal}
    (hf : DifferentiableOn 𝕜 f U) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hb : ∀ x ∈ U, ‖fderiv 𝕜 f x‖ ≤ C) : LipschitzOnWith C f U :=
  hUc.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := 𝕜)
    (fun _ hx ↦ hf.differentiableAt (hU.mem_nhds hx)) fun x hx ↦ NNReal.coe_le_coe.1 (hb x hx)

/-- The derivative of a locally Lipschitz map is bounded on every compact set. At points where the
map is not differentiable the value of `fderiv` is `0`. -/
theorem LocallyLipschitz.exists_forall_norm_fderiv_le_of_isCompact {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E → F} (hf : LocallyLipschitz f) {K : Set E} (hK : IsCompact K) :
    ∃ C : NNReal, ∀ x ∈ K, ‖fderiv 𝕜 f x‖ ≤ C := by
  obtain ⟨C, U, hU, hC⟩ := hK.exists_mem_nhdsSet_lipschitzOnWith fun x _ ↦ hf x
  exact ⟨C, fun x hx ↦ norm_fderiv_le_of_lipschitzOn 𝕜 (mem_nhdsSet_iff_forall.1 hU x hx) hC⟩
