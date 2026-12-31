/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Bounded.CompLeft
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter
import TauCeti.Topology.ContinuousMap.Bounded.StoneCech

/-!
# Superposition on bounded continuous functions with an outer map depending on a parameter

Let `f (a, y)` depend on a parameter `a` in a normed space `P`, possibly infinite-dimensional, and
on a point `y` of a proper normed space `E`. If `f` is jointly `C^n`, the superposition operator
`(a, g) ↦ (t ↦ f (a, g t))` is `C^n` on `P × (α →ᵇ E)`, for the sup norm, on every topological space
`α` (`BoundedContinuousFunction.contDiff_compLeft_prodMk`). No uniformity in `y` is assumed: a
bounded function with values in a proper space takes its values in a compact set. The parameter
space needs no compactness, which is what a perturbation varying in an infinite-dimensional Banach
space requires; for example `f (a, y) = a(y)` for `a` in a Banach space of smooth functions.

The proof reduces to a compact domain, `ContinuousMap.contDiffAt_mkD_comp_prodMk`: a bounded
continuous function with values in a proper space extends to the Stone–Čech compactification, and
the extension is a continuous linear map `BoundedContinuousFunction.stoneCechExtendCLM`.
-/

public section

open Metric
open scoped BoundedContinuousFunction ContDiff

namespace BoundedContinuousFunction

variable {α 𝕜 E : Type*} [TopologicalSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E]

/-- **Superposition with parameters on bounded continuous functions.** Let `f : P × E → F` be
`C^n`, for a normed space `P` of parameters and a proper space `E`. Then the superposition operator
`(a, g) ↦ (t ↦ f (a, g t))` is `C^n` on `P × (α →ᵇ E)`, for the sup norm. -/
theorem contDiff_compLeft_prodMk [IsRCLikeNormedField 𝕜] {P F : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞} {f : P × E → F}
    (hf : ContDiff 𝕜 n f) :
    ContDiff 𝕜 n fun q : P × (α →ᵇ E) ↦ compLeft (fun y ↦ f (q.1, y)) q.2 := by
  -- The restriction of functions on the compactification to `α`.
  let R : C(StoneCech α, F) →L[𝕜] α →ᵇ F :=
    (compContinuousCLM F 𝕜 ⟨stoneCechUnit, continuous_stoneCechUnit⟩).comp
      (ContinuousMap.linearIsometryBoundedOfCompact (StoneCech α) F
        𝕜).toLinearIsometry.toContinuousLinearMap
  have hR (G : C(StoneCech α, F)) (t : α) : R G t = G (stoneCechUnit t) := by
    simp [R]
  have hN : ContDiff 𝕜 n fun q : P × C(StoneCech α, E) ↦
      ContinuousMap.mkD (fun s ↦ f (q.1, q.2 s)) 0 := contDiff_iff_contDiffAt.2 fun _ ↦
    ContinuousMap.contDiffAt_mkD_comp_prodMk n isOpen_univ hf.contDiffOn (fun _ ↦ Set.mem_univ _) 0
  convert R.contDiff.comp (hN.comp
    (contDiff_fst.prodMk ((stoneCechExtendCLM α 𝕜 E).contDiff.comp contDiff_snd))) using 1
  refine funext fun q ↦ ext fun t ↦ ?_
  have hc : Continuous fun y ↦ f (q.1, y) := hf.continuous.comp (Continuous.prodMk_right _)
  rw [compLeft_apply_of_isCompact (isCompact_closedBall (0 : E) ‖q.2‖) hc.continuousOn
    fun t ↦ mem_closedBall_zero_iff.2 (q.2.norm_coe_le_norm t)]
  have hG : Continuous fun s ↦ f (q.1, stoneCechExtendCLM α 𝕜 E q.2 s) :=
    hc.comp (stoneCechExtendCLM α 𝕜 E q.2).continuous
  simp only [Function.comp_apply, hR, ContinuousMap.mkD_apply_of_continuous hG,
    stoneCechExtendCLM_apply_stoneCechUnit]

end BoundedContinuousFunction
