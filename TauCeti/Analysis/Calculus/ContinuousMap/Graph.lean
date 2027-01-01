/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContinuousMap.Parameter
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Topology.ContinuousMap.MkD

/-!
# The derivative of superposition along graphs

Let `S` be compact and let `e` assign bounded continuous maps linearly and continuously to the
elements of `X`. The superposition operator `(x, a) ↦ (t ↦ f ((a, t), w t + e x t))` with values in
`C(S, F)` is as smooth as `f` (`ContinuousMap.contDiffAt_mkD_comp_graph`). This file computes its
derivative in `x`, which is pointwise (`ContinuousMap.fderiv_mkD_comp_graph_apply_mk_zero`).
-/

public section

open scoped ContDiff BoundedContinuousFunction Topology

namespace ContinuousMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivative of superposition along graphs.** Under the hypotheses of
`ContinuousMap.contDiffAt_mkD_comp_graph`, with `f` of class `C¹`, the derivative of
`(x, a) ↦ (t ↦ f ((a, t), w t + e x t))` in the direction `(k, 0)` is the continuous function
`t ↦ ∂_y f ((a, t), w t + e x t) (e k t)`. -/
theorem fderiv_mkD_comp_graph_apply_mk_zero {P E₀ X : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {S : Set E₀} [CompactSpace S] {f : (P × E₀) × E → F} {s : Set ((P × E₀) × E)}
    (hs : IsOpen s) (hf : ContDiffOn 𝕜 1 f s) {w : E₀ → E} (hw : ContinuousOn w S)
    (e : X →L[𝕜] (E₀ →ᵇ E)) {r : X × P} (hr : ∀ t : S, ((r.2, (t : E₀)), w t + e r.1 t) ∈ s)
    (default : C(S, F)) (k : X) (t : S) :
    fderiv 𝕜 (fun r : X × P ↦ mkD (fun t : S ↦ f ((r.2, (t : E₀)), w t + e r.1 t)) default) r
        (k, 0) t = fderiv 𝕜 (fun y ↦ f ((r.2, (t : E₀)), y)) (w t + e r.1 t) (e k t) := by
  have hc : Continuous fun q : X × S ↦ ((r.2, (q.2 : E₀)), w q.2 + e q.1 q.2) :=
    (continuous_const.prodMk (continuous_subtypeVal.comp continuous_snd)).prodMk
      ((hw.domRestrict.comp continuous_snd).add (continuous_eval.comp
        ((e.continuous.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))))
  -- Compare the two ways of differentiating `x ↦ f ((r.2, t), w t + e x t)` at `r.1`.
  have h₁ := ((evalCLM 𝕜 t : C(S, F) →L[𝕜] F).hasFDerivAt.comp r
    ((contDiffAt_mkD_comp_graph 1 hs hf hw e hr default).differentiableAt
      one_ne_zero).hasFDerivAt).comp r.1 (hasFDerivAt_prodMk_left r.1 r.2)
  have hd : DifferentiableAt 𝕜 (fun y ↦ f ((r.2, (t : E₀)), y)) (w t + e r.1 t) :=
    ((hf.contDiffAt (hs.mem_nhds (hr t))).differentiableAt one_ne_zero).comp _
      (f := fun y : E ↦ ((r.2, (t : E₀)), y)) (by fun_prop)
  have h₂ := hd.hasFDerivAt.comp r.1
    (((BoundedContinuousFunction.evalCLM 𝕜 (t : E₀)).comp e).hasFDerivAt.const_add (w t))
  -- For `x` near `r.1` the whole graph stays in `s`, so the values of `mkD` are those of `f`.
  have hev : ∀ᶠ x in 𝓝 r.1, ∀ t ∈ (Set.univ : Set S), ((r.2, (t : E₀)), w t + e x t) ∈ s :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ ↦
      hc.continuousAt.eventually (hs.mem_nhds (hr t))
  refine congr($(h₁.unique (h₂.congr_of_eventuallyEq (hev.mono fun x hx ↦ ?_))) k)
  exact mkD_apply_of_continuous (hf.continuousOn.comp_continuous
    (f := fun t : S ↦ ((r.2, (t : E₀)), w t + e x t)) (hc.comp (Continuous.prodMk_right x))
      fun t ↦ hx t trivial)

end ContinuousMap
