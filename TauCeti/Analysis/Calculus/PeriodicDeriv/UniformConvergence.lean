/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Uniform `C¹` convergence of maps periodic in the second variable

Let `U : E × ℝ → F` have period `c > 0` in its second variable, so that its Fréchet derivative does
too (`TauCeti.fderiv_add_snd_of_periodic_snd`). If, along a filter `l` in the first variable, `U`
and its derivative are within a rate tending to zero of limits of period `c` on one period `[0, c]`,
then the loops `t ↦ U (s, t)` and `t ↦ dU (s, t)` converge uniformly on all of `ℝ`
(`TauCeti.tendstoUniformly_and_tendstoUniformly_fderiv_of_forall_mem_Icc_norm_sub_le`).

This is how a map converging in `C¹` at an exponential rate to a periodic orbit at an end, read in
the coordinates `(s, t)` of the end, is seen to converge uniformly in `t`.
-/

public section

open Set Filter Topology Function

namespace TauCeti

/-- **Uniform `C¹` convergence from bounds on one period.** Let `U : E × ℝ → F` have period `c > 0`
in its second variable, and let `g` and `G` have period `c`. If eventually along `l`, at every
`t ∈ [0, c]`, both `‖U (s, t) - g t‖` and `‖dU (s, t) - G t‖` are at most `r s`, for a rate `r`
tending to zero along `l`, then `U (s, ·)` converges uniformly to `g` and `dU (s, ·)` to `G`. -/
theorem tendstoUniformly_and_tendstoUniformly_fderiv_of_forall_mem_Icc_norm_sub_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : E × ℝ → F} {c : ℝ} (hc : 0 < c)
    (hU : ∀ s, Periodic (fun t ↦ U (s, t)) c) {g : ℝ → F} (hg : Periodic g c)
    {G : ℝ → E × ℝ →L[ℝ] F} (hG : Periodic G c) {l : Filter E} {r : E → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hUg : ∀ᶠ s in l, ∀ t ∈ Icc 0 c, ‖U (s, t) - g t‖ ≤ r s)
    (hdUG : ∀ᶠ s in l, ∀ t ∈ Icc 0 c, ‖fderiv ℝ U (s, t) - G t‖ ≤ r s) :
    TendstoUniformly (fun s t ↦ U (s, t)) g l ∧
      TendstoUniformly (fun s t ↦ fderiv ℝ U (s, t)) G l :=
  ⟨Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le hc hU hg hr hUg,
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le hc
      (fun s t ↦ fderiv_add_snd_of_periodic_snd (fun s t ↦ hU s t) s t) hG hr hdUG⟩

end TauCeti
