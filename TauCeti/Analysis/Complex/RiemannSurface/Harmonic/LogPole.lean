/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.RemovableSingularity
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Logarithmic poles on a Riemann surface

In dimension two, `log ‖z - a‖` is harmonic away from `a` and tends to `-∞` at `a`. This file
transports the logarithmic potential to a Riemann surface through a chart: for a chart `e` and a
point `p` in its source, `x ↦ log ‖e x - e p‖` is harmonic on the punctured chart domain and
tends to `-∞` at `p`; its negative is harmonic and tends to `+∞` at `p`. These are the local
building blocks of the Green function on a Riemann surface.

## Main declarations

* `TauCeti.RiemannSurface.harmonicOnNhd_log_norm_sub`: `x ↦ log ‖e x - e p‖` is harmonic on
  `U \ {p}` when `U ⊆ e.source` and `p ∈ e.source`;
* `TauCeti.RiemannSurface.tendsto_log_norm_sub_atBot`: `log ‖e x - e p‖ → -∞` at `p` along
  `𝓝[≠] p`;
* `TauCeti.RiemannSurface.tendsto_neg_log_norm_sub_atTop`: `-log ‖e x - e p‖ → +∞` at `p`.
* `TauCeti.RiemannSurface.exists_harmonicOnNhd_eqOn_add_log_norm_sub`: for a chart `e` of the
  maximal atlas and a neighbourhood `U ⊆ e.source` of `p`, if `G` is harmonic on `U \ {p}` and
  `G + log ‖e x - e p‖` is bounded near `p`, then `G + log ‖e x - e p‖` extends harmonically
  across `p`.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*, arXiv:2008.12189v2,
  Proposition 9 (the Green function on a Riemann surface).
-/

public section

open Filter IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- On a chart domain, `x ↦ log ‖e x - e p‖` is harmonic away from `p`. -/
theorem harmonicOnNhd_log_norm_sub {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {U : Set X} {p : X} (hp_src : p ∈ e.source)
    (hUsrc : U ⊆ e.source) :
    HarmonicOnNhd (fun x => Real.log ‖e x - e p‖) (U \ {p}) := by
  rw [harmonicOnNhd_def]
  intro x hx
  have hx_src : x ∈ e.source := hUsrc hx.1
  have hxT : e x ∈ e.target := e.map_source hx_src
  have hxne : e x ≠ e p := (e.injOn.ne_iff hx_src hp_src).2 hx.2
  have hfun : ((fun y => Real.log ‖e y - e p‖) ∘ e.symm)
      =ᶠ[𝓝 (e x)] fun z => Real.log ‖z - e p‖ := by
    filter_upwards [e.eventually_right_inverse hxT] with z hz
    simp only [Function.comp_apply, hz]
  exact (harmonicAt_iff_of_mem_maximalAtlas he hx_src).2
    ((InnerProductSpace.harmonicAt_congr_nhds hfun).2
      (TauCeti.harmonicAt_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex hxne))

omit [ChartedSpace ℂ X] in
/-- Along `𝓝[≠] p`, the logarithmic pole `log ‖e x - e p‖` tends to `-∞`. -/
theorem tendsto_log_norm_sub_atBot {e : OpenPartialHomeomorph X ℂ} {p : X}
    (hp_src : p ∈ e.source) :
    Tendsto (fun x => Real.log ‖e x - e p‖) (𝓝[≠] p) atBot :=
  Real.tendsto_log_nhdsGT_zero.comp
    ((tendsto_norm_sub_self_nhdsNE (e p)).comp (e.tendsto_nhdsNE hp_src))

omit [ChartedSpace ℂ X] in
/-- Along `𝓝[≠] p`, the negative logarithmic pole `-log ‖e x - e p‖` tends to `+∞`. -/
theorem tendsto_neg_log_norm_sub_atTop {e : OpenPartialHomeomorph X ℂ} {p : X}
    (hp_src : p ∈ e.source) :
    Tendsto (fun x => -Real.log ‖e x - e p‖) (𝓝[≠] p) atTop :=
  tendsto_neg_atTop_iff.mpr (tendsto_log_norm_sub_atBot hp_src)

/-- Let `e` be a chart of the maximal atlas and `U ⊆ e.source` a neighbourhood of `p`. If `G` is
harmonic on `U \ {p}` and `G + log ‖e x - e p‖` is bounded near `p`, then `G + log ‖e x - e p‖`
extends harmonically across `p`: there is `h` harmonic on `U` that agrees with it on `U \ {p}`. -/
theorem exists_harmonicOnNhd_eqOn_add_log_norm_sub
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {U : Set X}
    {p : X} (hU : U ∈ 𝓝 p) (hUe : U ⊆ e.source) {G : X → ℝ}
    (hG : HarmonicOnNhd G (U \ {p}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |G x + Real.log ‖e x - e p‖|) :
    ∃ h : X → ℝ, HarmonicOnNhd h U ∧
      EqOn h (fun x => G x + Real.log ‖e x - e p‖) (U \ {p}) := by
  classical
  let F : X → ℝ := fun x => G x + Real.log ‖e x - e p‖
  have hp : p ∈ U := mem_of_mem_nhds hU
  have hF : HarmonicOnNhd F (U \ {p}) :=
    hG.add (harmonicOnNhd_log_norm_sub he (hUe hp) hUe)
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |F x| := hb
  refine ⟨Function.update F p (limUnder (𝓝[≠] p) F),
    harmonicOnNhd_update_limUnder_of_isBoundedUnder_of_mem_maximalAtlas he (hUe hp) hU hF hbdd, ?_⟩
  intro x hx
  exact Function.update_of_ne (by simpa using hx.2) (limUnder (𝓝[≠] p) F) F

end TauCeti.RiemannSurface
