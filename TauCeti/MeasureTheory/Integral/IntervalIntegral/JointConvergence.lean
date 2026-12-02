/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.ContinuousOn.JointLimit

/-!
# Interval integrals of jointly converging families

Let `G i : ℝ → E` be functions continuous on `[a, b]`, and suppose that `G i t` tends to `g t₀`
jointly as `i` tends along a filter `l` and `t` tends to `t₀`, for every `t₀ ∈ [a, b]`. Then the
limit `g` is continuous on `[a, b]` (`TauCeti.continuousOn_of_tendsto_prod`), `G i` converges to
`g` uniformly on the compact interval, and the integrals of `G i` over `a..b` tend to that of `g`
(`TauCeti.tendsto_intervalIntegral_of_tendsto_prod`).

Joint convergence along `l ×ˢ 𝓝 t₀` is how the loops `t ↦ u (s, t)` of a cylinder converge to a
loop as `s → ±∞` when the target carries no uniform structure, such as a manifold or its tangent
bundle. Composing with a continuous function gives joint convergence of the values, to which
this applies.
-/

public section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace TauCeti

/-- **Integrals of a jointly converging family.** Let the functions `G i` be eventually continuous
on `[a, b]`. If `G i t` tends to `g t₀` as `i` tends along `l` and `t` tends to `t₀`, for every
`t₀ ∈ [a, b]`, then `∫ t in a..b, G i t ∂μ` tends to `∫ t in a..b, g t ∂μ`. -/
theorem tendsto_intervalIntegral_of_tendsto_prod {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → ℝ → E} {g : ℝ → E} {a b : ℝ}
    (hG : ∀ᶠ i in l, ContinuousOn (G i) [[a, b]])
    (hlim : ∀ t ∈ [[a, b]], Tendsto (fun p : ι × ℝ ↦ G p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (g t))) :
    Tendsto (fun i ↦ ∫ t in a..b, G i t ∂μ) l (𝓝 (∫ t in a..b, g t ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hlim' (t : ℝ) (ht : t ∈ [[a, b]]) :
      Tendsto (fun p : ι × ℝ ↦ G p.1 p.2) (l ×ˢ 𝓝[[[a, b]]] t) (𝓝 (g t)) :=
    (hlim t ht).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)
  have hg : ContinuousOn g [[a, b]] := continuousOn_of_tendsto_prod hlim'
  refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn hG ?_
  -- Joint convergence at every point of the compact interval is uniform convergence on it.
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_uIcc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  have hsnd : Tendsto (fun p : ι × ℝ ↦ p.2) (l ×ˢ 𝓝[[[a, b]]] t) (𝓝[[[a, b]]] t) := tendsto_snd
  exact (((hg t ht).tendsto.comp hsnd).prodMk_nhds (hlim' t ht)).mono_right
    (nhds_le_uniformity _)

end TauCeti
