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
jointly as `i` tends along a filter `l` and `t` tends to `t₀` within `[a, b]`, for every
`t₀ ∈ [a, b]`. Then the limit `g` is continuous on `[a, b]`
(`TauCeti.continuousOn_of_tendsto_prod`), `G i` converges to `g` uniformly on the compact
interval, and the integrals of `G i` over `a..b` tend to that of `g`
(`TauCeti.tendsto_intervalIntegral_of_tendsto_prod`). In particular, for curves `γ i` converging
jointly to `x` in a topological space and a jointly continuous `H`, the integrals of
`H t (γ i t)` tend to that of `H t (x t)`
(`TauCeti.tendsto_intervalIntegral_comp_of_tendsto_prod`). Likewise, for continuous functions
`G i` of two variables converging jointly on the rectangle `[a, b] × [c, d]`, the iterated integrals
`∫ s in a..b, ∫ t in c..d, G i (s, t)` converge
(`TauCeti.tendsto_intervalIntegral_intervalIntegral_of_tendsto_prod`), as used for the rectangle
integrals of cylinders.

Joint convergence along `l ×ˢ 𝓝[[[a, b]]] t₀` is how the loops `t ↦ u (s, t)` of a cylinder
converge to a loop as `s → ±∞` when the target carries no uniform structure, such as a manifold or
its tangent bundle. Composing with a continuous function gives joint convergence of the values,
to which this applies.
-/

public section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace TauCeti

/-- **Integrals of a jointly converging family.** Let the functions `G i` be eventually continuous
on `[a, b]`. If `G i t` tends to `g t₀` as `i` tends along `l` and `t` tends to `t₀` within
`[a, b]`, for every `t₀ ∈ [a, b]`, then `∫ t in a..b, G i t ∂μ` tends to `∫ t in a..b, g t ∂μ`. -/
theorem tendsto_intervalIntegral_of_tendsto_prod {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → ℝ → E} {g : ℝ → E} {a b : ℝ}
    (hG : ∀ᶠ i in l, ContinuousOn (G i) [[a, b]])
    (hlim : ∀ t ∈ [[a, b]],
      Tendsto (fun p : ι × ℝ ↦ G p.1 p.2) (l ×ˢ 𝓝[[[a, b]]] t) (𝓝 (g t))) :
    Tendsto (fun i ↦ ∫ t in a..b, G i t ∂μ) l (𝓝 (∫ t in a..b, g t ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hg : ContinuousOn g [[a, b]] := continuousOn_of_tendsto_prod hlim
  refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn hG ?_
  -- Joint convergence at every point of the compact interval is uniform convergence on it.
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_uIcc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  have hsnd : Tendsto (fun p : ι × ℝ ↦ p.2) (l ×ˢ 𝓝[[[a, b]]] t) (𝓝[[[a, b]]] t) := tendsto_snd
  exact (((hg t ht).tendsto.comp hsnd).prodMk_nhds (hlim t ht)).mono_right
    (nhds_le_uniformity _)

/-- **Integrals along jointly converging curves.** Let `H : ℝ → X → E` be jointly continuous and
let the curves `γ i` be eventually continuous on `[a, b]`. If `γ i t` tends to `x t₀` as `i` tends
along `l` and `t` tends to `t₀` within `[a, b]`, for every `t₀ ∈ [a, b]`, then
`∫ t in a..b, H t (γ i t) ∂μ` tends to `∫ t in a..b, H t (x t) ∂μ`. -/
theorem tendsto_intervalIntegral_comp_of_tendsto_prod {ι X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {l : Filter ι} [l.IsCountablyGenerated] {H : ℝ → X → E} (hH : Continuous (Function.uncurry H))
    {γ : ι → ℝ → X} {x : ℝ → X} {a b : ℝ} (hγ : ∀ᶠ i in l, ContinuousOn (γ i) [[a, b]])
    (hlim : ∀ t ∈ [[a, b]],
      Tendsto (fun p : ι × ℝ ↦ γ p.1 p.2) (l ×ˢ 𝓝[[[a, b]]] t) (𝓝 (x t))) :
    Tendsto (fun i ↦ ∫ t in a..b, H t (γ i t) ∂μ) l (𝓝 (∫ t in a..b, H t (x t) ∂μ)) :=
  tendsto_intervalIntegral_of_tendsto_prod
    (hγ.mono fun _ hi ↦ hH.comp_continuousOn (continuousOn_id.prodMk hi)) fun t ht ↦
      (hH.tendsto (t, x t)).comp ((tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds
        (hlim t ht))

/-- **Iterated integrals of a jointly converging family.** Let the functions `G i` of two
variables be eventually continuous. If `G i z` tends to `g z₀` as `i` tends along `l` and `z`
tends to `z₀` within the rectangle `[a, b] × [c, d]`, for every `z₀` in the rectangle, then the
iterated integrals `∫ s in a..b, ∫ t in c..d, G i (s, t)` tend to that of `g`. -/
theorem tendsto_intervalIntegral_intervalIntegral_of_tendsto_prod {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} [l.IsCountablyGenerated]
    {G : ι → ℝ × ℝ → E} {g : ℝ × ℝ → E} {a b c d : ℝ} (hG : ∀ᶠ i in l, Continuous (G i))
    (hlim : ∀ z ∈ [[a, b]] ×ˢ [[c, d]], Tendsto (fun p : ι × (ℝ × ℝ) ↦ G p.1 p.2)
      (l ×ˢ 𝓝[[[a, b]] ×ˢ [[c, d]]] z) (𝓝 (g z))) :
    Tendsto (fun i ↦ ∫ s in a..b, ∫ t in c..d, G i (s, t)) l
      (𝓝 (∫ s in a..b, ∫ t in c..d, g (s, t))) := by
  refine tendsto_intervalIntegral_of_tendsto_prod (hG.mono fun i hi ↦
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun s t ↦ G i (s, t)) hi c d).continuousOn) fun s hs ↦ ?_
  -- The inner integrals converge jointly in the index and the outer variable.
  refine tendsto_intervalIntegral_of_tendsto_prod (l := l ×ˢ 𝓝[[[a, b]]] s)
    (G := fun q t ↦ G q.1 (q.2, t)) (g := fun t ↦ g (s, t))
    (mem_of_superset (prod_mem_prod hG univ_mem) fun q hq ↦
      (hq.1.comp (continuous_const.prodMk continuous_id)).continuousOn) fun t ht ↦ ?_
  have hmap : Tendsto (fun q : (ι × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2)))
      ((l ×ˢ 𝓝[[[a, b]]] s) ×ˢ 𝓝[[[c, d]]] t) (l ×ˢ 𝓝[[[a, b]] ×ˢ [[c, d]]] (s, t)) := by
    rw [nhdsWithin_prod_eq, ← Filter.prod_assoc]
    exact tendsto_map
  exact (hlim (s, t) ⟨hs, ht⟩).comp hmap

end TauCeti
