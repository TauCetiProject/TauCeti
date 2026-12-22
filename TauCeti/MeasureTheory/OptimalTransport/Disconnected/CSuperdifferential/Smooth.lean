/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.OptimalTransport.Disconnected.CSuperdifferential.Basic

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.MeasureTheory.Measure.WithDensity.Smooth

/-!
# Smooth positive densities admitting no continuous optimal transport map

Let `X` and `Y` be subsets of finite-dimensional real inner product spaces. Assume `X` is open
and `Y` is compact with dense interior. Let
`c : X × Y → ℝ` be a continuous, bounded, nonnegative cost and `φ : X → EReal` a potential whose
`c`-superdifferential section `∂ᶜφ(x₀)` at some `x₀ ∈ X` is not preconnected. This file builds
smooth positive probability densities `f` on `X` and `g` on `Y` such that no Kantorovich-optimal
transport map from `f dx` to `g dy` is continuous. This is the disconnected-section obstruction
of Villani's Theorem 12.7, cited in De Philippis--Figalli, Theorem 4.5. Deriving a disconnected
section from failure of (A3w) and proving existence of an optimal map are separate questions.

The densities realise the mass conditions of
`TauCeti.exists_forall_not_continuous_of_not_isPreconnected_cSuperdifferential`.
The source puts mass at least `3/4` on a small preconnected ball around `x₀`. Choose
`0 < ε < 1/2` below the source mass of each witness ball. The target puts mass at least
`(1 - ε) / 2` near each of the two selected points of `∂ᶜφ(x₀)` and at least `1 - ε` on the
union of their neighbourhoods.
`MeasureTheory.exists_contDiff_density_subtype` supplies both densities by mixing smooth bumps
with a positive Gaussian.

## Main statements

* `TauCeti.exists_contDiff_density_not_continuous_of_not_isPreconnected` — a disconnected
  `c`-superdifferential section yields smooth positive probability densities between which no
  optimal transport map is continuous.

## Implementation notes

The cost, the potential and the transport maps live on the subtypes `↥X` and `↥Y`, as in the
survey's `c : X × Y → ℝ`, so that `TauCeti.cTransform` takes its infimum over `X`. The pullback
of volume along the subtype inclusion, weighted by `ENNReal.ofReal ∘ f` restricted to `X`,
gives the measure `f dx` on `↥X`.

The survey's `c`-convex potential `ψ` corresponds to `φ = -ψ` in the infimal convention used
here. The proof works for arbitrary `φ` and needs neither twist, non-degeneracy nor
differentiability of the cost. Nonnegativity ensures that `ENNReal.ofReal` preserves the cost.
Adding a constant to a bounded cost arranges this. Compactness of the target, as in Villani's
statement, gives a finite set of witnesses and a uniform radius for the obstruction.

## References

* G. De Philippis and A. Figalli, *The Monge--Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527--580, Theorem 4.5, p. 38.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Theorem 12.7.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **A disconnected `c`-superdifferential yields smooth positive probability densities
admitting no continuous optimal map** (Villani, Theorem 12.7, cited in De Philippis--Figalli,
Theorem 4.5). Let `X` be open and `Y` compact with `Y ⊆ closure (interior Y)` in real inner
product spaces of finite dimension. Let `c : X × Y → ℝ` be continuous, nonnegative and bounded.
If the `c`-superdifferential section `{y | (x₀, y) ∈ cSuperdifferential c φ}` of some potential `φ`
at some `x₀` is not preconnected, there are smooth positive functions `f` and `g` whose restrictions
to `X` and `Y` are probability densities, such that no Kantorovich-optimal transport map from
`f dx` to `g dy` for the cost `ENNReal.ofReal ∘ c` is continuous. -/
theorem exists_contDiff_density_not_continuous_of_not_isPreconnected {X : Set E} {Y : Set F}
    (hX : IsOpen X) (hYc : IsCompact Y) (hY : Y ⊆ closure (interior Y)) {c : X × Y → ℝ}
    (hc : Continuous c) (hc₀ : ∀ z, 0 ≤ c z) (hcb : BddAbove (range c)) {φ : X → EReal}
    {x₀ : X} (h : ¬IsPreconnected {y | (x₀, y) ∈ cSuperdifferential c φ}) :
    ∃ f : E → ℝ, ∃ g : F → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (∀ x, 0 < f x) ∧
      (∀ y, 0 < g y) ∧
      IsProbabilityMeasure
        ((volume.comap ((↑) : X → E)).withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      IsProbabilityMeasure
        ((volume.comap ((↑) : Y → F)).withDensity fun y ↦ ENNReal.ofReal (g y)) ∧
      ∀ T : X → Y, IsKantorovichOptimalTransportMap (fun p ↦ ENNReal.ofReal (c p))
        ((volume.comap ((↑) : X → E)).withDensity fun x ↦ ENNReal.ofReal (f x))
        ((volume.comap ((↑) : Y → F)).withDensity fun y ↦ ENNReal.ofReal (g y)) T →
        ¬Continuous T := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc
  obtain ⟨y₁, y₂, ρ, hρ, Z, hB⟩ :=
    exists_forall_not_continuous_of_not_isPreconnected_cSuperdifferential hc hc₀ h
  -- Take both centres equal to concentrate the source on one preconnected ball.
  obtain ⟨r, hr, hrρ, hrX⟩ := ((eventually_le_nhds hρ).and
    (eventually_ball_subset (hX.mem_nhds x₀.property))).exists_gt
  have hP : IsPreconnected (ball x₀ r) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, ← Subtype.preimage_ball,
      Subtype.image_preimage_coe, inter_eq_right.2 hrX]
    exact Metric.isPreconnected_ball
  have hX' : X ⊆ closure (interior X) := by
    rw [hX.interior_eq]
    exact subset_closure
  obtain ⟨f, hf, hfpos, hμ, hμo, -, -, hPμ⟩ :=
    exists_contDiff_density_subtype hX.measurableSet hX' x₀ x₀ hr (ε := 1 / 4) (by norm_num)
  rw [union_self, (by norm_num : (1 : ℝ) - 1 / 4 = 3 / 4)] at hPμ
  set μ := (volume.comap ((↑) : X → E)).withDensity fun x ↦ ENNReal.ofReal (f x)
  -- Full support lets us choose a single positive error below all the witness masses.
  have hlim : Tendsto ENNReal.ofReal (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.continuous_ofReal.tendsto 0
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ Z, ENNReal.ofReal ε < μ (ball z ρ) :=
    (eventually_all_finset Z).2 fun z _ ↦
      hlim.eventually (eventually_lt_nhds (measure_ball_pos μ z hρ))
  obtain ⟨ε, hε, hε₂, hεZ⟩ := ((eventually_lt_nhds (half_pos one_pos)).and hsmall).exists_gt
  obtain ⟨g, hg, hgpos, hν, -, hν₁, hν₂, hνU⟩ :=
    exists_contDiff_density_subtype hYc.isClosed.measurableSet hY y₁ y₂ hρ hε
  set ν := (volume.comap ((↑) : Y → F)).withDensity fun y ↦ ENNReal.ofReal (g y)
  have hfin := transportCost_ne_top_of_bddAbove ⟨_, isCoupling_prod μ ν⟩ hcb
  have htarget {b : ENNReal} (hb : ENNReal.ofReal ((1 - ε) / 2) ≤ b) :
      1 < μ (ball x₀ r) + b :=
    (ENNReal.one_lt_ofReal.mpr (by linarith only [hε₂] : 1 < 3 / 4 + (1 - ε) / 2)).trans_le
      (ENNReal.ofReal_add_le.trans (add_le_add hPμ hb))
  have hmap := hB μ ν hμo hfin _ hP (ball_subset_ball hrρ)
  rw [measure_univ] at hmap
  refine ⟨f, g, hf, hg, hfpos, hgpos, hμ, hν,
    hmap (htarget hν₁) (htarget hν₂) fun z hz ↦ ?_⟩
  have hsum : (1 : ENNReal) ≤ ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) := by
    simpa only [add_sub_cancel, ENNReal.ofReal_one] using
      (ENNReal.ofReal_add_le (p := ε) (q := 1 - ε))
  exact hsum.trans_lt (ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top (hεZ z hz) hνU)

end TauCeti
