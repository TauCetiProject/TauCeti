/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.OmegaLimit

/-!
# Flows of vector fields with a strict Lyapunov function

Let `v` be a vector field on a manifold `M`, `φ` a flow whose orbits are integral curves of `v`, and
`f : M → ℝ` a function with `df(v) < 0` wherever `v ≠ 0`. Then `f` strictly decreases along every
orbit that does not consist of a zero of `v`, and an orbit which stays in a compact set containing
finitely many zeros of `v` converges to one of them.

Neither `M` nor the zero set of `v` is assumed compact, and `f` need not be the function of an
adapted pseudo-gradient: no normal form of `v` or `f` near the zeros is used. Nothing at all is
assumed of `f` at the zeros of `v`, not even continuity. This is the form in which the convergence
applies to Liouville fields of Weinstein manifolds, which are noncompact.

## Main results

* `IsMIntegralCurve.strictAnti_comp_of_ne_zero`: `f` strictly decreases along an integral curve
  of `v` that passes through a point where `v` does not vanish.
* `Flow.exists_tendsto_atTop_of_mvfderiv_apply_lt_zero` and
  `Flow.exists_tendsto_atBot_of_mvfderiv_apply_lt_zero`: an orbit that stays in a compact set `K`
  for large (respectively very negative) times converges to a zero of `v` in `K`, if `K` contains
  finitely many zeros of `v`.

## References

* M. Audin, M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Proposition 2.1.6 (the case of a pseudo-gradient on a compact manifold).
-/

public section

open Filter Set Topology
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x} {f : M → ℝ}

/-- **A strict Lyapunov function strictly decreases along nonconstant integral curves.** Let `v` be
`C¹` at the zeros it has on its integral curve `γ`, and let `df(v) < 0` elsewhere on `γ`. If `v`
does not vanish at some point of `γ`, then `f` strictly decreases along `γ`. -/
theorem IsMIntegralCurve.strictAnti_comp_of_ne_zero {γ : ℝ → M}
    (hv : ∀ t, v (γ t) = 0 → CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ t))
    (hγ : IsMIntegralCurve γ v) (hvf : ∀ t, v (γ t) ≠ 0 → mvfderiv I f (γ t) (v (γ t)) < 0)
    {t₀ : ℝ} (ht₀ : v (γ t₀) ≠ 0) : StrictAnti (f ∘ γ) := by
  -- A curve through a zero of `v` is constant, so `γ` avoids the zeros of `v`.
  have hne (t : ℝ) : v (γ t) ≠ 0 := fun ht ↦ ht₀ <| by
    rwa [hγ.apply_eq_of_eq_zero (hv _ ht) ht t₀]
  exact fun s t hst ↦ hγ.lt_of_mvfderiv_apply_lt_zero_of_ne_zero hv
    (fun u hu ↦ TauCeti.mdifferentiableAt_of_mvfderiv_apply_ne_zero (hvf u hu).ne)
    (fun u hu ↦ (hvf u hu).le) (hvf s (hne s)) hst

namespace Flow

variable [T2Space M] {φ : Flow ℝ M} {K : Set M} {x : M}

/-- **Forward orbits trapped in a compact set converge.** Let the orbits of `φ` be integral curves
of `v`, a field which is `C¹` at its zeros, and let `df(v) < 0` wherever `v` does not vanish. If the
orbit of `x` lies in the compact set `K` for all large times, and `K` contains finitely many zeros
of `v`, then the orbit converges forward in time to a zero of `v` in `K`. -/
theorem exists_tendsto_atTop_of_mvfderiv_apply_lt_zero
    (hv : ∀ y, v y = 0 → CMDiffAt 1 (fun z ↦ (⟨z, v z⟩ : TangentBundle I M)) y)
    (hφ : ∀ y, IsMIntegralCurve (fun t ↦ φ t y) v)
    (hvf : ∀ y, v y ≠ 0 → mvfderiv I f y (v y) < 0) (hK : IsCompact K)
    (hfin : ({p | v p = 0} ∩ K).Finite) (hxK : ∀ᶠ t in atTop, φ t x ∈ K) :
    ∃ p ∈ K, v p = 0 ∧ Tendsto (fun t ↦ φ t x) atTop (𝓝 p) := by
  have hfd {y : M} (hy : v y ≠ 0) : MDifferentiableAt I 𝓘(ℝ) f y :=
    TauCeti.mdifferentiableAt_of_mvfderiv_apply_ne_zero (hvf y hy).ne
  have hanti : Antitone fun t ↦ f (φ t x) := (hφ x).antitone_comp_of_ne_zero (fun _ ↦ hv _)
    (fun _ ↦ hfd) fun _ h ↦ (hvf _ h).le
  -- At a cluster point `z` with `v z ≠ 0`, both `f z` and `f (φ 1 z)` would be the infimum of `f`
  -- along the orbit of `x`, while `f` strictly decreases along the orbit of `z`.
  have hsub : {z | MapClusterPt z atTop fun t ↦ φ t x} ⊆ {p | v p = 0} ∩ K := fun z hz ↦ by
    refine ⟨by_contra fun hvz ↦ ?_, hK.isClosed.mem_of_mapClusterPt hz hxK⟩
    have hz0 : v (φ 0 z) ≠ 0 := by rwa [map_zero_apply]
    have hstrict : StrictAnti fun t ↦ f (φ t z) :=
      (hφ z).strictAnti_comp_of_ne_zero (fun _ ↦ hv _) (fun _ ↦ hvf _) hz0
    have hglb (s : ℝ) : IsGLB (range fun t ↦ f (φ t x)) (f (φ s z)) :=
      isGLB_of_mapClusterPt_of_antitone hanti (hfd fun h ↦ hz0 <| by
        rwa [(hφ z).apply_eq_of_eq_zero (hv _ h) h 0]).continuousAt (mapClusterPt_atTop_flow hz s)
    exact (hstrict one_pos).ne ((hglb 1).unique (hglb 0))
  obtain ⟨a, ha⟩ := eventually_atTop.1 hxK
  obtain ⟨p, ⟨hp, hpK⟩, hlim⟩ := TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset hK
    (φ.continuous continuous_id continuous_const).continuousOn (fun t ht ↦ ha t ht) hfin hsub
  exact ⟨p, hpK, hp, hlim⟩

/-- **Backward orbits trapped in a compact set converge.** Let the orbits of `φ` be integral curves
of `v`, a field which is `C¹` at its zeros, and let `df(v) < 0` wherever `v` does not vanish. If the
orbit of `x` lies in the compact set `K` for all very negative times, and `K` contains finitely many
zeros of `v`, then the orbit converges backward in time to a zero of `v` in `K`. -/
theorem exists_tendsto_atBot_of_mvfderiv_apply_lt_zero
    (hv : ∀ y, v y = 0 → CMDiffAt 1 (fun z ↦ (⟨z, v z⟩ : TangentBundle I M)) y)
    (hφ : ∀ y, IsMIntegralCurve (fun t ↦ φ t y) v)
    (hvf : ∀ y, v y ≠ 0 → mvfderiv I f y (v y) < 0) (hK : IsCompact K)
    (hfin : ({p | v p = 0} ∩ K).Finite) (hxK : ∀ᶠ t in atBot, φ t x ∈ K) :
    ∃ p ∈ K, v p = 0 ∧ Tendsto (fun t ↦ φ t x) atBot (𝓝 p) := by
  -- The reversed flow is a flow of `-v`, along which `-f` decreases.
  obtain ⟨p, hpK, hp, hlim⟩ := exists_tendsto_atTop_of_mvfderiv_apply_lt_zero (φ := φ.reverse)
    (v := -v) (f := -f) (K := K) (x := x)
    (fun y hy ↦ ContMDiffAt.neg_section (hv y (neg_eq_zero.1 hy)))
    (fun y ↦ (hφ y).comp_neg)
    (fun y hy ↦ by
      rw [mvfderiv_neg, Pi.neg_apply, neg_apply, map_neg, neg_neg]
      exact hvf y (neg_ne_zero.1 hy))
    hK (by simpa only [Pi.neg_apply, neg_eq_zero] using hfin)
    (tendsto_neg_atTop_atBot.eventually hxK)
  refine ⟨p, hpK, neg_eq_zero.1 hp, ?_⟩
  simpa only [Function.comp_def, reverse_apply, neg_neg] using hlim.comp tendsto_neg_atBot_atTop

end Flow
