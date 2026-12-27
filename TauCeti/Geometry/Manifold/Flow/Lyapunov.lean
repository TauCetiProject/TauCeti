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

/-!
# Flows of vector fields with a strict Lyapunov function

Let `v` be a vector field on a Hausdorff manifold `M` which is `C¹` at its zeros, `φ` a flow whose
orbits are integral curves of `v`, and `f : M → ℝ` a function with `df(v) < 0` wherever `v ≠ 0`.
Then `f` strictly decreases along every orbit that does not consist of a zero of `v`
(`IsMIntegralCurve.strictAnti_comp_of_ne_zero`), and an orbit which stays in a compact set where the
zeros of `v` form a totally disconnected set, for instance a finite one, converges to one of them.

The convergence is that of `Flow.exists_tendsto_atTop_of_antitone` and
`Flow.exists_tendsto_atBot_of_antitone`, for the function `f` and the set of zeros of `v`. The
differential of `f` enters only through the behaviour of `f` along the orbits.

Neither `M` nor the zero set of `v` is assumed compact, and `f` need not be the function of an
adapted pseudo-gradient: no normal form of `v` or `f` near the zeros is used. Nothing at all is
assumed of `f` at the zeros of `v`, not even continuity. This is the form in which the convergence
applies to Liouville fields of Weinstein manifolds, which are noncompact.

Conversely, if an orbit of a flow converges, its limit is a zero of the vector field, with or
without a Lyapunov function.

## Main results

* `Flow.eq_zero_of_tendsto_atTop` and `Flow.eq_zero_of_tendsto_atBot`: the limit of an orbit,
  forward or backward in time, is a zero of `v`.
* `Flow.exists_tendsto_atTop_of_mvfderiv_apply_lt_zero` and
  `Flow.exists_tendsto_atBot_of_mvfderiv_apply_lt_zero`: for `v` which is `C¹` at its zeros, an
  orbit that stays in a compact set `K` for large (respectively very negative) times converges to a
  zero of `v` in `K`, if the zeros of `v` in `K` form a totally disconnected set, for instance a
  finite one.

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

namespace Flow

variable {φ : Flow ℝ M} {K : Set M} {x p : M}

omit [IsManifold I 1 M] in
/-- If an orbit of a flow on a Hausdorff manifold converges to `p` forward in time, and the orbit of
`p` is an integral curve of the vector field `v`, then `p` is a zero of `v`. No regularity of `v` is
needed. -/
theorem eq_zero_of_tendsto_atTop [T2Space M] (hφ : IsMIntegralCurve (fun t ↦ φ t p) v)
    (hx : Tendsto (fun t ↦ φ t x) atTop (𝓝 p)) : v p = 0 := by
  simpa only [fixed_of_mem_stableSet (mem_stableSet.2 hx), isMIntegralCurve_const_iff]
    using hφ

omit [IsManifold I 1 M] in
/-- If an orbit of a flow on a Hausdorff manifold converges to `p` backward in time, and the orbit
of `p` is an integral curve of the vector field `v`, then `p` is a zero of `v`. No regularity of `v`
is needed. -/
theorem eq_zero_of_tendsto_atBot [T2Space M] (hφ : IsMIntegralCurve (fun t ↦ φ t p) v)
    (hx : Tendsto (fun t ↦ φ t x) atBot (𝓝 p)) : v p = 0 := by
  simpa only [fixed_of_mem_unstableSet (mem_unstableSet.2 hx), isMIntegralCurve_const_iff]
    using hφ

/-- The hypotheses of `Flow.exists_tendsto_atTop_of_antitone` and
`Flow.exists_tendsto_atBot_of_antitone` for a strict Lyapunov function `f` and the zeros of `v`: `f`
is antitone along every orbit, and along the orbit of a point which is not a zero of `v` it is
continuous and not constant. -/
private theorem lyapunov_of_mvfderiv_apply_lt_zero
    (hv : ∀ y, v y = 0 → CMDiffAt 1 (fun z ↦ (⟨z, v z⟩ : TangentBundle I M)) y)
    (hφ : ∀ y, IsMIntegralCurve (fun t ↦ φ t y) v)
    (hvf : ∀ y, v y ≠ 0 → mvfderiv I f y (v y) < 0) :
    (∀ y, Antitone fun t ↦ f (φ t y)) ∧ (∀ z, v z ≠ 0 → ∀ t, ContinuousAt f (φ t z)) ∧
      ∀ z, (∀ t, f (φ t z) = f z) → v z = 0 := by
  have hfd {y : M} (hy : v y ≠ 0) : MDifferentiableAt I 𝓘(ℝ) f y :=
    TauCeti.mdifferentiableAt_of_mvfderiv_apply_ne_zero (hvf y hy).ne
  refine ⟨fun y ↦ (hφ y).antitone_comp_of_ne_zero (fun _ ↦ hv _) (fun _ ↦ hfd)
    fun _ h ↦ (hvf _ h).le, fun z hz t ↦ (hfd fun h ↦ hz ?_).continuousAt,
    fun z hconst ↦ by_contra fun hz ↦ ?_⟩
  · -- An orbit through a zero of `v` is constant.
    have hzt : z = φ t z := by
      simpa only [map_zero_apply] using (hφ z).apply_eq_of_eq_zero (hv _ h) h 0
    rwa [hzt]
  · exact ((hφ z).strictAnti_comp_of_ne_zero (fun _ ↦ hv _) (fun _ ↦ hvf _) (t₀ := 0)
      (by rwa [map_zero_apply]) one_pos).ne ((hconst 1).trans (hconst 0).symm)

variable [T2Space M]

/-- **Forward orbits trapped in a compact set converge.** Let the orbits of `φ` be integral curves
of `v`, a field which is `C¹` at its zeros, and let `df(v) < 0` wherever `v` does not vanish. If the
orbit of `x` lies in the compact set `K` for all large times, and the zeros of `v` in `K` form a
totally disconnected set, for instance a finite one, then the orbit converges forward in time to a
zero of `v` in `K`. -/
theorem exists_tendsto_atTop_of_mvfderiv_apply_lt_zero
    (hv : ∀ y, v y = 0 → CMDiffAt 1 (fun z ↦ (⟨z, v z⟩ : TangentBundle I M)) y)
    (hφ : ∀ y, IsMIntegralCurve (fun t ↦ φ t y) v)
    (hvf : ∀ y, v y ≠ 0 → mvfderiv I f y (v y) < 0) (hK : IsCompact K)
    (hdisc : IsTotallyDisconnected ({p | v p = 0} ∩ K)) (hxK : ∀ᶠ t in atTop, φ t x ∈ K) :
    ∃ p ∈ K, v p = 0 ∧ Tendsto (fun t ↦ φ t x) atTop (𝓝 p) := by
  obtain ⟨hanti, hcont, hrest⟩ := lyapunov_of_mvfderiv_apply_lt_zero hv hφ hvf
  obtain ⟨p, ⟨hp, hpK⟩, hlim⟩ := exists_tendsto_atTop_of_antitone hK hxK (hanti x) hdisc
    (fun z _ ↦ hcont z) fun z _ ↦ hrest z
  exact ⟨p, hpK, hp, hlim⟩

/-- **Backward orbits trapped in a compact set converge.** Let the orbits of `φ` be integral curves
of `v`, a field which is `C¹` at its zeros, and let `df(v) < 0` wherever `v` does not vanish. If the
orbit of `x` lies in the compact set `K` for all very negative times, and the zeros of `v` in `K`
form a totally disconnected set, for instance a finite one, then the orbit converges backward in
time to a zero of `v` in `K`. -/
theorem exists_tendsto_atBot_of_mvfderiv_apply_lt_zero
    (hv : ∀ y, v y = 0 → CMDiffAt 1 (fun z ↦ (⟨z, v z⟩ : TangentBundle I M)) y)
    (hφ : ∀ y, IsMIntegralCurve (fun t ↦ φ t y) v)
    (hvf : ∀ y, v y ≠ 0 → mvfderiv I f y (v y) < 0) (hK : IsCompact K)
    (hdisc : IsTotallyDisconnected ({p | v p = 0} ∩ K)) (hxK : ∀ᶠ t in atBot, φ t x ∈ K) :
    ∃ p ∈ K, v p = 0 ∧ Tendsto (fun t ↦ φ t x) atBot (𝓝 p) := by
  obtain ⟨hanti, hcont, hrest⟩ := lyapunov_of_mvfderiv_apply_lt_zero hv hφ hvf
  obtain ⟨p, ⟨hp, hpK⟩, hlim⟩ := exists_tendsto_atBot_of_antitone hK hxK (hanti x) hdisc
    (fun z _ ↦ hcont z) fun z _ ↦ hrest z
  exact ⟨p, hpK, hp, hlim⟩

end Flow
