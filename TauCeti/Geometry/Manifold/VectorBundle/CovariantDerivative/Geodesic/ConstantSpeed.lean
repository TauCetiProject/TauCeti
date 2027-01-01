/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Maximal

/-!
# The squared speed of a maximal geodesic

Let `∇` be a `C¹` connection compatible with a nondegenerate metric `g` of any signature. The
squared speed `g(γ', γ')` of a geodesic `γ` of `∇` is constant
(`CovariantDerivative.IsGeodesicOn.apply_curveVelocityWithin_self_eq`), so along the maximal
geodesic `γ_v` with initial velocity `v ∈ T_p M` it is `g_p(v, v)`.

For an indefinite metric this does not decide whether the velocity vanishes. That holds for any `C¹`
connection by uniqueness of geodesics: a geodesic with velocity zero at one parameter is constant.

## Main results

* `CovariantDerivative.IsGeodesicOn.curveVelocityWithin_ne_zero`: a geodesic whose velocity is
  nonzero at one parameter has nonzero velocity throughout.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.apply_curveVelocity_maximalGeodesic_self`:
  `g(γ_v', γ_v') = g_p(v, v)`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
-/

public section

open CovariantDerivative
open scoped ContDiff Manifold

/-- **The velocity of a geodesic vanishes nowhere or everywhere.** A geodesic of a `C¹` connection
on a preconnected parameter set whose velocity is nonzero at one parameter has nonzero velocity at
every parameter. -/
theorem CovariantDerivative.IsGeodesicOn.curveVelocityWithin_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I.tangent (TangentBundle I M)]
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov 1] {γ : ℝ → M} {s : Set ℝ} (hγ : cov.IsGeodesicOn γ s)
    (hs : IsPreconnected s) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (h : TauCeti.Manifold.curveVelocityWithin I γ s t₀ ≠ 0) :
    TauCeti.Manifold.curveVelocityWithin I γ s t ≠ 0 := by
  intro h0
  -- Otherwise `γ` has the velocity lift of the constant geodesic at `γ t`.
  have hlift := hγ.eqOn_curveVelocityLiftWithin
    (cov.isGeodesicOn_const hγ.uniqueDiffOn (γ t)) hs ht
    (by rw [TauCeti.Manifold.curveVelocityLiftWithin_const,
      TauCeti.Manifold.curveVelocityLiftWithin_apply, h0]) ht₀
  rw [TauCeti.Manifold.curveVelocityLiftWithin_const,
    TauCeti.Manifold.curveVelocityLiftWithin_apply] at hlift
  exact h (congrArg (fun z : TangentBundle I M ↦ (z.snd : E)) hlift)

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {p : M} {v : TangentSpace I p} {t : ℝ}

/-- **The squared speed of a maximal geodesic** is that of its initial velocity:
`g(γ_v'(t), γ_v'(t)) = g_p(v, v)`, for a `C¹` connection compatible with `g`. -/
theorem IsMetricCompatible.apply_curveVelocity_maximalGeodesic_self
    [ContMDiffCovariantDerivative cov 1] (h : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (ht : t ∈ cov.geodesicInterval p v) :
    g (cov.maximalGeodesic p v t) (curveVelocity I (cov.maximalGeodesic p v) t)
      (curveVelocity I (cov.maximalGeodesic p v) t) = g p v v := by
  have hopen := cov.isOpen_geodesicInterval p v
  have h0 := cov.zero_mem_geodesicInterval p v
  have hconst := (cov.isGeodesicOn_maximalGeodesic p v).apply_curveVelocityWithin_self_eq h hk
    (cov.isPreconnected_geodesicInterval p v) ht h0
  rw [curveVelocityWithin_of_mem_nhds (hopen.mem_nhds ht),
    curveVelocityWithin_of_mem_nhds (hopen.mem_nhds h0),
    CovariantDerivative.curveVelocity_maximalGeodesic_zero] at hconst
  exact hconst.trans (g.apply_congr (cov.maximalGeodesic_zero p v) rfl rfl)

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
