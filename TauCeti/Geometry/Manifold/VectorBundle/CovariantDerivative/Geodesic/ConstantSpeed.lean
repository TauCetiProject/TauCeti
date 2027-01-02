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

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.`
  `apply_curveVelocity_maximalGeodesic_self`:
  `g(γ_v', γ_v') = g_p(v, v)`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
-/

public section

open CovariantDerivative
open scoped ContDiff Manifold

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
