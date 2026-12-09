/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.SecondFundamentalForm.Family
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
import TauCeti.Topology.VectorBundle.Bilinear

/-!
# Strict convexity in a smooth metric family

Strict convexity is open jointly in a positive smooth metric parameter and the boundary point.
It is stable on compact subsets of the boundary, and a compact strictly convex boundary stays
strictly convex for nearby parameters. The parameter space is a C¹ manifold; no compactness or
separation assumption is imposed on it.

The family second fundamental form and its joint continuity are supplied by
`SecondFundamentalForm.Family`. The openness arguments reuse the native bilinear positivity
results in `Topology.VectorBundle.Bilinear`.

## Main results

* `ContMDiffNondegenerateMetricFamily.isOpen_setOf_isStrictlyConvexAt`: joint openness.
* `IsCompact.isOpen_setOf_metricFamily_isStrictlyConvexOn`: uniform openness on a compact subset.
* `ContMDiffNondegenerateMetricFamily.eventually_isStrictlyConvexBoundary`: compact stability.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Chapter 3, Section 3.3: stability of strict
  convexity under small metric perturbations (the passage cited in roadmap Section 2.3).
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Inventiones Mathematicae 205 (2016), Section 1, the remark following the main local inversion
  theorem on stability under sufficiently small metric perturbations.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  (g : ContMDiffNondegenerateMetricFamily (𝓡∂ (n + 1)) M IP P)
  (hpos : ∀ q : P × M, ∀ v : TangentSpace (𝓡∂ (n + 1)) q.2,
    v ≠ 0 → 0 < g q v v)

/-- The boundary carries its native smooth manifold structure. -/
local instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    ((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M

/-- Strict convexity is an open condition jointly in the smooth metric parameter and the
boundary point. The predicate is the existing strict-convexity predicate of the slice metric. -/
theorem isOpen_setOf_isStrictlyConvexAt :
    IsOpen {z : P × (𝓡∂ (n + 1)).boundary M |
      let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos z.1).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexAt z.2} := by
  have h := TauCeti.isOpen_setOf_forall_bilinear_bundle_apply_self_pos.preimage
    (g.continuous_boundarySecondFundamentalForm hpos)
  convert h using 1
  ext z
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos z.1).toRiemannianMetric⟩
  simp only [mem_preimage, mem_ofPred_eq, TauCeti.isStrictlyConvexAt_iff,
    LinearMap.toContinuousBilinearMap_apply, boundarySecondFundamentalForm_def]

/-- Strict convexity on a compact subset of the boundary is an open condition on the
smooth metric parameter. No compactness or separation assumption is needed on the parameter. -/
theorem _root_.IsCompact.isOpen_setOf_metricFamily_isStrictlyConvexOn
    {K : Set ((𝓡∂ (n + 1)).boundary M)} (hK : IsCompact K) :
    IsOpen {p : P |
      let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexOn K} := by
  have h := hK.isOpen_setOf_forall_mem_forall_bilinear_apply_self_pos
    (fun p q ↦ (g.boundarySecondFundamentalForm hpos p q).toContinuousBilinearMap)
    (g.continuous_boundarySecondFundamentalForm hpos)
  convert h using 1
  ext p
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
  simp only [mem_ofPred_eq, TauCeti.isStrictlyConvexOn_iff, TauCeti.isStrictlyConvexAt_iff,
    LinearMap.toContinuousBilinearMap_apply, boundarySecondFundamentalForm_def]

/-- A compact boundary that is strictly convex for one metric slice stays strictly convex
for all nearby parameters of a positive smooth native metric family. -/
theorem eventually_isStrictlyConvexBoundary
    [CompactSpace ((𝓡∂ (n + 1)).boundary M)] {p₀ : P}
    (hp₀ : let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p₀).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexBoundary n M) :
    ∀ᶠ p in nhds p₀,
      let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexBoundary n M := by
  have hopen := IsCompact.isOpen_setOf_metricFamily_isStrictlyConvexOn g hpos
    (isCompact_univ : IsCompact (univ : Set ((𝓡∂ (n + 1)).boundary M)))
  rw [Filter.eventually_iff]
  simpa only [mem_ofPred_eq, TauCeti.isStrictlyConvexOn_univ_iff] using hopen.mem_nhds
    (by simpa only [mem_ofPred_eq, TauCeti.isStrictlyConvexOn_univ_iff] using hp₀)

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
