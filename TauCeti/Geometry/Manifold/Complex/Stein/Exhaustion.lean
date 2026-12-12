/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Holomorphically convex exhaustions of Stein manifolds

On a weakly locally compact σ-compact Stein manifold `M` the holomorphic hull
`TauCeti.mholomorphicHull I K` of a compact set `K` is compact, so the manifold has a compact
exhaustion `K₀ ⊆ interior K₁ ⊆ K₁ ⊆ ⋯` by holomorphically convex compact sets, those equal to
their holomorphic hull (`TauCeti.IsSteinManifold.exists_compactExhaustion_mholomorphicHull_eq`).
Each shell `K (n + 2) \ interior (K (n + 1))` is compact and disjoint from `K n`, so the hull
separators of `TauCeti.Geometry.Manifold.Complex.Stein.Basic`
(`IsCompact.exists_mdifferentiable_eventually_norm_lt_of_disjoint_mholomorphicHull`) apply to it:
there are finitely many global holomorphic functions that are small on a neighbourhood of `K n`
while at each point of the shell one of them is large. In the classical construction of a smooth
strictly plurisubharmonic exhaustion of a Stein manifold, large powers of finitely many
separators for each shell are the terms of a series of squared moduli.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., §5.1.
-/

public section

open scoped Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace IsSteinManifold

variable (I M)

/-- **Holomorphically convex exhaustion.** A weakly locally compact σ-compact Stein manifold, such
as a second-countable one modelled on a finite-dimensional space, has a compact exhaustion
`K₀ ⊆ interior K₁ ⊆ K₁ ⊆ ⋯` by holomorphically convex compact sets: `K n` is its own holomorphic
hull for every `n`. -/
theorem exists_compactExhaustion_mholomorphicHull_eq [IsSteinManifold I M]
    [WeaklyLocallyCompactSpace M] [SigmaCompactSpace M] :
    ∃ K : CompactExhaustion M, ∀ n, mholomorphicHull I (K n) = K n := by
  obtain ⟨K, hK⟩ := (mholomorphicHull (M := M) I).exists_compactExhaustion_forall_isClosed
    fun _ hK ↦ isCompact_mholomorphicHull (I := I) hK
  exact ⟨K, fun n ↦ (hK n).closure_eq⟩

end IsSteinManifold

end TauCeti
