/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Boundary.Circle
public import TauCeti.Geometry.Manifold.Orientation.AddCircle.Lift

/-!
# Extending orientation-preserving diffeomorphisms on labelled boundary circles

On finitely many disjoint parametrized inward collars, prescribed circle diffeomorphisms that
preserve the positive orientation extend simultaneously by an ambient diffeotopy. The final map
is the prescribed product map on each smaller collar, which gives the boundary map together
with its collar germ. The support is contained in the union of the larger collars, so sets
disjoint from them stay fixed throughout the extension.

The construction uses the degree-one lift and the interpolation of
`exists_diffeotopy_extend_boundaryCircles_of_lifts`. See Hirsch, *Differential Topology*,
Chapter 8, §§1–2, for extension of isotopies across collars.
-/

public section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)] {n : ℕ∞}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- Extend prescribed orientation-preserving circle diffeomorphisms simultaneously across
finitely many disjoint labelled inward collars. The final map agrees with the product map
through depth one, and the whole diffeotopy is supported in a compact subset of the union of the
depth-two collars. On each circle, orientation preservation can be checked at the origin. -/
theorem exists_diffeotopy_extend_boundaryCircles {ι : Type*} [Finite ι] (hn : n ≠ 0)
    {χ : ι → EuclideanHalfSpace 1 × AddCircle T → M}
    (hχ : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ)) J n (χ i))
    (hχo : ∀ i, IsOpenEmbedding (χ i))
    (hdis : Pairwise fun i j ↦ Disjoint (range (χ i)) (range (χ j)))
    (φ : ι → AddCircle T ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle T)
    (hφ : ∀ i, (AddCircle.orientation T).IsOrientationPreservingAt
      (AddCircle.orientation T) (φ i) 0) :
    ∃ (Φ : Diffeotopy J n M) (K : Set M), IsCompact K ∧
      K ⊆ ⋃ i, χ i '' ({r : EuclideanHalfSpace 1 | r.val 0 ≤ 2} ×ˢ univ) ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      ∀ i (r : EuclideanHalfSpace 1) (θ : AddCircle T), r.val 0 ≤ 1 →
        Φ.final (χ i (r, θ)) = χ i (r, φ i θ) := by
  have h (i : ι) := ((φ i).isOrientationPreservingAt_iff_exists_addCircle_lift_deriv_pos
    (by exact_mod_cast hn) 0).mp (hφ i)
  choose F hF hcoe hper hpos using h
  exact exists_diffeotopy_extend_boundaryCircles_of_lifts hχ hχo hdis hF hper hpos hcoe

end TauCeti
