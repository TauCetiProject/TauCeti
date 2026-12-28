/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Neat.Basic

/-!
# Collared neat embeddings

Let `f : S → W` be a neat embedding (`TauCeti.IsNeatEmbedding`) of manifolds modelled on the
half-spaces `𝓡∂ (k + 1)` and `𝓡∂ (n + 1)`, and let `c_S : ∂S × [0, 1) → S` and
`c_W : ∂W × [0, 1) → W` be smooth collars (`TauCeti.SmoothCollar`). The embedding is *collared* for
`c_S` and `c_W` (`TauCeti.IsCollaredNeatEmbedding`) when, near the boundary, it is the restriction
`∂f : ∂S → ∂W` times the identity of the depth in collar coordinates: for some `ε > 0`,

`f (c_S (x, t)) = c_W (∂f x, t)` for every `x ∈ ∂S` and every depth `t < ε`.

Every neat embedding is transverse to `∂W`
(`TauCeti.IsNeatEmbedding.mvfderiv_normal_comp_ne_zero`); a collared one is moreover a product
along the collar lines of `W` near `∂W`. This is the form needed to extend a neat submanifold by
cylindrical ends, to give it tubular neighbourhoods which are products along the boundary, and to
glue neat pairs along common boundary pieces. Since collar depths are less than `1`, only `ε ≤ 1`
matters.

The identity of `W` is collared for any collar of `W` and itself
(`TauCeti.isCollaredNeatEmbedding_id`). Product cylinders `L × [0, 1]` in `Y × [0, 1]` are collared
for the product collars; see `TauCeti/Geometry/Manifold/Boundary/Neat/Cylinder.lean`.

## Main definitions

* `TauCeti.IsCollaredNeatEmbedding`: a neat embedding which is a product near the boundary in the
  coordinates of given collars of its source and target.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 4, §6 (collars and neat submanifolds).
-/

public section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {k n : ℕ} {m m' : WithTop ℕ∞} {S W : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (k + 1)) S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- A **collared neat embedding** for the collars `cS` of `S` and `cW` of `W`: a neat embedding
`f : S → W` which, in collar coordinates near the boundary, is its restriction `∂f : ∂S → ∂W` times
the identity of the depth. That is, for some `ε > 0`, `f (cS (x, t)) = cW (∂f x, t)` for every
boundary point `x` of `S` and every depth `t < ε`. -/
@[mk_iff]
structure IsCollaredNeatEmbedding (cS : SmoothCollar k m S) (cW : SmoothCollar n m' W)
    (f : S → W) : Prop where
  /-- A collared neat embedding is a neat embedding. -/
  isNeatEmbedding : IsNeatEmbedding k n f
  /-- Near the boundary, a collared neat embedding reads as the restriction to the boundary times
  the identity of the depth, in the coordinates of the two collars. -/
  exists_pos_apply_collar_eq : ∃ ε : ℝ, 0 < ε ∧
    ∀ (x : (𝓡∂ (k + 1)).boundary S) (t : normalIioOpens 1), (t : EuclideanHalfSpace 1).val 0 < ε →
      f (cS (x, t)) = cW (isNeatEmbedding.mapsTo_boundary.restrict f _ _ x, t)

/-- The identity of a manifold with boundary is a collared neat embedding for any collar and
itself. -/
theorem isCollaredNeatEmbedding_id [IsManifold (𝓡∂ (n + 1)) ∞ W] (c : SmoothCollar n m W) :
    IsCollaredNeatEmbedding c c (id : W → W) where
  isNeatEmbedding := isNeatEmbedding_id
  exists_pos_apply_collar_eq := ⟨1, one_pos, fun _ _ _ ↦ rfl⟩

end TauCeti
