/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.EuclideanOrbitSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Orientation

/-!
# Orientations of orbit spaces of Euclidean space

Let a group `Γ` act freely, properly discontinuously and by isometries on a finite-dimensional real
inner product space `E` with an orientation `o`, for instance `ℝⁿ` with its standard orientation. If
every element of `Γ` preserves `o`, then `o` descends to the orbit space `E ⧸ Γ` with its Euclidean
metric. Since `E` is connected, this is the only case in which `E ⧸ Γ` carries an orientation, and
the descended orientation and its negative are then the only ones
(`TauCeti.Manifold.Orientation.eq_or_eq_neg`).

## Main results

* `TauCeti.EuclideanOrbitSpace.isOrientationPreservingAt_mk`: the orbit projection preserves
  orientations into the descended orientation.
* `TauCeti.EuclideanOrbitSpace.nonempty_orientation_iff`: `E ⧸ Γ` carries an orientation exactly
  when every element of `Γ` preserves `o`.
-/

public section

open TauCeti.Manifold.Orientation
open scoped Manifold

namespace TauCeti.EuclideanOrbitSpace

variable {Γ E ι : Type*} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MulAction Γ E] [IsIsometricSMul Γ E] [ProperlyDiscontinuousSMul Γ E]
  [IsCancelSMul Γ E] [Fintype ι] (o : Manifold.Orientation 𝓘(ℝ, E) E ι)

/-- If every element of `Γ` preserves the orientation `o` of `E`, the orbit projection preserves
orientations from `o` to the descended orientation of `E ⧸ Γ`. -/
@[to_additive (attr := simp) EuclideanAddOrbitSpace.isOrientationPreservingAt_mk /-- If every
element of the additive group `Γ` preserves the orientation `o` of `E`, the orbit projection
preserves orientations from `o` to the descended orientation of the orbit space. -/]
theorem isOrientationPreservingAt_mk
    (h : ∀ (γ : Γ) x, IsOrientationPreservingAt o o (γ • ·) x) (x : E) :
    IsOrientationPreservingAt o ((o.quotient h).withMetric (metric Γ E)) (mk Γ E) x := by
  rw [mk_eq_comp]
  exact (isOrientationPreservingAt_toWithMetric _ _ _).comp
    (isOrientationPreservingAt_quotientMk o h x)

/-- The orbit space `E ⧸ Γ` of a free, properly discontinuous action by isometries carries an
orientation exactly when every element of `Γ` preserves the orientation `o` of `E`. -/
@[to_additive EuclideanAddOrbitSpace.nonempty_orientation_iff /-- The orbit space of a free,
properly discontinuous additive action by isometries carries an orientation exactly when every
element of the group preserves the orientation `o` of `E`. -/]
theorem nonempty_orientation_iff :
    Nonempty (Manifold.Orientation 𝓘(ℝ, E) (WithMetric (metric Γ E)) ι) ↔
      ∀ (γ : Γ) x, IsOrientationPreservingAt o o (γ • ·) x := by
  rw [nonempty_orientation_withMetric_iff, nonempty_orientation_quotient_iff o]

end TauCeti.EuclideanOrbitSpace
