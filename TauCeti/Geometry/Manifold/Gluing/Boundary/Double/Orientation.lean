/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.Double
public import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Orientations of the double

Let `M` be a `C^k` manifold modelled on `𝓡∂ (n + 1)`, `1 ≤ k`, with a smooth collar `c`, and let
`D(M)` be its double with the atlas `c.doubleChartedSpace`. The two inclusions `ι₁, ι₂ : M → D(M)`
have invertible derivatives at every point (`SmoothCollar.isInvertible_mfderiv_double_inl`), so an
orientation `O` of `D(M)` restricts to each copy of `M`, by pullback. The restrictions are the
unique orientations of `M` from which `ι₁` and `ι₂` preserve orientation, and they determine `O`,
since the two copies cover `D(M)`.

## Main definitions

* `TauCeti.SmoothCollar.doubleOrientationInl`, `TauCeti.SmoothCollar.doubleOrientationInr`: the
  restrictions of an orientation of `D(M)` to the two copies of `M`.

## Main results

* `TauCeti.SmoothCollar.isOrientationPreservingAt_doubleOrientationInl` and
  `TauCeti.SmoothCollar.eq_doubleOrientationInl_iff` (and the `inr` versions): `ι₁` preserves
  orientation from the restriction, which is the only orientation of `M` with this property.
* `TauCeti.SmoothCollar.doubleOrientationInl_neg`, `TauCeti.SmoothCollar.doubleOrientationInr_neg`:
  restriction commutes with reversing the orientation.
* `TauCeti.SmoothCollar.doubleOrientation_ext`: an orientation of `D(M)` is determined by its two
  restrictions.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Proposition
  15.15 (pullbacks of orientations) and Theorem 9.29 (gluing along boundaries).
-/

public noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

namespace SmoothCollar

variable {n : ℕ} {k : ℕ∞ω} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (c : SmoothCollar n k M)
  [IsManifold (𝓡∂ (n + 1)) k M] (hk : 1 ≤ k)

variable {c} in
/-- The restriction of an orientation `O` of the double `D(M)` to the first copy of `M`: its
pullback along the inclusion `ι₁ : M → D(M)`, whose derivative is invertible at every point. -/
def doubleOrientationInl
    (O : letI := c.doubleChartedSpace
      Manifold.Orientation (𝓡 (n + 1)) (BoundaryDouble n M) (Fin (n + 1))) :
    Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)) :=
  letI := c.doubleChartedSpace
  haveI := c.isManifold_double.of_le hk
  haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  O.pullback (c.contMDiff_double_inl.of_le hk) (c.isInvertible_mfderiv_double_inl hk) (by simp)

variable {c} in
/-- The restriction of an orientation `O` of the double `D(M)` to the second copy of `M`: its
pullback along the inclusion `ι₂ : M → D(M)`. -/
def doubleOrientationInr
    (O : letI := c.doubleChartedSpace
      Manifold.Orientation (𝓡 (n + 1)) (BoundaryDouble n M) (Fin (n + 1))) :
    Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)) :=
  letI := c.doubleChartedSpace
  haveI := c.isManifold_double.of_le hk
  haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  O.pullback (c.contMDiff_double_inr.of_le hk) (c.isInvertible_mfderiv_double_inr hk) (by simp)

variable (O : letI := c.doubleChartedSpace
  Manifold.Orientation (𝓡 (n + 1)) (BoundaryDouble n M) (Fin (n + 1)))

/-- The first inclusion `ι₁ : M → D(M)` preserves orientation from the restriction of `O` to `O`. -/
@[simp]
theorem isOrientationPreservingAt_doubleOrientationInl (x : M) :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    Manifold.Orientation.IsOrientationPreservingAt (doubleOrientationInl hk O) O
      BoundaryDouble.inl x := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ x

/-- The second inclusion `ι₂ : M → D(M)` preserves orientation from the restriction of `O` to
`O`. -/
@[simp]
theorem isOrientationPreservingAt_doubleOrientationInr (x : M) :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    Manifold.Orientation.IsOrientationPreservingAt (doubleOrientationInr hk O) O
      BoundaryDouble.inr x := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ x

/-- The restriction of `O` to the first copy is the only orientation of `M` from which `ι₁`
preserves orientation at every point. -/
theorem eq_doubleOrientationInl_iff {o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))} :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    o = doubleOrientationInl hk O ↔
      ∀ x, Manifold.Orientation.IsOrientationPreservingAt o O BoundaryDouble.inl x := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.eq_pullback_iff _ _ _ _

/-- The restriction of `O` to the second copy is the only orientation of `M` from which `ι₂`
preserves orientation at every point. -/
theorem eq_doubleOrientationInr_iff {o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))} :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    o = doubleOrientationInr hk O ↔
      ∀ x, Manifold.Orientation.IsOrientationPreservingAt o O BoundaryDouble.inr x := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.eq_pullback_iff _ _ _ _

/-- Restricting the opposite orientation of the double to the first copy gives the opposite
restriction. -/
@[simp]
theorem doubleOrientationInl_neg : doubleOrientationInl hk (-O) = -doubleOrientationInl hk O := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.pullback_neg _ _ _ _

/-- Restricting the opposite orientation of the double to the second copy gives the opposite
restriction. -/
@[simp]
theorem doubleOrientationInr_neg : doubleOrientationInr hk (-O) = -doubleOrientationInr hk O := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.pullback_neg _ _ _ _

/-- **An orientation of the double is determined by its restrictions to the two copies.** -/
theorem doubleOrientation_ext {O O' : letI := c.doubleChartedSpace
      Manifold.Orientation (𝓡 (n + 1)) (BoundaryDouble n M) (Fin (n + 1))}
    (hl : doubleOrientationInl hk O = doubleOrientationInl hk O')
    (hr : doubleOrientationInr hk O = doubleOrientationInr hk O') : O = O' := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  ext y
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ :=
    (BoundaryDouble.range_inl_union_range_inr (n := n) (M := M)).symm ▸ mem_univ y
  · exact Manifold.Orientation.orientationAt_eq_of_pullback_eq _ _ _ _ hl x
  · exact Manifold.Orientation.orientationAt_eq_of_pullback_eq _ _ _ _ hr x

end SmoothCollar

end TauCeti
