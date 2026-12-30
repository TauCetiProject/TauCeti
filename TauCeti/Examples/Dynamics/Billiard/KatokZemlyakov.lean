/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Surface
public import TauCeti.Examples.Dynamics.Billiard.RationalPolygon
import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Vertex

/-!
# The Katok–Zemlyakov surface of the L-shaped hexagon

The L-shaped hexagon has five interior angles `π / 2` and one interior angle `3π / 2`, since its
sides are perpendicular and its interior angles sum to `4π`. Its reflection group has order `4`. So
the Katok–Zemlyakov surface has one cone point of angle `6π`, and all its other cone points have
angle `2π`: they are regular points of the flat structure.

## Main results

* `TauCeti.Examples.KatokZemlyakov.exists_coneAngle_lShape`: the cone angles of the surface.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

open Set
open TauCeti.PolygonalTable TauCeti.Examples.RationalPolygon
open scoped Real

namespace TauCeti.Examples.KatokZemlyakov

/-- **The Katok–Zemlyakov surface of the L-shaped hexagon** has one cone point of angle `6π`, and
all its other cone points have angle `2π`. -/
theorem exists_coneAngle_lShape :
    ∃ p₀ : (ofSimplePolygon lShapeSimplePolygon).translationSurface.conePoints,
      (ofSimplePolygon lShapeSimplePolygon).translationSurface.coneAngle p₀ = 6 * π ∧
      ∀ p ≠ p₀, (ofSimplePolygon lShapeSimplePolygon).translationSurface.coneAngle p = 2 * π := by
  obtain ⟨j₀, hj₀, huniq⟩ := existsUnique_interiorAngle_lShape
  set T := ofSimplePolygon lShapeSimplePolygon with hT
  have hv (j) : lShapeSimplePolygon.toPolygon j ∈ T.vertexSet := by
    rw [hT, vertexSet_ofSimplePolygon]
    exact mem_range_self j
  have hc (j) : lShapeSimplePolygon.toPolygon j ∈ T.carrier :=
    T.isClosed_carrier.frontier_subset (T.vertexSet_subset_frontier (hv j))
  have h₀ : T.interiorAngle (lShapeSimplePolygon.toPolygon j₀) = π * (3 : ℕ) / (2 : ℕ) := by
    rw [hj₀]
    push_cast
    ring
  have hcount := ncard_setOf_proj_mul_eq_natCard (x := ⟨_, hc j₀⟩)
    (T.vertexSet_subset_frontier (hv j₀)) (by decide) h₀
  rw [natCard_reflectionGroup_lShape] at hcount
  obtain ⟨q, hq⟩ := ncard_eq_one.1 (show {p : T.KatokZemlyakovSurface |
    T.mirrorStructure.proj p = ⟨_, hc j₀⟩}.ncard = 1 by lia)
  have hmem (p : T.KatokZemlyakovSurface) (hp : T.mirrorStructure.proj p = ⟨_, hc j₀⟩) :
      p = q := by
    have : p ∈ ({q} : Set T.KatokZemlyakovSurface) := hq ▸ hp
    exact this
  have hproj : T.mirrorStructure.proj (T.mirrorStructure.point 1 ⟨_, hc j₀⟩) = ⟨_, hc j₀⟩ :=
    MirrorStructure.proj_point _ _ _
  refine ⟨⟨T.mirrorStructure.point 1 ⟨_, hc j₀⟩, by
    rw [conePoints_translationSurface, point_mem_vertexPoints]
    exact hv j₀⟩, ?_, ?_⟩
  · rw [coneAngle_translationSurface_of_interiorAngle_eq (m := 3) (n := 2) (by decide)
      (by rw [hproj]; exact h₀)]
    push_cast
    ring
  · rintro ⟨p, hp⟩ hne
    have hp' := hp
    rw [conePoints_translationSurface] at hp'
    induction p using MirrorStructure.Unfolding.induction_on with
    | point g x =>
      rw [point_mem_vertexPoints, vertexSet_ofSimplePolygon] at hp'
      obtain ⟨j, hj⟩ := hp'
      have hxj : x = ⟨_, hc j⟩ := Subtype.ext hj.symm
      subst hxj
      have hjj : j ≠ j₀ := by
        rintro rfl
        refine hne (Subtype.ext ?_)
        exact (hmem _ (MirrorStructure.proj_point _ _ _)).trans (hmem _ hproj).symm
      have hα := (interiorAngle_lShape_eq_or j).resolve_right fun h => hjj (huniq j h)
      rw [coneAngle_translationSurface_of_interiorAngle_eq (m := 1) (n := 2)
        (by decide) (by
          rw [MirrorStructure.proj_point]
          refine hα.trans ?_
          push_cast
          ring), Nat.cast_one, mul_one]

end TauCeti.Examples.KatokZemlyakov
