/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Surface
public import TauCeti.Examples.Dynamics.Billiard.RationalPolygon
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import TauCeti.Dynamics.Billiard.PolygonalTable.InteriorAngle

/-!
# The Katok–Zemlyakov surface of the L-shaped hexagon

The L-shaped hexagon has five interior angles `π / 2` and one interior angle `3π / 2`, since its
sides are perpendicular and its interior angles sum to `4π`. Its reflection group has order `4`. So
the Katok–Zemlyakov surface has one cone point of angle `6π`, and all its other cone points have
angle `2π`: they are regular points of the flat structure.

## Main results

* `TauCeti.Examples.KatokZemlyakov.interiorAngle_lShape_eq_or`: every interior angle of the L-shaped
  hexagon is `π / 2` or `3π / 2`.
* `TauCeti.Examples.KatokZemlyakov.existsUnique_interiorAngle_lShape`: exactly one interior angle of
  the L-shaped hexagon is `3π / 2`.
* `TauCeti.Examples.KatokZemlyakov.exists_coneAngle_lShape`: the cone angles of the surface.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

open Set
open TauCeti.PolygonalTable TauCeti.Examples.RationalPolygon
open scoped EuclideanGeometry Real

namespace TauCeti.Examples.KatokZemlyakov

/-- The interior angles of the L-shaped hexagon are `π / 2` and `3π / 2`. -/
theorem interiorAngle_lShape_eq_or (j : Fin lShapeSimplePolygon.numVertices) :
    (ofSimplePolygon lShapeSimplePolygon).interiorAngle (lShapeSimplePolygon.toPolygon j) = π / 2 ∨
      (ofSimplePolygon lShapeSimplePolygon).interiorAngle (lShapeSimplePolygon.toPolygon j) =
        3 * π / 2 := by
  have h := angle_lShapeSimplePolygon ((finRotate _).symm j)
  rw [Equiv.apply_symm_apply, EuclideanGeometry.angle_comm] at h
  rcases interiorAngle_ofSimplePolygon_eq_or lShapeSimplePolygon j with h' | h' <;> rw [h'] <;>
    rw [h]
  · exact .inl rfl
  · exact .inr (by ring)

/-- **Exactly one interior angle of the L-shaped hexagon is `3π / 2`**, by the angle sum. -/
theorem existsUnique_interiorAngle_lShape : ∃! j : Fin lShapeSimplePolygon.numVertices,
    (ofSimplePolygon lShapeSimplePolygon).interiorAngle (lShapeSimplePolygon.toPolygon j) =
      3 * π / 2 := by
  classical
  have hsum := sum_interiorAngle_ofSimplePolygon lShapeSimplePolygon
  set β := fun j : Fin lShapeSimplePolygon.numVertices =>
    (ofSimplePolygon lShapeSimplePolygon).interiorAngle (lShapeSimplePolygon.toPolygon j)
  have hval (j) : β j = π / 2 + if β j = 3 * π / 2 then π else 0 := by
    split_ifs with h
    · rw [h]
      ring
    · rw [add_zero]
      exact (interiorAngle_lShape_eq_or j).resolve_right h
  have hcard : (Finset.univ.filter fun j => β j = 3 * π / 2).card = 1 := by
    have h₁ : ∑ j, β j = ∑ j, (π / 2 + if β j = 3 * π / 2 then π else 0) :=
      Finset.sum_congr rfl fun j _ => hval j
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h₁
    have h₂ := h₁.symm.trans hsum
    have hn : (lShapeSimplePolygon.numVertices : ℝ) = 6 := by
      exact_mod_cast numVertices_lShapeSimplePolygon
    have h₃ : ((Finset.univ.filter fun j => β j = 3 * π / 2).card : ℝ) = 1 :=
      mul_right_cancel₀ Real.pi_ne_zero (by linear_combination h₂ + π / 2 * hn)
    exact_mod_cast h₃
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hcard
  have hmem (i) : β i = 3 * π / 2 ↔ i = j := by
    rw [← Finset.mem_singleton (a := j), ← hj, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  exact ⟨j, (hmem j).2 rfl, fun i hi => (hmem i).1 hi⟩

/-- The reflection group of the L-shaped hexagon is finite. -/
instance finite_reflectionGroup_lShape :
    Finite (ofSimplePolygon lShapeSimplePolygon).reflectionGroup :=
  Nat.finite_of_card_ne_zero (by rw [natCard_reflectionGroup_lShape]; decide)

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
  have hcount := ncard_setOf_proj_eq_mul (x := ⟨_, hc j₀⟩) (T.vertexSet_subset_frontier (hv j₀))
    (by decide) h₀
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
