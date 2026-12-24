/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Relabelling and the Euler characteristic of two points

The boundary of the edge `{0, 1}` in `Fin 5` is the complex of two points, with Euler
characteristic `2`. The vertex map `Fin 5 → Fin 2` sending `0` to `0` and everything else to `1`
is not injective, but it is injective on the two vertices used, so the image complex still has
Euler characteristic `2` (`PreAbstractSimplicialComplex.eulerChar_map`). Collapsing both points to
one vertex, by a map not injective on the vertices, gives a single point, of Euler characteristic
`1`: the injectivity hypothesis cannot be dropped.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.RelabelEulerChar

/-- Two points: the boundary of the edge `{0, 1}` in `Fin 5`. -/
abbrev twoPoints : _root_.PreAbstractSimplicialComplex (Fin 5) := simplexBoundary {0, 1}

/-- The two points have Euler characteristic `2`. -/
theorem eulerChar_twoPoints : twoPoints.eulerChar = 2 := by
  rw [eulerChar_def, faces_simplexBoundary_pair (by decide), finsum_mem_pair (by decide)]
  rfl

/-- A relabelling `Fin 5 → Fin 2`, injective on `{0, 1}` but not on `Fin 5`. -/
def squash (i : Fin 5) : Fin 2 := if i = 0 then 0 else 1

/-- `squash` is not injective. -/
theorem not_injective_squash : ¬ Function.Injective squash := fun h => by
  have := @h 1 2 (by decide)
  exact absurd this (by decide)

/-- Relabelling the two points by `squash` keeps the Euler characteristic `2`. -/
theorem eulerChar_map_squash : (twoPoints.map squash).eulerChar = 2 := by
  rw [eulerChar_map twoPoints squash, eulerChar_twoPoints]
  intro x hx y hy hxy
  rw [Set.mem_ofPred_eq, mem_simplexBoundary] at hx hy
  have hx' : x ∈ ({0, 1} : Finset (Fin 5)) := Finset.singleton_subset_iff.mp hx.2.subset
  have hy' : y ∈ ({0, 1} : Finset (Fin 5)) := Finset.singleton_subset_iff.mp hy.2.subset
  clear hx hy
  revert x y
  decide

/-- Collapsing both points to one vertex gives a single point, of Euler characteristic `1`. -/
theorem eulerChar_map_const : (twoPoints.map fun _ => (0 : Fin 2)).eulerChar = 1 := by
  have hfaces : (twoPoints.map fun _ => (0 : Fin 2)).faces = {{0}} := by
    rw [faces_map, faces_simplexBoundary_pair (by decide), Set.image_pair]
    simp
  rw [eulerChar_def, hfaces, finsum_mem_singleton]
  rfl

end TauCeti.RelabelEulerChar
