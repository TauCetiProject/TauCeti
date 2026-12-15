/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Complex.Euclidean.Prod
public import TauCeti.Analysis.Normed.Lp.ProdLp.HemisphereGraph
public import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# The hemispheres of `S²` as graphs over the unit disc

The closed upper and lower hemispheres of the unit sphere `S² ⊆ ℝ³` are the graphs of
`u ↦ ±√(1 - ‖u‖²)` over the closed unit disc of `ℂ`, identified with the plane `x₂ = 0` by
`u ↦ (Re u, Im u)`. For a sign `c` (that is, `c ^ 2 = 1`), `TauCeti.hemisphereGraph` sends a point
`u` of the disc to `(Re u, Im u, c √(1 - ‖u‖²))`. The two hemispheres cover the sphere, agree on
the equator `‖u‖ = 1`, and meet only there.

These are the hemispheres `TauCeti.prodHemisphereGraph` of the unit sphere of `WithLp 2 (ℂ × ℝ)`,
moved into `ℝ³` by the linear isometry `TauCeti.complexProdRealLinearIsometryEquiv`,
`(u, t) ↦ (Re u, Im u, t)`, and their properties are derived from the general ones there. They
are also the coordinate form, over the unit disc of `ℂ`, of the inverse of
`TauCeti.hemisphereHomeomorph`, which parametrizes the closed hemisphere around any unit vector
`p` of a real inner product space by the closed unit ball of `(ℝ ∙ p)ᗮ`. The disc of `ℂ` is the one
used by `D² × S¹` solid tori, so these graphs are the solid tori `S¹ × D²₊` and `S¹ × D²₋` of
`S¹ × S²`.

## Main definitions

* `TauCeti.hemisphereGraphPoint c u`: the point `(Re u, Im u, c √(1 - ‖u‖²))` of `ℝ³`.
* `TauCeti.hemisphereGraph hc`: the hemisphere of sign `c` of `S²`, as a map from the closed unit
  disc of `ℂ`.

## Main results

* `TauCeti.eq_of_hemisphereGraph_eq`: a point of a hemisphere determines the point of the disc.
* `TauCeti.hemisphereGraph_eq_of_norm_eq_one`: the hemispheres agree on the equator.
* `TauCeti.norm_eq_one_of_hemisphereGraph_eq`: hemispheres of opposite signs meet only over the
  boundary of the disc.
* `TauCeti.exists_hemisphereGraph_eq_iff`: a point of `S²` lies on the hemisphere of sign `c`
  exactly when `c` times its last coordinate is nonnegative.
-/

public section

noncomputable section

open Metric

namespace TauCeti

/-- The point `(Re u, Im u, c √(1 - ‖u‖²))` of `ℝ³`, the image of
`TauCeti.prodHemisphereGraphPoint c u` under `TauCeti.complexProdRealLinearIsometryEquiv`; for
`c = 1` and `c = -1` and `u` in the closed unit disc this is the upper and the lower hemisphere of
`S²`. -/
def hemisphereGraphPoint (c : ℝ) (u : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  complexProdRealLinearIsometryEquiv (prodHemisphereGraphPoint c u)

/-- The first coordinate of `TauCeti.hemisphereGraphPoint c u` is the real part of `u`. -/
@[simp]
theorem hemisphereGraphPoint_apply_zero (c : ℝ) (u : ℂ) : hemisphereGraphPoint c u 0 = u.re := by
  simp [hemisphereGraphPoint]

/-- The second coordinate of `TauCeti.hemisphereGraphPoint c u` is the imaginary part of `u`. -/
@[simp]
theorem hemisphereGraphPoint_apply_one (c : ℝ) (u : ℂ) : hemisphereGraphPoint c u 1 = u.im := by
  simp [hemisphereGraphPoint]

/-- The last coordinate of `TauCeti.hemisphereGraphPoint c u` is `c √(1 - ‖u‖²)`. -/
@[simp]
theorem hemisphereGraphPoint_apply_two (c : ℝ) (u : ℂ) :
    hemisphereGraphPoint c u 2 = c * √(1 - ‖u‖ ^ 2) := by
  simp [hemisphereGraphPoint]

/-- For a sign `c`, the points `TauCeti.hemisphereGraphPoint c u` over the closed unit disc lie on
the unit sphere. -/
theorem hemisphereGraphPoint_mem_sphere {c : ℝ} (hc : c ^ 2 = 1) (u : closedBall (0 : ℂ) 1) :
    hemisphereGraphPoint c u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (LinearIsometryEquiv.map_mem_unitSphere_iff _ _).2 (prodHemisphereGraphPoint_mem_sphere hc u)

/-- The hemisphere of `S²` of sign `c`, the graph of `u ↦ c √(1 - ‖u‖²)` over the closed unit
disc of `ℂ`: the hemisphere `TauCeti.prodHemisphereGraph hc` of the unit sphere of
`WithLp 2 (ℂ × ℝ)`, moved into `ℝ³` by `TauCeti.complexProdRealLinearIsometryEquiv`. -/
def hemisphereGraph {c : ℝ} (hc : c ^ 2 = 1) (u : closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  complexProdRealLinearIsometryEquiv.unitSphereEquiv (prodHemisphereGraph hc u)

/-- `TauCeti.hemisphereGraph hc u` is the point `TauCeti.hemisphereGraphPoint c u`. -/
@[simp]
theorem coe_hemisphereGraph_apply {c : ℝ} (hc : c ^ 2 = 1) (u : closedBall (0 : ℂ) 1) :
    (hemisphereGraph hc u : EuclideanSpace ℝ (Fin 3)) = hemisphereGraphPoint c u := by
  simp [hemisphereGraph, hemisphereGraphPoint]

/-- The hemisphere graphs are continuous. -/
@[fun_prop]
theorem continuous_hemisphereGraph {c : ℝ} (hc : c ^ 2 = 1) : Continuous (hemisphereGraph hc) :=
  (LinearIsometryEquiv.isometry_unitSphereEquiv _).continuous.comp
    (continuous_prodHemisphereGraph hc)

/-- The first two coordinates of a point of a hemisphere recover the point of the disc, whatever
the signs of the two hemispheres. -/
theorem eq_of_hemisphereGraph_eq {c c' : ℝ} {hc : c ^ 2 = 1} {hc' : c' ^ 2 = 1}
    {u v : closedBall (0 : ℂ) 1} (h : hemisphereGraph hc u = hemisphereGraph hc' v) : u = v :=
  eq_of_prodHemisphereGraph_eq (Equiv.injective _ h)

/-- The hemispheres of any two signs agree on the equator. -/
theorem hemisphereGraph_eq_of_norm_eq_one {c c' : ℝ} (hc : c ^ 2 = 1) (hc' : c' ^ 2 = 1)
    {u : closedBall (0 : ℂ) 1} (hu : ‖(u : ℂ)‖ = 1) :
    hemisphereGraph hc u = hemisphereGraph hc' u :=
  congrArg _ (prodHemisphereGraph_eq_of_norm_eq_one hc hc' hu)

/-- Hemispheres of opposite signs meet only over the boundary of the disc. -/
theorem norm_eq_one_of_hemisphereGraph_eq {c c' : ℝ} {hc : c ^ 2 = 1} {hc' : c' ^ 2 = 1}
    (hcc' : c ≠ c') {u v : closedBall (0 : ℂ) 1}
    (h : hemisphereGraph hc u = hemisphereGraph hc' v) : ‖(v : ℂ)‖ = 1 :=
  norm_eq_one_of_prodHemisphereGraph_eq hcc' (Equiv.injective _ h)

/-- A point of `S²` lies on the hemisphere of sign `c` if and only if its last coordinate `x₂` has
`0 ≤ c x₂`; it then lies over the point `x₀ + i x₁` of the disc. -/
theorem exists_hemisphereGraph_eq_iff {c : ℝ} (hc : c ^ 2 = 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ u, hemisphereGraph hc u = x) ↔ 0 ≤ c * (x : EuclideanSpace ℝ (Fin 3)) 2 := by
  simp_rw [hemisphereGraph, ← Equiv.eq_symm_apply]
  simpa using exists_prodHemisphereGraph_eq_iff hc
    (complexProdRealLinearIsometryEquiv.unitSphereEquiv.symm x)

end TauCeti
