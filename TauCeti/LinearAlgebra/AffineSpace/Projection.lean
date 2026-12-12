/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Projections along a direction and vanishing linear maps

Projection along `d` identifies points whose difference is a scalar multiple of `d`.
A linear map killing `d` therefore vanishes on differences inside one projection fibre.
If it also kills `F -ᵥ E`, it vanishes on differences of points whose quotient images lie
in the image of the supporting line parametrized by `AffineMap.lineMap E F`.

These identities are used in the Gauss-code triangle-move analysis with the determinant
linear form whose two fixed directions are `F -ᵥ E` and `d`.
-/

public section

namespace Polygon

variable {R V P : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V P]

variable (R) in
/-- Projection along `d` sends a point to the quotient class of its displacement from `p₀`. -/
def projAlong (p₀ : P) (d : V) : P →ᵃ[R] V ⧸ R ∙ d :=
  (R ∙ d).mkQ.toAffineMap.comp (AffineEquiv.vaddConst R p₀).symm.toAffineMap

/-- Evaluation of projection along a direction in the quotient module. -/
theorem projAlong_apply (p₀ : P) (d : V) (p : P) :
    projAlong R p₀ d p = Submodule.Quotient.mk (p -ᵥ p₀) :=
  (rfl)

/-- Two points have equal quotient images exactly when their difference is parallel to `d`. -/
@[simp] theorem projAlong_eq_projAlong_iff {p₀ : P} {d : V} {x y : P} :
    projAlong R p₀ d x = projAlong R p₀ d y ↔ ∃ a : R, a • d = x -ᵥ y := by
  rw [projAlong_apply, projAlong_apply, Submodule.Quotient.eq, vsub_sub_vsub_cancel_right,
    Submodule.mem_span_singleton]

end Polygon

namespace LinearMap

variable {R V W P : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V P]
  [AddCommMonoid W] [Module R W]

/-- A linear map killing the projection direction vanishes on a difference within one fibre. -/
theorem map_vsub_eq_zero_of_projAlong_eq (L : V →ₗ[R] W) {p₀ u v : P} {d : V}
    (hd : L d = 0) (h : Polygon.projAlong R p₀ d u = Polygon.projAlong R p₀ d v) :
    L (u -ᵥ v) = 0 := by
  obtain ⟨a, ha⟩ := Polygon.projAlong_eq_projAlong_iff.mp h
  simp only [← ha, map_smul, hd, smul_zero]

/-- If a linear map kills `d` and the direction of `EF`, it vanishes on `y -ᵥ X` whenever
each point has the quotient image of some point on the supporting line `EF`. -/
theorem map_vsub_eq_zero_of_projAlong_lineMap_eq (L : V →ₗ[R] W)
    {X E F p₀ y : P} {d : V} {s₀ s : R} (hd : L d = 0) (hEF : L (F -ᵥ E) = 0)
    (hπX : Polygon.projAlong R p₀ d X =
      Polygon.projAlong R p₀ d (AffineMap.lineMap E F s₀))
    (hπy : Polygon.projAlong R p₀ d y =
      Polygon.projAlong R p₀ d (AffineMap.lineMap E F s)) :
    L (y -ᵥ X) = 0 := by
  have hline : AffineMap.lineMap E F s -ᵥ AffineMap.lineMap E F s₀ =
      (s - s₀) • (F -ᵥ E) := by
    simpa only [vsub_self, zero_add, sub_smul] using
      AffineMap.lineMap_vsub_lineMap_eq_vsub_add_smul_sub_smul E F E F s s₀
  have hexternal : L (AffineMap.lineMap E F s -ᵥ AffineMap.lineMap E F s₀) = 0 := by
    simp only [hline, map_smul, hEF, smul_zero]
  have hchord : y -ᵥ X = (y -ᵥ AffineMap.lineMap E F s) +
      (AffineMap.lineMap E F s -ᵥ AffineMap.lineMap E F s₀) +
      (AffineMap.lineMap E F s₀ -ᵥ X) := by
    simp only [vsub_add_vsub_cancel]
  rw [hchord]
  simp only [map_add, L.map_vsub_eq_zero_of_projAlong_eq hd hπy,
    hexternal, L.map_vsub_eq_zero_of_projAlong_eq hd hπX.symm, add_zero]

end LinearMap
