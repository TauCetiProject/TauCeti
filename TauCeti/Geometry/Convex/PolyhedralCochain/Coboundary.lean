/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Subdivision.Boundary
import TauCeti.Geometry.Convex.PolyhedralCochain.Ridge

/-!
# The coboundary of polyhedral cochains

The signed facet sum defines a linear coboundary on polyhedral cochain classes.
It raises codimension by one, squares to zero, and commutes with coefficient maps.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Differential.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti.PolyhedralCochain

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {R E E' : Type*} [Ring R] [AddCommGroup E] [Module R E]
  [AddCommGroup E'] [Module R E'] {k : ℕ}

/-- The polyhedral coboundary, obtained by taking the signed boundary facets of
any finite presentation. It raises codimension by one. -/
def coboundary : PolyhedralCochain R h E k →ₗ[R] PolyhedralCochain R h E (k + 1) :=
  lift OrientedCell.cellCoboundary OrientedCell.cellCoboundary_reverse
    (fun σ Q hQ => by
      ext c
      simp only [LinearMap.sum_apply]
      exact σ.cellCoboundary_eq_sum_of_isOrientedSubdivision hQ c)

/-- On a generator, the coboundary is its signed facet sum. -/
@[simp]
theorem coboundary_mk (σ : OrientedCell h k) (c : E) :
    coboundary (mk (R := R) σ c) = σ.cellCoboundary c :=
  lift_mk _ _ _ σ c

/-- Compute the coboundary using any finite presentation of the cochain. -/
@[simp]
theorem coboundary_ofFinsupp (f : OrientedCell h k →₀ E) :
    coboundary (ofFinsupp (R := R) f) = ofFinsupp (coboundaryPresentation (R := R) f) := by
  rw [ofFinsupp_coboundaryPresentation]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single σ c => simp

/-- The signed coboundary squares to zero on cochain classes. -/
@[simp]
theorem coboundary_coboundary (x : PolyhedralCochain R h E k) :
    coboundary (coboundary x) = 0 := by
  obtain ⟨f, rfl⟩ := ofFinsupp_surjective x
  simpa only [coboundary_ofFinsupp] using
    ofFinsupp_coboundaryPresentation_coboundaryPresentation (R := R) f

/-- Changing coefficients commutes with the polyhedral coboundary. -/
@[simp]
theorem map_coboundary (f : E →ₗ[R] E') (x : PolyhedralCochain R h E k) :
    map f (coboundary x) = coboundary (map f x) := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mk σ c => simp

end TauCeti.PolyhedralCochain
