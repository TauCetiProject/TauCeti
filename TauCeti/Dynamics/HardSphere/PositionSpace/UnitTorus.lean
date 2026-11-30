/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic

/-!
# The unit flat torus

The unit flat torus `𝕋^d = ℝ^d / ℤ^d` (`TauCeti.HardSphere.UnitFlatTorus`) is the lattice torus of
the integer lattice `TauCeti.FlatTorus.lattice d`, the `ℤ`-span of the standard basis of
`EuclideanSpace ℝ (Fin d)`, with the Euclidean quotient norm and the lattice Haar measure. A nonzero
vector of `ℤ^d` has norm at least one (`TauCeti.FlatTorus.one_le_norm_of_mem_lattice`), attained
by the standard basis vectors, so in positive dimension the first successive minimum of `ℤ^d` is
`1` and the injectivity radius of `𝕋^d` is `1/2`. The integer lattice has covolume one, so `𝕋^d`
has total mass `1`.

## Main results

* `TauCeti.HardSphere.successiveMin_lattice`: in positive dimension the first successive minimum
  of `ℤ^d` for the closed unit ball is one.
* `TauCeti.HardSphere.UnitFlatTorus.volume_univ`: `𝕋^d` has total mass one.
* `TauCeti.HardSphere.UnitFlatTorus.radius_eq`: in positive dimension the injectivity radius of
  `𝕋^d` is `1/2`.

## References

README §1.3 of the TauCetiRoadmap roadmap `HardSphereDynamicsAndKineticLimits`.
-/

public noncomputable section

open Module Set MeasureTheory
open scoped ENNReal

namespace TauCeti.HardSphere

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The unit flat torus `𝕋^d = ℝ^d / ℤ^d`, with the Euclidean quotient norm and the lattice Haar
measure. -/
abbrev UnitFlatTorus (d : ℕ) := LatticeTorus (FlatTorus.lattice d)

variable {d : ℕ}

/-- In positive dimension the first successive minimum of the integer lattice `ℤ^d` for the
closed unit ball is one. -/
theorem successiveMin_lattice (h : 0 < finrank ℝ E[d]) :
    ZLattice.successiveMin (FlatTorus.lattice d) (ConvexBody.closedUnitBall E[d]) ⟨0, h⟩ = 1 := by
  have hK : (0 : E[d]) ∈ interior (ConvexBody.closedUnitBall E[d] : Set E[d]) :=
    ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall
  have hd : 0 < d := by rwa [finrank_euclideanSpace_fin] at h
  refine le_antisymm ?_ ?_
  · have hb := FlatTorus.single_mem_lattice (n := d) ⟨0, hd⟩ 1
    have hb0 : EuclideanSpace.single (⟨0, hd⟩ : Fin d) ((1 : ℤ) : ℝ) ≠ 0 := by simp
    simpa using ZLattice.firstMinimum_le_norm (FlatTorus.lattice d) h hb hb0
  · by_contra! hlt
    have hnn := ZLattice.successiveMin_nonneg (FlatTorus.lattice d)
      (ConvexBody.closedUnitBall E[d]) ⟨0, h⟩
    obtain ⟨x, hxL, hx0, hxK⟩ :=
      (ZLattice.successiveMin_zero_le_iff (FlatTorus.lattice d) hK h hnn).1 le_rfl
    rw [ConvexBody.mem_smul_iff_norm_le_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall hnn]
      at hxK
    linarith [FlatTorus.one_le_norm_of_mem_lattice hxL hx0]

namespace UnitFlatTorus

/-- The unit flat torus has total mass one. -/
theorem volume_univ : volume (univ : Set (UnitFlatTorus d)) = 1 := by
  rw [LatticeTorus.volume_univ, FlatTorus.covolume_lattice, ENNReal.ofReal_one]

/-- In positive dimension the injectivity radius of the unit flat torus is `1/2`. -/
theorem radius_eq (hd : 0 < d) :
    FlatPositionSpace.radius d (UnitFlatTorus d) = ENNReal.ofReal (1 / 2) := by
  have h : 0 < finrank ℝ E[d] := by rwa [finrank_euclideanSpace_fin]
  rw [LatticeTorus.radius_eq, LatticeTorus.injectivityRadius_eq_of_finrank_pos _ h,
    successiveMin_lattice h]

end UnitFlatTorus

end TauCeti.HardSphere
