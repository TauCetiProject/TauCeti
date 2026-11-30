/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.UnitTorus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Module.ZLattice.Quotient

/-!
# Coordinates on the unit flat torus

The unit flat torus `𝕋^d = ℝ^d / ℤ^d` (`TauCeti.HardSphere.UnitFlatTorus d`) and Mathlib's
`UnitAddTorus (Fin d) = Fin d → ℝ / ℤ` are the same compact group: reducing each coordinate
modulo `ℤ` identifies them (`TauCeti.HardSphere.UnitFlatTorus.coordEquiv`), as topological
additive groups. It is the circle-coordinate isomorphism `Module.Basis.quotientLatticeEquiv`
of a lattice basis, for the standard basis of `ℤ^d`. The lattice Haar measure of `𝕋^d` and the
product of the Haar probability measures of the circle factors are both Haar probability
measures, so the identification is measure preserving
(`TauCeti.HardSphere.UnitFlatTorus.measurePreserving_coordEquiv`).

The norms differ: `𝕋^d` carries the Euclidean quotient norm, the distance to the lattice, while
`UnitAddTorus (Fin d)` carries the supremum of the circle norms, so the identification is not an
isometry in dimension at least two.

## Main definitions

* `TauCeti.HardSphere.UnitFlatTorus.coordEquiv`: the coordinate identification
  `𝕋^d ≃ₜ+ UnitAddTorus (Fin d)`.

## Main results

* `TauCeti.HardSphere.UnitFlatTorus.coordEquiv_mk`: the identification reduces the coordinates of
  a lift modulo `ℤ`, and `TauCeti.HardSphere.UnitFlatTorus.coordEquiv_symm_apply` inverts it.
* `TauCeti.HardSphere.UnitFlatTorus.measurePreserving_coordEquiv`: it is measure preserving.
-/

public noncomputable section

open Module Set MeasureTheory

namespace TauCeti.HardSphere

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}

namespace UnitFlatTorus

/-- The coordinate identification of the unit flat torus `𝕋^d = ℝ^d / ℤ^d` with
`UnitAddTorus (Fin d)`, reducing each coordinate of a lift modulo `ℤ`, as an isomorphism of
topological additive groups: `Module.Basis.quotientLatticeEquiv` for the standard basis
`FlatTorus.latticeBasis d` of `ℤ^d`. It is measure preserving (`measurePreserving_coordEquiv`)
but not an isometry: the two tori carry the Euclidean and the supremum quotient norms. -/
def coordEquiv (d : ℕ) : UnitFlatTorus d ≃ₜ+ UnitAddTorus (Fin d) :=
  -- `quotientLatticeEquiv` is stated for an additive subgroup `L` through `L.toIntSubmodule`; for
  -- `L = (FlatTorus.lattice d).toAddSubgroup` this is `FlatTorus.lattice d` by structure
  -- projections, as in `Module.Basis.orbitRelQuotientLatticeEquiv`.
  haveI : IsZLattice ℝ (FlatTorus.lattice d).toAddSubgroup.toIntSubmodule :=
    FlatTorus.instIsZLatticeLattice
  (FlatTorus.latticeBasis d).quotientLatticeEquiv (L := (FlatTorus.lattice d).toAddSubgroup)

/-- The coordinate identification reduces the coordinates of a lift modulo `ℤ`. -/
@[simp]
theorem coordEquiv_mk (x : E[d]) :
    coordEquiv d (LatticeTorus.mk _ x) = fun i ↦ ((x i : ℝ) : UnitAddCircle) := by
  have : IsZLattice ℝ (FlatTorus.lattice d).toAddSubgroup.toIntSubmodule :=
    FlatTorus.instIsZLatticeLattice
  funext i
  rw [coordEquiv, LatticeTorus.mk_apply]
  -- The evaluation lemma of `quotientLatticeEquiv` gives the coordinate in the real basis of
  -- `latticeBasis d`, read on `(lattice d).toAddSubgroup.toIntSubmodule`; this is
  -- `FlatTorus.lattice d` by structure projections, where that basis is the standard basis.
  refine (Basis.quotientLatticeEquiv_apply_mk (L := (FlatTorus.lattice d).toAddSubgroup)
    (FlatTorus.latticeBasis d) x i).trans ?_
  change (((FlatTorus.latticeBasis d).ofZLatticeBasis ℝ (FlatTorus.lattice d)).repr x i :
    UnitAddCircle) = _
  simp

/-- The inverse coordinate identification sends reduced coordinates to the class of the vector
with these coordinates. -/
@[simp]
theorem coordEquiv_symm_apply (x : Fin d → ℝ) :
    (coordEquiv d).symm (fun i ↦ ((x i : ℝ) : UnitAddCircle)) =
      LatticeTorus.mk _ (WithLp.toLp 2 x) := by
  rw [ContinuousAddEquiv.symm_apply_eq, coordEquiv_mk]

/-- The coordinate identification of `𝕋^d` with `UnitAddTorus (Fin d)` carries the lattice Haar
measure to the product of the Haar probability measures of the circle factors. -/
theorem measurePreserving_coordEquiv :
    MeasurePreserving (coordEquiv d) volume volume := by
  have : IsProbabilityMeasure (volume : Measure (UnitFlatTorus d)) := ⟨volume_univ⟩
  have := FlatPositionSpace.isAddHaarMeasure_volume (d := d) (X := UnitFlatTorus d)
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    ⟨by simp [volume_pi, Measure.pi_univ]⟩
  have hm : Measurable (coordEquiv d) := (coordEquiv d).continuous.measurable
  exact ⟨hm, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

end UnitFlatTorus

end TauCeti.HardSphere
