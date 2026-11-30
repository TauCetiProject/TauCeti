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

/-!
# Coordinates on the unit flat torus

The unit flat torus `𝕋^d = ℝ^d / ℤ^d` (`TauCeti.HardSphere.UnitFlatTorus d`) and Mathlib's
`UnitAddTorus (Fin d) = Fin d → ℝ / ℤ` are the same compact group: reducing each coordinate
modulo `ℤ` identifies them (`TauCeti.HardSphere.UnitFlatTorus.coordEquiv`), as topological
additive groups. The lattice Haar measure of `𝕋^d` and the product of the Haar probability
measures of the circle factors are both Haar probability measures, so the identification is
measure preserving (`TauCeti.HardSphere.UnitFlatTorus.measurePreserving_coordEquiv`).

The norms differ: `𝕋^d` carries the Euclidean quotient norm, the distance to the lattice, while
`UnitAddTorus (Fin d)` carries the supremum of the circle norms, so the identification is not an
isometry in dimension at least two.

## Main definitions

* `TauCeti.HardSphere.UnitFlatTorus.coordEquiv`: the coordinate identification
  `𝕋^d ≃ₜ+ UnitAddTorus (Fin d)`.

## Main results

* `TauCeti.HardSphere.UnitFlatTorus.coordEquiv_mk`: the identification reduces the coordinates of
  a lift modulo `ℤ`.
* `TauCeti.HardSphere.UnitFlatTorus.measurePreserving_coordEquiv`: it is measure preserving.
-/

public noncomputable section

open Module Set MeasureTheory

namespace TauCeti.HardSphere

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}

namespace UnitFlatTorus

/-- Reduction of the coordinates modulo `ℤ`, from `ℝ^d` onto `UnitAddTorus (Fin d)`. -/
@[expose] def coordHom (d : ℕ) : E[d] →+ UnitAddTorus (Fin d) :=
  AddMonoidHom.pi fun i ↦
    (QuotientAddGroup.mk' _).comp (EuclideanSpace.proj i : E[d] →L[ℝ] ℝ).toLinearMap.toAddMonoidHom

/-- The `i`-th coordinate of `coordHom d x` is `x i` modulo `ℤ`. -/
@[simp]
theorem coordHom_apply (x : E[d]) (i : Fin d) : coordHom d x i = ((x i : ℝ) : UnitAddCircle) :=
  rfl

/-- Reduction of the coordinates modulo `ℤ` is continuous. -/
theorem continuous_coordHom : Continuous (coordHom d) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (EuclideanSpace.proj i).continuous

/-- Every point of `UnitAddTorus (Fin d)` has a lift to `ℝ^d`. -/
theorem surjective_coordHom : Function.Surjective (coordHom d) := by
  intro y
  choose x hx using fun i ↦ QuotientAddGroup.mk_surjective (y i)
  exact ⟨WithLp.toLp 2 x, funext fun i ↦ by simpa using hx i⟩

/-- The kernel of the reduction of the coordinates modulo `ℤ` is the integer lattice `ℤ^d`. -/
theorem ker_coordHom : (coordHom d).ker = (FlatTorus.lattice d).toAddSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, FlatTorus.mem_lattice_iff,
    funext_iff, coordHom_apply, Pi.zero_apply, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  exact forall_congr' fun i ↦ exists_congr fun k ↦ eq_comm

/-- The coordinate identification of the unit flat torus `𝕋^d = ℝ^d / ℤ^d` with
`UnitAddTorus (Fin d)`, reducing each coordinate of a lift modulo `ℤ`, as an isomorphism of
topological additive groups. It is measure preserving (`measurePreserving_coordEquiv`) but not an
isometry: the two tori carry the Euclidean and the supremum quotient norms. -/
@[expose] def coordEquiv (d : ℕ) : UnitFlatTorus d ≃ₜ+ UnitAddTorus (Fin d) :=
  let e : UnitFlatTorus d ≃+ UnitAddTorus (Fin d) :=
    (QuotientAddGroup.quotientAddEquivOfEq ker_coordHom.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ surjective_coordHom)
  have he : Continuous e :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 continuous_coordHom
  { e with
    continuous_toFun := he
    continuous_invFun := (he.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }

/-- The coordinate identification reduces the coordinates of a lift modulo `ℤ`. -/
@[simp]
theorem coordEquiv_mk (x : E[d]) (i : Fin d) :
    coordEquiv d (LatticeTorus.mk _ x) i = ((x i : ℝ) : UnitAddCircle) := by
  rw [LatticeTorus.mk_apply]
  rfl

/-- The coordinate identification of `𝕋^d` with `UnitAddTorus (Fin d)` carries the lattice Haar
measure to the product of the Haar probability measures of the circle factors. -/
theorem measurePreserving_coordEquiv :
    MeasurePreserving (coordEquiv d) volume volume := by
  have : IsProbabilityMeasure (volume : Measure (UnitFlatTorus d)) := ⟨volume_univ⟩
  have : (volume : Measure (UnitFlatTorus d)).IsAddHaarMeasure :=
    inferInstanceAs (ZLattice.quotientHaar (FlatTorus.lattice d) volume).IsAddHaarMeasure
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    ⟨by simp [volume_pi, Measure.pi_univ]⟩
  have hm : Measurable (coordEquiv d) := (coordEquiv d).continuous.measurable
  exact ⟨hm, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

end UnitFlatTorus

end TauCeti.HardSphere
