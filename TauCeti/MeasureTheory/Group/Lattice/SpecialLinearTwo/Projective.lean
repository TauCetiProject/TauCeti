/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.FundamentalDomain.QuotientGroup
public import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Covolume
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.ProjectiveSpecialLinearTwo
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.ModularCharacter.SpecialLinearGroup
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# The covolume of `PSL(2, ℤ)` in `PSL(2, ℝ)`

Give `PSL(2, ℝ)` the Haar measure pushed forward from `SL(2, ℝ)`
(`Matrix.ProjectiveSpecialLinearGroup.instMeasureSpacePSL2R`), so that the orbit map
`g ↦ g • i` pushes it forward to the hyperbolic area `dx dy / y²` of `ℍ`. In this normalization
the image of `PSL(2, ℤ)` in `PSL(2, ℝ)`, the modular group, is a lattice of covolume
`π / 3`, the area of the modular fundamental domain.

The proof descends from `SL(2, ℝ)`. The centre `{±1}` of `SL(2, ℝ)` lies in `SL(2, ℤ)`, so a
fundamental domain `D` of `SL(2, ℤ)` maps to a fundamental domain of `PSL(2, ℤ)` whose measure
is that of `D ∪ -D`, twice the covolume `π / 6` of `SL(2, ℤ)`
(`MeasureTheory.covolume_map_mk'`).

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.instIsMulRightInvariantPSL2R`,
  `Matrix.ProjectiveSpecialLinearGroup.instIsInvInvariantPSL2R`: the Haar measure of
  `PSL(2, ℝ)` is right invariant and inversion invariant, since `SL(2, ℝ)` is unimodular.
* `Matrix.ProjectiveSpecialLinearGroup.covolume_range_psl2zToPSL2R`: the covolume of the left
  action of `PSL(2, ℤ)` on `PSL(2, ℝ)` is `π / 3`.
* `Matrix.ProjectiveSpecialLinearGroup.exists_isFundamentalDomain_range_psl2zToPSL2R`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_isFundamentalDomain_op_range_psl2zToPSL2R`:
  fundamental domains of measure `π / 3` for the left and right actions of `PSL(2, ℤ)`.
* `Matrix.ProjectiveSpecialLinearGroup.covolume_op_range_psl2zToPSL2R`: so is the covolume of its
  right action, the covolume of the lattice.
* `Matrix.ProjectiveSpecialLinearGroup.isLattice_range_psl2zToPSL2R`: `PSL(2, ℤ)` is a lattice in
  `PSL(2, ℝ)`.

## References

* Frederick M. Goodman, Pierre de la Harpe, Vaughan F. R. Jones, *Coxeter Graphs and Towers of
  Algebras*, Springer, 1989, §3.3.
-/

public section

open MeasureTheory Measure Set
open scoped MatrixGroups ENNReal Real

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.SpecialLinearGroup

/-- The Haar measure of `PSL(2, ℝ)` is right invariant: `PSL(2, ℝ)` is unimodular. -/
instance instIsMulRightInvariantPSL2R : (volume : Measure PSL(2, ℝ)).IsMulRightInvariant :=
  QuotientGroup.isMulRightInvariant_map_mk _ _

/-- The Haar measure of `PSL(2, ℝ)` is invariant under inversion. -/
instance instIsInvInvariantPSL2R : (volume : Measure PSL(2, ℝ)).IsInvInvariant :=
  isInvInvariant_of_isMulRightInvariant _

/-- A fundamental domain of `SL(2, ℤ)` acting on `SL(2, ℝ)` by left multiplication. -/
private theorem exists_isFundamentalDomain_range_map_intCast :
    ∃ D : Set SL(2, ℝ),
      IsFundamentalDomain (SpecialLinearGroup.map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range
        D volume := by
  obtain ⟨D, -, hD⟩ := Subgroup.exists_isFundamentalDomain_mul_left
    (SpecialLinearGroup.map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range volume
  exact ⟨D, hD⟩

/-- The image of `PSL(2, ℤ)` in `PSL(2, ℝ)` is countable, as a discrete subgroup of a second
countable group. -/
instance instCountableRangePsl2zToPSL2R : Countable psl2zToPSL2R.range :=
  countable_of_Lindelof_of_discrete

/-- **The covolume of `PSL(2, ℤ)` acting on `PSL(2, ℝ)` by left multiplication** is `π / 3`:
twice the covolume `π / 6` of `SL(2, ℤ)` in `SL(2, ℝ)`. -/
theorem covolume_range_psl2zToPSL2R :
    covolume psl2zToPSL2R.range PSL(2, ℝ) = ENNReal.ofReal (π / 3) := by
  obtain ⟨D, hD⟩ := exists_isFundamentalDomain_range_map_intCast
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (π / 6) = ENNReal.ofReal (π / 3) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  rw [TauCeti.range_psl2zToPSL2R_eq_map_range, volume_psl2r_eq,
    covolume_map_mk' center_le_range_map_intCast (hD.hasFundamentalDomain _),
    ENat.card_eq_coe_natCard, card_center_eq_two_of_neZero, Nat.cast_ofNat, ENat.toENNReal_ofNat,
    covolume_range_map_intCast, h2]

/-- The image of a fundamental domain of `SL(2, ℤ)` is a fundamental domain of `PSL(2, ℤ)`
acting on `PSL(2, ℝ)` by left multiplication, of measure `π / 3`. -/
theorem exists_isFundamentalDomain_range_psl2zToPSL2R :
    ∃ D : Set PSL(2, ℝ), IsFundamentalDomain psl2zToPSL2R.range D volume ∧
      volume D = ENNReal.ofReal (π / 3) := by
  obtain ⟨D, hD⟩ := exists_isFundamentalDomain_range_map_intCast
  have hD' := hD.image_mk center_le_range_map_intCast
  rw [← TauCeti.range_psl2zToPSL2R_eq_map_range, ← volume_psl2r_eq] at hD'
  exact ⟨_, hD', hD'.covolume_eq_volume.symm.trans covolume_range_psl2zToPSL2R⟩

/-- **A fundamental domain of the lattice `PSL(2, ℤ)` in `PSL(2, ℝ)`**, for its right action
`g ↦ g γ`, of measure `π / 3`: the inverse of a fundamental domain of the left action. -/
theorem exists_isFundamentalDomain_op_range_psl2zToPSL2R :
    ∃ D : Set PSL(2, ℝ), IsFundamentalDomain psl2zToPSL2R.range.op D volume ∧
      volume D = ENNReal.ofReal (π / 3) := by
  obtain ⟨D, hD, hDv⟩ := exists_isFundamentalDomain_range_psl2zToPSL2R
  exact ⟨_, hD.preimage_inv_op, by rwa [Measure.measure_preimage_inv]⟩

/-- **The covolume of the lattice `PSL(2, ℤ)` in `PSL(2, ℝ)`** is `π / 3`: the covolume of its
right action `g ↦ g γ`, in the normalization of the Haar measure for which the orbit map
`g ↦ g • i` pushes it forward to the hyperbolic area. -/
theorem covolume_op_range_psl2zToPSL2R :
    covolume psl2zToPSL2R.range.op PSL(2, ℝ) = ENNReal.ofReal (π / 3) := by
  obtain ⟨D, hD, -⟩ := exists_isFundamentalDomain_range_psl2zToPSL2R
  exact (Subgroup.covolume_op_eq_covolume (hD.hasFundamentalDomain _)).trans
    covolume_range_psl2zToPSL2R

/-- **`PSL(2, ℤ)` is a lattice in `PSL(2, ℝ)`.** -/
theorem isLattice_range_psl2zToPSL2R : psl2zToPSL2R.range.IsLattice volume := by
  obtain ⟨D, hD, hDv⟩ := exists_isFundamentalDomain_range_psl2zToPSL2R
  exact Subgroup.isLattice_of_isFundamentalDomain_measure_lt_top hD
    (hDv.trans_lt ENNReal.ofReal_lt_top)

end Matrix.ProjectiveSpecialLinearGroup
