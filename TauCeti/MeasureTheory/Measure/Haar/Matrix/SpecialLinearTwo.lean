/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Analysis.Complex.UpperHalfPlane.Splitting
public import TauCeti.MeasureTheory.Constructions.BorelSpace.SpecialLinearGroup
public import TauCeti.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.MeasureTheory.Group.HomogeneousSpace
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Haar measure on `SL(2, ℝ)`

The group `SL(2, ℝ)` acts transitively on the upper half-plane `ℍ`, and the stabilizer `K` of `i`
is compact (it is `SO(2)`). Mathlib's continuous section `UpperHalfPlane.toSL2R` of the orbit map
`g ↦ g • i` splits `SL(2, ℝ)` as `ℍ × K` (`UpperHalfPlane.toSL2RMulHomeomorph`): every `g` is
uniquely `toSL2R z * k` with `z = g • i` and `k ∈ K`. This file builds a left Haar measure on
`SL(2, ℝ)` from this splitting: the push-forward of the product of the invariant measure
`dx dy / y²` on `ℍ` and the normalized Haar measure of `K`.

This is the case of `SL(2, ℝ)` acting on `ℍ` of the general construction for homogeneous spaces with
compact stabilizers in `TauCeti/MeasureTheory/Group/HomogeneousSpace.lean`, which shows that the
push-forward is a Haar measure (`MeasureTheory.Measure.isHaarMeasure_map_prod_stabilizer`).

The normalization makes the orbit map `g ↦ g • i` measure preserving onto `ℍ`: the preimage of a
set `E ⊆ ℍ` has the hyperbolic area of `E` (`Matrix.SpecialLinearGroup.volume_preimage_smul_I`).
This is the Haar measure on `SL(2, ℝ)` used for the lattice `SL(2, ℤ)` and its covolume.

## Main definitions

* `Matrix.SpecialLinearGroup.instMeasureSpaceSL2R`: the Haar measure on `SL(2, ℝ)` normalized by
  the hyperbolic area of `ℍ` and total mass one on `K`.

## Main results

* `Matrix.SpecialLinearGroup.instIsHaarMeasureSL2R`: the measure is a left Haar measure.
* `Matrix.SpecialLinearGroup.volume_preimage_smul_I`: the orbit map `g ↦ g • i` pushes it
  forward to the hyperbolic area measure of `ℍ`.

## References

* Frederick M. Goodman, Pierre de la Harpe, Vaughan F. R. Jones, *Coxeter Graphs and Towers of
  Algebras*, Springer, 1989, §3.3.
-/

public section

noncomputable section

open MeasureTheory Measure Set Topology UpperHalfPlane
open UpperHalfPlane (I)
open scoped MatrixGroups ENNReal

namespace Matrix.SpecialLinearGroup

/-- The normalized Haar measure on the compact stabilizer `K` of `i`, of total mass one. -/
abbrev stabilizerIHaar : Measure (MulAction.stabilizer SL(2, ℝ) I) :=
  haarMeasure ⊤

/-- **The Haar measure on `SL(2, ℝ)`.** It is the push-forward along the splitting
`ℍ × K ≃ₜ SL(2, ℝ)` of the product of the invariant measure `dx dy / y²` on `ℍ` and the Haar
measure of mass one on the stabilizer `K` of `i`. It is a left Haar measure
(`Matrix.SpecialLinearGroup.instIsHaarMeasureSL2R`), and the orbit map `g ↦ g • i` pushes it
forward to the hyperbolic area (`Matrix.SpecialLinearGroup.volume_preimage_smul_I`). -/
instance instMeasureSpaceSL2R : MeasureSpace SL(2, ℝ) where
  volume := (volume.prod stabilizerIHaar).map toSL2RMulHomeomorph

/-- The Haar measure of `SL(2, ℝ)` is the push-forward of the product measure on `ℍ × K`. -/
theorem volume_sl2r_eq :
    (volume : Measure SL(2, ℝ)) = (volume.prod stabilizerIHaar).map toSL2RMulHomeomorph :=
  rfl

/-- The Haar measure of a set is the product measure of its preimage in `ℍ × K`. -/
theorem volume_sl2r_apply (s : Set SL(2, ℝ)) :
    volume s = volume.prod stabilizerIHaar (toSL2RMulHomeomorph ⁻¹' s) := by
  rw [volume_sl2r_eq, ← toSL2RMulHomeomorph.toMeasurableEquiv_coe, MeasurableEquiv.map_apply]

/-- **The orbit map `g ↦ g • i` is measure preserving.** The Haar measure of the preimage in
`SL(2, ℝ)` of a set `E ⊆ ℍ` is the hyperbolic area of `E`. -/
theorem volume_preimage_smul_I (E : Set ℍ) :
    volume ((· • I) ⁻¹' E : Set SL(2, ℝ)) = volume E := by
  have : toSL2RMulHomeomorph ⁻¹' ((· • I) ⁻¹' E : Set SL(2, ℝ)) = E ×ˢ univ := by
    ext p
    simp only [mem_preimage, toSL2RMulHomeomorph_apply, toSL2R_mul_smul_I, mem_prod, mem_univ,
      and_true]
  rw [volume_sl2r_apply, this, prod_prod, measure_univ, mul_one]

/-- The Haar measure of `SL(2, ℝ)` in the form of the general construction. -/
private theorem volume_sl2r_eq_map_mul :
    (volume : Measure SL(2, ℝ)) =
      (volume.prod stabilizerIHaar).map fun p ↦ toSL2R p.1 * p.2 := by
  rw [volume_sl2r_eq, funext toSL2RMulHomeomorph_apply]

/-- The orbit map `g ↦ g • i` is measure preserving from the Haar measure of `SL(2, ℝ)` to the
hyperbolic area of `ℍ`. -/
theorem measurePreserving_smul_I :
    MeasurePreserving (fun g : SL(2, ℝ) ↦ g • I) volume volume := by
  have hm : Measurable fun g : SL(2, ℝ) ↦ g • I := (continuous_id.smul continuous_const).measurable
  refine ⟨hm, ?_⟩
  rw [volume_sl2r_eq_map_mul]
  exact map_smul_const_map_prod_stabilizer hm continuous_toSL2R.measurable toSL2R_smul_I volume
    stabilizerIHaar

/-- The measure on `SL(2, ℝ)` is a left Haar measure, by the general construction of a Haar measure
from an invariant measure on a homogeneous space with compact stabilizers. -/
instance instIsHaarMeasureSL2R : (volume : Measure SL(2, ℝ)).IsHaarMeasure := by
  rw [volume_sl2r_eq_map_mul]
  exact isHaarMeasure_map_prod_stabilizer (ProperSMul.isProperMap_smul_const I)
    continuous_toSL2R.measurable toSL2R_smul_I volume stabilizerIHaar

end Matrix.SpecialLinearGroup
