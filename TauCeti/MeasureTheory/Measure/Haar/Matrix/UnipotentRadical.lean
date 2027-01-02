/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Haar.AffineCoordinate
import TauCeti.Topology.Instances.Matrix

/-!
# Haar measure on the unipotent radical of a standard parabolic subgroup of `GL_n`

Let `F` be a locally compact second countable field, let `N` be the group of block upper
unitriangular matrices over `F` for a ranking `b` of the indices, and let `𝔫` be the space of
strictly block upper triangular matrices. The homeomorphism `X ↦ 1 + X` from `𝔫` to `N` carries
additive Haar measure to Haar measure. Indeed, in the coordinate `u - 1`, left translation by `u`
is the affine map `X ↦ u X + (u - 1)`, whose linear part has determinant `1`. Conjugation by a
block upper triangular `p` is the linear map `Ad(p)` in this coordinate, so it multiplies Haar
measure by the module of `det(Ad(p) | 𝔫)`, the factor by which multiplication by this element of `F`
scales additive Haar measure on `F`. The module of `a` is `|a|` over `ℝ` and over nonarchimedean
local fields, for the normalized absolute value, and `|a|²` over `ℂ`.

## Main results

* `MeasureTheory.Measure.isHaarMeasure_map_unitriangularHomeomorph_symm`: the image of an additive
  Haar measure on `𝔫` is a Haar measure on `N`.
* `MeasureTheory.Measure.mulEquivHaarChar_normalizerConj_unitriangularSubgroup`: the factor by
  which conjugation by a block upper triangular matrix scales the Haar measure of `N`.
* `MeasureTheory.Measure.isHaarMeasure_map_blockUnipotentHomeomorph`: for two blocks and any
  commutative topological ring, the image of an additive Haar measure on the rectangular matrices
  `X` under `X ↦ [[1, X], [0, 1]]` is a Haar measure on `N`.
-/

public section

open Matrix TauCeti
open scoped NNReal

namespace MeasureTheory.Measure

/-- **Haar measure on the unipotent radical.** Over a locally compact second countable field,
additive Haar measure on the strictly block upper triangular matrices is a Haar measure on the block
upper unitriangular group, under `X ↦ 1 + X`. -/
theorem isHaarMeasure_map_unitriangularHomeomorph_symm {m α : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [LocallyCompactSpace F] [SecondCountableTopology F] {b : m → α}
    [MeasurableSpace (unitriangularSubgroup b F)] [BorelSpace (unitriangularSubgroup b F)]
    [MeasurableSpace (strictBlockTriangularSubmodule F b)]
    [BorelSpace (strictBlockTriangularSubmodule F b)]
    (μ : Measure (strictBlockTriangularSubmodule F b)) [μ.IsAddHaarMeasure] :
    (μ.map (unitriangularHomeomorph F b).symm).IsHaarMeasure :=
  isHaarMeasure_map_symm_of_forall_mul (unitriangularHomeomorph F b) _
    (fun u ↦ BlockUnitriangular.det_strictMulLeftRight_eq_one
      ((mem_unitriangularSubgroup b).1 u.property) blockUnitriangular_one)
    unitriangularHomeomorph_mul μ

/-- **Conjugation by a parabolic subgroup scales the Haar measure of its unipotent radical** by the
module of the determinant of the adjoint action on the Lie algebra: for block upper triangular `p`,
the automorphism `u ↦ p u p⁻¹` of the block upper unitriangular group has Haar factor
`distribHaarChar F (det(Ad(p) | 𝔫))`. This is `|det(Ad(p) | 𝔫)|` over `ℝ` and over nonarchimedean
local fields, and its square over `ℂ`. Over a nonarchimedean local field
`TauCeti.conjModulus_unitriangularSubgroup` computes the same factor, without measures, as the
rational number given by indices of compact open subgroups. -/
theorem mulEquivHaarChar_normalizerConj_unitriangularSubgroup {m α : Type*} [Fintype m]
    [DecidableEq m] [LinearOrder α] {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [LocallyCompactSpace F] [SecondCountableTopology F] {b : m → α}
    [MeasurableSpace (unitriangularSubgroup b F)] [BorelSpace (unitriangularSubgroup b F)]
    (p : blockTriangularGroup F b) :
    mulEquivHaarChar ((unitriangularSubgroup b F).normalizerConj
      (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b) p)) =
      distribHaarChar F (blockRadicalAdDet F b p) := by
  exact mulEquivHaarChar_eq_distribHaarChar_of_forall_mul (unitriangularHomeomorph F b) _
    (fun u ↦ BlockUnitriangular.det_strictMulLeftRight_eq_one
      ((mem_unitriangularSubgroup b).1 u.property) blockUnitriangular_one)
    unitriangularHomeomorph_mul (val_blockRadicalAdDet_apply p).symm
    (unitriangularHomeomorph_normalizerConj p)

/-- **Haar measure on the unipotent radical of a maximal parabolic subgroup.** Over a commutative
topological ring, the image of an additive Haar measure on the matrices `X` under
`X ↦ [[1, X], [0, 1]]` is a Haar measure on the block upper unitriangular group for two blocks. -/
theorem isHaarMeasure_map_blockUnipotentHomeomorph {m : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (p : m → Prop) [DecidablePred p]
    [MeasurableSpace (Matrix {i // p i} {i // ¬ p i} R)]
    [BorelSpace (Matrix {i // p i} {i // ¬ p i} R)]
    [MeasurableSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) R)]
    [BorelSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) R)]
    (μ : Measure (Matrix {i // p i} {i // ¬ p i} R)) [μ.IsAddHaarMeasure] :
    (μ.map (blockUnipotentHomeomorph R p)).IsHaarMeasure :=
  -- `Multiplicative M` is `M` with the same topology and measurable sets, and `μ` is read as a
  -- measure on it
  let e : Multiplicative (Matrix {i // p i} {i // ¬ p i} R) ≃ₜ*
      unitriangularSubgroup (fun i ↦ decide (¬ p i)) R :=
    { blockUnipotentHomeomorph R p with map_mul' := blockUnipotentHomeomorph_add p }
  let ν : Measure (Multiplicative (Matrix {i // p i} {i // ¬ p i} R)) := μ
  have : ν.IsHaarMeasure := instIsHaarMeasureMultiplicative μ
  e.isHaarMeasure_map ν

end MeasureTheory.Measure
