/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv

/-!
# Haar measure on the unipotent radical of a standard parabolic subgroup of `GL_n`

Let `F` be a locally compact second countable field, let `N` be the group of block upper
unitriangular matrices over `F` for a ranking `b` of the indices, and let `𝔫` be the space of
strictly block upper triangular matrices. The homeomorphism `X ↦ 1 + X` from `𝔫` to `N` carries
additive Haar measure to Haar measure. Indeed, in the coordinate `u - 1`, left translation by `u`
is the affine map `X ↦ u X + (u - 1)`, whose linear part has determinant `1`.

## Main results

* `MeasureTheory.Measure.isHaarMeasure_map_unitriangularHomeomorph_symm`: the image of an additive
  Haar measure on `𝔫` is a Haar measure on `N`.
* `MeasureTheory.Measure.isHaarMeasure_map_blockUnipotentHomeomorph`: for two blocks and any
  commutative topological ring, the image of an additive Haar measure on the rectangular matrices
  `X` under `X ↦ [[1, X], [0, 1]]` is a Haar measure on `N`.
-/

public section

open Matrix TauCeti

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
    (μ.map (unitriangularHomeomorph F b).symm).IsHaarMeasure := by
  let e := unitriangularHomeomorph F b
  have : (μ.map e.symm).IsMulLeftInvariant := by
    refine (forall_measure_preimage_mul_iff _).1 fun u s hs ↦ ?_
    have hu := (mem_unitriangularSubgroup b).1 u.property
    let f := hu.blockTriangular.strictMulLeftRight (blockTriangular_one (R := F))
    have hf : f.det = 1 :=
      BlockUnitriangular.det_strictMulLeftRight_eq_one hu blockUnitriangular_one
    let T := LinearMap.equivOfIsUnitDet (f := f) (hf ▸ isUnit_one)
    have hT : (T : _ →ₗ[F] _) = f := LinearMap.coe_equivOfIsUnitDet _
    have hTμ : MeasurePreserving T μ μ :=
      T.measurePreserving_addHaar_of_det_sq_eq_one μ <| by
        rw [show T.det = 1 from Units.ext (by rw [LinearEquiv.coe_det, hT, hf, Units.val_one]),
          one_pow]
    have hpre : e.symm ⁻¹' ((u * ·) ⁻¹' s) = T ⁻¹' ((· + e u) ⁻¹' (e.symm ⁻¹' s)) := by
      ext X
      have h : e.symm (T X + e u) = u * e.symm X := by
        rw [e.symm_apply_eq, unitriangularHomeomorph_mul, Homeomorph.apply_symm_apply]
        exact congrArg (· + e u) (LinearMap.congr_fun hT X)
      simp only [Set.mem_preimage, h]
    rw [e.symm.measurableEmbedding.map_apply, e.symm.measurableEmbedding.map_apply, hpre,
      hTμ.measure_preimage
        ((measurable_add_const _) (e.symm.continuous.measurable hs)).nullMeasurableSet,
      measure_preimage_add_right]
  have : (μ.map e.symm).IsOpenPosMeasure :=
    e.symm.continuous.isOpenPosMeasure_map e.symm.surjective
  have : IsFiniteMeasureOnCompacts (μ.map e.symm) :=
    Measure.IsFiniteMeasureOnCompacts.map μ e.symm
  exact {}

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
