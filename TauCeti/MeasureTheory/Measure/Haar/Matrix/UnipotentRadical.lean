/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism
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
* `MeasureTheory.Measure.modularCharacter_unitriangularSubgroup_eq_one`: `N` is unimodular.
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
  let _ : MeasurableSpace (strictBlockTriangularSubmodule F b) := borel _
  have : BorelSpace (strictBlockTriangularSubmodule F b) := ⟨rfl⟩
  let e := unitriangularHomeomorph F b
  set φ := (unitriangularSubgroup b F).normalizerConj
    (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b) p)
  let T := LinearMap.equivOfIsUnitDet (f := blockRadicalAd F b p)
    (val_blockRadicalAdDet_apply p ▸ (blockRadicalAdDet F b p).isUnit)
  have hT' : (T : _ →ₗ[F] _) = blockRadicalAd F b p := LinearMap.coe_equivOfIsUnitDet _
  have hT : T.det = blockRadicalAdDet F b p := Units.ext <| by
    rw [LinearEquiv.coe_det, hT', val_blockRadicalAdDet_apply]
  let ν : Measure (strictBlockTriangularSubmodule F b) := addHaar
  let μ : Measure (unitriangularSubgroup b F) := ν.map e.symm
  have : μ.IsHaarMeasure := isHaarMeasure_map_unitriangularHomeomorph_symm ν
  have h_semi : φ ∘ e.symm = e.symm ∘ T := funext fun X ↦ by
    rw [Function.comp_apply, Function.comp_apply, Homeomorph.eq_symm_apply]
    exact (unitriangularHomeomorph_normalizerConj p (e.symm X)).trans
      (by rw [Homeomorph.apply_symm_apply, ← hT', LinearEquiv.coe_toLinearMap])
  have h_map : distribHaarChar F (blockRadicalAdDet F b p) • μ.map φ = μ := by
    have hTm : Measurable T := (IsModuleTopology.continuous_of_linearMap T.toLinearMap).measurable
    have hφ : Measurable φ := φ.continuous_toFun.measurable
    have he : Measurable e.symm := e.symm.continuous.measurable
    rw [map_map hφ he, h_semi, ← map_map he hTm, T.map_addHaar_eq_smul, hT, map_inv,
      Measure.map_smul _ he.aemeasurable,
      smul_inv_smul₀ (distribHaarChar_pos (G := Fˣ)).ne']
  have : SecondCountableTopology (strictBlockTriangularSubmodule F b) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (unitriangularSubgroup b F) := e.secondCountableTopology
  have : (μ.map φ).IsHaarMeasure := φ.isHaarMeasure_map μ
  calc mulEquivHaarChar φ
    _ = haarScalarFactor (distribHaarChar F (blockRadicalAdDet F b p) • μ.map φ) (μ.map φ) := by
      rw [mulEquivHaarChar_eq μ]
      simp only [h_map]
    _ = distribHaarChar F (blockRadicalAdDet F b p) := by
      rw [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one]

/-- **The unipotent radical of a standard parabolic subgroup of `GL_n` is unimodular**, over a
locally compact second countable field. -/
theorem modularCharacter_unitriangularSubgroup_eq_one {m α : Type*} [Fintype m]
    [DecidableEq m] [LinearOrder α] {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [LocallyCompactSpace F] [SecondCountableTopology F] (b : m → α) :
    (modularCharacter : unitriangularSubgroup b F →* ℝ≥0) = 1 := by
  let _ : MeasurableSpace (unitriangularSubgroup b F) := borel _
  have : BorelSpace (unitriangularSubgroup b F) := ⟨rfl⟩
  ext u : 1
  have h : TauCeti.ContinuousAut.conj u = (unitriangularSubgroup b F).normalizerConj
      (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
        (Subgroup.inclusion (unitriangularSubgroup_le_blockTriangularGroup b) u)) := by
    ext v : 2
    simp
  rw [← mulEquivHaarChar_conj, h, mulEquivHaarChar_normalizerConj_unitriangularSubgroup,
    blockRadicalAdDet_eq_one_of_mem_unitriangularSubgroup _ u.property, map_one, one_apply]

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
