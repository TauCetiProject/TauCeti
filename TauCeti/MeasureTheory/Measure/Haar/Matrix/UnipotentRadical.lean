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
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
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

* `MeasureTheory.Measure.isHaarMeasure_map_symm_of_forall_mul`,
  `MeasureTheory.Measure.mulEquivHaarChar_eq_distribHaarChar_of_forall_mul`: if left translations of
  a group are affine with linear part of determinant `1` in a coordinate with values in a vector
  space, then the image of an additive Haar measure is a Haar measure, and the Haar factor of an
  automorphism that is linear in this coordinate is that of its determinant.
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

/-- **Haar measure in a coordinate in which translations are affine.** Let `e : Γ → V` be a
homeomorphism from a topological group to a finite-dimensional vector space over a locally compact
second countable field. Suppose that `e (u v) = T_u (e v) + e u` for linear maps `T_u` of
determinant `1`. Then additive Haar measure on `V` is a Haar measure on `Γ`. -/
theorem isHaarMeasure_map_symm_of_forall_mul {F V Γ : Type*} [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F] [SecondCountableTopology F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (e : Γ ≃ₜ V) (T : Γ → V →ₗ[F] V) (hT : ∀ u, (T u).det = 1)
    (he : ∀ u v, e (u * v) = T u (e v) + e u) (μ : Measure V) [μ.IsAddHaarMeasure] :
    (μ.map e.symm).IsHaarMeasure := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  have : (μ.map e.symm).IsMulLeftInvariant := by
    refine (forall_measure_preimage_mul_iff _).1 fun u s hs ↦ ?_
    let S := LinearMap.equivOfIsUnitDet (f := T u) (hT u ▸ isUnit_one)
    have hS : (S : V →ₗ[F] V) = T u := LinearMap.coe_equivOfIsUnitDet _
    have hSμ : MeasurePreserving S μ μ := S.measurePreserving_addHaar_of_det_sq_eq_one μ <| by
      rw [show S.det = 1 from Units.ext (by rw [LinearEquiv.coe_det, hS, hT, Units.val_one]),
        one_pow]
    have hpre : e.symm ⁻¹' ((u * ·) ⁻¹' s) = S ⁻¹' ((· + e u) ⁻¹' (e.symm ⁻¹' s)) := by
      ext X
      have h : e.symm (S X + e u) = u * e.symm X := by
        rw [e.symm_apply_eq, he, Homeomorph.apply_symm_apply]
        exact congrArg (· + e u) (LinearMap.congr_fun hS X)
      simp only [Set.mem_preimage, h]
    rw [e.symm.measurableEmbedding.map_apply, e.symm.measurableEmbedding.map_apply, hpre,
      hSμ.measure_preimage
        ((measurable_add_const _) (e.symm.continuous.measurable hs)).nullMeasurableSet,
      measure_preimage_add_right]
  have : (μ.map e.symm).IsOpenPosMeasure :=
    e.symm.continuous.isOpenPosMeasure_map e.symm.surjective
  have : IsFiniteMeasureOnCompacts (μ.map e.symm) :=
    Measure.IsFiniteMeasureOnCompacts.map μ e.symm
  exact {}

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

/-- **The Haar factor of an automorphism that is linear in a coordinate.** Let `e : Γ → V` be a
homeomorphism from a topological group to a finite-dimensional vector space over a locally compact
second countable field. Suppose that `e (u v) = T_u (e v) + e u` for linear maps `T_u` of
determinant `1`. If an automorphism `φ` of `Γ` is a linear map `f` in this coordinate, then its Haar
factor is that of the determinant of `f`. -/
theorem mulEquivHaarChar_eq_distribHaarChar_of_forall_mul {F V Γ : Type*} [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F] [SecondCountableTopology F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [LocallyCompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (e : Γ ≃ₜ V) (T : Γ → V →ₗ[F] V) (hT : ∀ u, (T u).det = 1)
    (he : ∀ u v, e (u * v) = T u (e v) + e u) {φ : Γ ≃ₜ* Γ} {f : V →ₗ[F] V} {a : Fˣ}
    (ha : f.det = a) (hf : ∀ u, e (φ u) = f (e u)) :
    mulEquivHaarChar φ = distribHaarChar F a := by
  let _ : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  have : LocallyCompactSpace V := e.symm.isClosedEmbedding.locallyCompactSpace
  let S := LinearMap.equivOfIsUnitDet (f := f) (ha ▸ a.isUnit)
  have hS' : (S : V →ₗ[F] V) = f := LinearMap.coe_equivOfIsUnitDet _
  have hS : S.det = a := Units.ext <| by rw [LinearEquiv.coe_det, hS', ha]
  let ν : Measure V := addHaar
  let μ : Measure Γ := ν.map e.symm
  have : μ.IsHaarMeasure := isHaarMeasure_map_symm_of_forall_mul e T hT he ν
  have : μ.Regular := Regular.map e.symm
  have h_semi : φ ∘ e.symm = e.symm ∘ S := funext fun X ↦ by
    rw [Function.comp_apply, Function.comp_apply, Homeomorph.eq_symm_apply, hf,
      Homeomorph.apply_symm_apply, ← hS', LinearEquiv.coe_toLinearMap]
  have h_map : distribHaarChar F a • μ.map φ = μ := by
    have hSm : Measurable S := (IsModuleTopology.continuous_of_linearMap S.toLinearMap).measurable
    have hφ : Measurable φ := φ.continuous_toFun.measurable
    have hm : Measurable e.symm := e.symm.continuous.measurable
    rw [map_map hφ hm, h_semi, ← map_map hm hSm, S.map_addHaar_eq_smul, hS, map_inv,
      Measure.map_smul _ hm.aemeasurable,
      smul_inv_smul₀ (distribHaarChar_pos (G := Fˣ)).ne']
  have : (μ.map φ).IsHaarMeasure := φ.isHaarMeasure_map μ
  have : (μ.map φ).Regular := Regular.map φ.toHomeomorph
  calc mulEquivHaarChar φ
    _ = haarScalarFactor (distribHaarChar F a • μ.map φ) (μ.map φ) := by
      rw [mulEquivHaarChar_eq μ]
      simp only [h_map]
    _ = distribHaarChar F a := by
      rw [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one]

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
