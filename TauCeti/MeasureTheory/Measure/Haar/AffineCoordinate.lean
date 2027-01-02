/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv

/-!
# Haar measure in a coordinate in which translations are affine

Let `Γ` be a topological group with a homeomorphism `e : Γ → V` to a finite-dimensional vector space
over a locally compact second countable field, and suppose that left translation by `u` is the
affine map `X ↦ T_u X + e u` in this coordinate, for a linear map `T_u` of determinant `1`. Then
additive Haar measure on `V` is a Haar measure on `Γ`. An automorphism of `Γ` that is a linear map
`f` in this coordinate scales it by the module of `det f`, the factor by which multiplication by
this element scales additive Haar measure on the field.

The main example is a group of unipotent matrices, with the coordinate `u ↦ u - 1`.

## Main results

* `MeasureTheory.Measure.isHaarMeasure_map_symm_of_forall_mul`: the image of an additive Haar
  measure on `V` is a Haar measure on `Γ`.
* `MeasureTheory.Measure.mulEquivHaarChar_eq_distribHaarChar_of_forall_mul`: the Haar factor of an
  automorphism that is linear in the coordinate is that of its determinant.
-/

public section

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

end MeasureTheory.Measure
