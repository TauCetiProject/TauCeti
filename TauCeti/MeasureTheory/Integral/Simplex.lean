/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Integration over a segment and its endpoints

A one-dimensional simplex `[v₀, v₁]` is a segment, and its facets are its endpoints.

## Main results

* `Affine.Simplex.closedInterior_eq_image_add_smul_sub`: a segment is the image of `[0, 1]` under
  `t ↦ v₀ + t • (v₁ - v₀)`.
* `Affine.Simplex.setIntegral_closedInterior_eq_dist_smul_intervalIntegral`: integration over a
  segment in a one-dimensional space along that parametrization.
* `Affine.Simplex.setIntegral_closedInterior_faceOpposite_euclideanHausdorffMeasure_zero`: the
  integral over a facet of a segment against `μHE[0]` is the value at the endpoint.
-/

public section

open MeasureTheory Module Set TauCeti

namespace Affine.Simplex

/-- A one-dimensional simplex `[v₀, v₁]` in a real vector space is the image of `[0, 1]` under
the parametrization `t ↦ v₀ + t • (v₁ - v₀)`. -/
theorem closedInterior_eq_image_add_smul_sub {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Simplex ℝ F 1) :
    K.closedInterior = (fun t : ℝ ↦ K.points 0 + t • (K.points 1 - K.points 0)) '' Icc 0 1 := by
  rw [K.closedInterior_eq_affineSegment, affineSegment]
  congr 1 with t
  rw [AffineMap.lineMap_apply_module', add_comm]

/-- On a one-dimensional simplex `[v₀, v₁]` spanning a one-dimensional space, the integral
against volume is the length `dist v₀ v₁` times the integral over `[0, 1]` along the
parametrization `t ↦ v₀ + t • (v₁ - v₀)`. -/
theorem setIntegral_closedInterior_eq_dist_smul_intervalIntegral {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Simplex ℝ F 1)
    (hF : finrank ℝ F = 1) (g : F → E) :
    ∫ x in K.closedInterior, g x =
      dist (K.points 0) (K.points 1) •
        ∫ t in (0 : ℝ)..1, g (K.points 0 + t • (K.points 1 - K.points 0)) := by
  set v := K.points 1 - K.points 0
  have hvd : ‖v‖ = dist (K.points 0) (K.points 1) := (dist_eq_norm' _ _).symm
  have hv : v ≠ 0 := norm_pos_iff.1 (hvd ▸ dist_pos.2 (K.independent.injective.ne zero_ne_one))
  set f : ℝ → F := fun t ↦ K.points 0 + t • v
  have hf_def : f = (· + K.points 0) ∘ (· • v) := by
    ext t
    simp only [f, Function.comp_apply, add_comm]
  have hf : Topology.IsClosedEmbedding f := hf_def ▸
    (Homeomorph.addRight (K.points 0)).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
  -- The segment is the image of `[0, 1]` under `f`, which carries `‖v‖` times Lebesgue measure to
  -- the volume of `F`.
  have hvol : (volume : Measure F) = ‖v‖ₑ • volume.map f := by
    rw [← (measurePreserving_add_right volume (K.points 0)).map_eq,
      volume_eq_of_finrank_eq_one hF hv, Measure.map_smul, Measure.map_map (measurable_add_const _)
      (by fun_prop : Measurable fun t : ℝ ↦ t • v), ← hf_def]
    exact (measurable_add_const _).aemeasurable
  rw [K.closedInterior_eq_image_add_smul_sub, hvol, Measure.restrict_smul, integral_smul_measure,
    hf.measurableEmbedding.setIntegral_map, hf.injective.preimage_image,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, toReal_eNorm, hvd]

/-- The facet of a segment opposite `vᵢ` is the other endpoint, and the integral over it against the
zero-dimensional Hausdorff measure, which is counting measure, is the value there. -/
theorem setIntegral_closedInterior_faceOpposite_euclideanHausdorffMeasure_zero
    {V P E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : Simplex ℝ P 1) (i : Fin 2) (g : P → E) :
    ∫ x in (K.faceOpposite i).closedInterior, g x ∂μHE[0] = g (K.points i.rev) := by
  rw [closedInterior_eq_singleton, faceOpposite_point_eq_point_rev,
    Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count]
  simp

end Affine.Simplex
