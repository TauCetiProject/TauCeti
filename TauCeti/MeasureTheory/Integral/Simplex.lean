/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Combination
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Integration over a segment

## Main results

* `Affine.Simplex.setIntegral_closedInterior_eq_dist_smul_intervalIntegral`: integration over a
  segment in a one-dimensional space along `t ↦ v₀ + t • (v₁ - v₀)`.
-/

public section

open MeasureTheory Module Set TauCeti

namespace Affine.Simplex

/-- The Lebesgue measure of a segment in a one-dimensional Euclidean space is its length. -/
theorem volume_real_closedInterior_eq_dist {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (K : Simplex ℝ F 1) (hF : finrank ℝ F = 1) :
    MeasureTheory.volume.real K.closedInterior = dist (K.points 0) (K.points 1) := by
  rw [← volume_eq_volume_real_closedInterior hF, volume_eq_dist]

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
  have hf : Topology.IsClosedEmbedding f := isClosedEmbedding_add_smul_left (K.points 0) hv
  -- The segment is the image of `[0, 1]` under `f`, which carries `‖v‖` times Lebesgue measure to
  -- the volume of `F`.
  have hvol : (MeasureTheory.volume : Measure F) = ‖v‖ₑ • MeasureTheory.volume.map f := by
    rw [← (measurePreserving_add_left MeasureTheory.volume (K.points 0)).map_eq,
      volume_eq_of_finrank_eq_one hF hv, Measure.map_smul, Measure.map_map (measurable_const_add _)
      (by fun_prop : Measurable fun t : ℝ ↦ t • v)]
    · rfl
    · exact (measurable_const_add (K.points 0)).aemeasurable
  have hseg : K.closedInterior = f '' Icc 0 1 := K.closedInterior_eq_image_add_smul_sub
  rw [hseg, hvol, intervalIntegral.integral_of_le zero_le_one]
  simp only [Measure.restrict_smul, integral_smul_measure, hf.measurableEmbedding.setIntegral_map,
    hf.injective.preimage_image, integral_Icc_eq_integral_Ioc, toReal_eNorm, hvd]
  rfl

end Affine.Simplex
