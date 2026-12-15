/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Shear
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Additive Haar measure under shears and reflections of a product

On a product `E × F` of finite-dimensional real normed spaces, every additive Haar measure is
invariant under the shear `(x, y) ↦ (x + f y, y)` along a continuous linear map `f : F →L[ℝ] E`
(`MeasureTheory.Measure.addHaar_image_shearEquiv`) and under the reflection `(x, y) ↦ (x, -y)` of
the second factor (`MeasureTheory.Measure.addHaar_image_prodMap_id_neg`). Both are continuous
linear automorphisms of determinant `±1`, so they preserve the measure of every set, measurable
or not (`MeasureTheory.Measure.addHaar_image_continuousLinearEquiv`).
-/

public section

open Set

namespace MeasureTheory.Measure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure (E × F)) [μ.IsAddHaarMeasure]

/-- The shear `(x, y) ↦ (x + f y, y)` of `E × F` preserves the measure of every set. -/
theorem addHaar_image_shearEquiv (f : F →L[ℝ] E) (X : Set (E × F)) :
    μ (f.shearEquiv '' X) = μ X := by
  rw [addHaar_image_continuousLinearEquiv, ContinuousLinearMap.det_shearEquiv, abs_one,
    ENNReal.ofReal_one, one_mul]

/-- The reflection `(x, y) ↦ (x, -y)` of the second factor of `E × F` preserves the measure of
every set. -/
theorem addHaar_image_prodMap_id_neg (X : Set (E × F)) :
    μ (Prod.map id Neg.neg '' X) = μ X := by
  let R : (E × F) ≃L[ℝ] (E × F) :=
    (ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hR : (R : (E × F) →ₗ[ℝ] (E × F)) =
      LinearMap.prodMap LinearMap.id ((-1 : ℝ) • LinearMap.id) :=
    LinearMap.ext fun _ ↦ by simp [R]
  have himage : Prod.map id Neg.neg '' X = R '' X :=
    image_congr fun _ _ ↦ by simp [R, Prod.map_apply']
  rw [himage, addHaar_image_continuousLinearEquiv, hR, LinearMap.det_prodMap, LinearMap.det_smul,
    LinearMap.det_id, LinearMap.det_id]
  simp

end MeasureTheory.Measure
