/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating matrix coefficients of linear isometries

For a family of linear isometries and a bounded operator, an integrable scalar weight
gives a jointly continuous integral in the two input vectors. Only the scalar
coefficients need to be measurable. In particular, this allows one to extend an
integral identity from a dense subspace without integrating an operator-valued map.
-/

open MeasureTheory Filter
open scoped InnerProductSpace Topology

variable {𝕜 H E : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The matrix coefficient of a bounded operator along an isometry is bounded
independently of the isometry. -/
public theorem LinearIsometry.norm_inner_map_le (U : H →ₗᵢ[𝕜] E) (Y : E →L[𝕜] E) (a b : H) :
    ‖⟪U a, Y (U b)⟫_𝕜‖ ≤ ‖a‖ * (‖Y‖ * ‖b‖) := by
  apply (norm_inner_le_norm _ _).trans
  rw [U.norm_map]
  exact mul_le_mul_of_nonneg_left (by simpa using Y.le_opNorm (U b)) (norm_nonneg _)

/-- Multiplying measurable matrix coefficients by an integrable weight gives an
integrable function for every pair of input vectors. Its integral is jointly continuous
in the two vectors. -/
public theorem MeasureTheory.Integrable.integrable_and_continuous_integral_inner_map
    {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {k : ι → 𝕜} (hk : Integrable k μ)
    (U : ι → H →ₗᵢ[𝕜] E) (Y : E →L[𝕜] E)
    (hm : ∀ a b, AEStronglyMeasurable (fun t => ⟪U t a, Y (U t b)⟫_𝕜) μ) :
    (∀ a b, Integrable (fun t => k t * ⟪U t a, Y (U t b)⟫_𝕜) μ) ∧
      Continuous (fun p : H × H => ∫ t, k t * ⟪U t p.1, Y (U t p.2)⟫_𝕜 ∂μ) := by
  have hi (a b : H) := hk.mul_bdd (hm a b)
    (Eventually.of_forall fun t => (U t).norm_inner_map_le Y a b)
  refine ⟨hi, continuous_iff_continuousAt.mpr fun p => ?_⟩
  let C (x : H × H) := ‖x.1‖ * (‖Y‖ * ‖x.2‖)
  refine continuousAt_of_dominated (bound := fun t => ‖k t‖ * (C p + 1))
    (Eventually.of_forall fun x => (hi x.1 x.2).aestronglyMeasurable) ?_ (hk.norm.mul_const _) ?_
  · have cc : Continuous C := by unfold C; fun_prop
    filter_upwards [cc.continuousAt.eventually (gt_mem_nhds (lt_add_one (C p)))] with x hx
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (((U t).norm_inner_map_le Y x.1 x.2).trans hx.le) (norm_nonneg _)
  · exact Eventually.of_forall fun t => by fun_prop
