/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Analysis.Normed.Operator.Bilinear.Flip

/-!
# The `Lᵖ` seminorm of the antisymmetrization of a field of bilinear maps

For a function `T` whose values are continuous bilinear maps, the antisymmetrization
`x ↦ T x - (T x).flip` has `Lᵖ` seminorm at most `2 * ‖T‖_{Lᵖ}`, for every exponent `p`
(`ContinuousLinearMap.eLpNorm_sub_flip_le`). This is the integrated form of
`ContinuousLinearMap.norm_sub_flip_le`. For `T` the derivative of a one-form, it bounds the exterior
derivative in `Lᵖ`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearMap

variable {α 𝕜 𝕜₂ E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

/-- Antisymmetrization at most doubles the `Lᵖ` seminorm of a function with values in the continuous
bilinear maps (or in the maps semilinear in both arguments). No measurability is needed, since the
seminorm of a function that is not almost everywhere strongly measurable is infinite. -/
theorem eLpNorm_sub_flip_le (T : α → E →SL[σ] E →SL[σ] F) (p : ℝ≥0∞) :
    eLpNorm (fun x => T x - (T x).flip) p μ ≤ 2 * eLpNorm T p μ := by
  by_cases hT : AEStronglyMeasurable T μ
  · have hflip : AEStronglyMeasurable (fun x => (T x).flip) μ :=
      (flipₗᵢ' E E F σ σ).continuous.comp_aestronglyMeasurable hT
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := 2) (hT.sub hflip) (.of_forall fun x => ?_) p
    simpa only [Pi.sub_apply, ← ofReal_norm, ← ENNReal.ofReal_ofNat, ENNReal.coe_ofNat,
      ← ENNReal.ofReal_mul zero_le_two] using ENNReal.ofReal_le_ofReal (T x).norm_sub_flip_le
  · rw [eLpNorm_of_not_aestronglyMeasurable hT, ENNReal.mul_top two_ne_zero]
    exact le_top

end ContinuousLinearMap
