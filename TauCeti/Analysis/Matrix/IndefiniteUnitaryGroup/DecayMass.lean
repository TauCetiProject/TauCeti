/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall

/-!
# Weighted decay mass on unitary matrix groups

A power-decaying kernel can absorb a polynomial weight as long as its remaining decay exponent
beats the growth of operator-norm balls. The resulting Bochner mass is bounded by the volume of
the unit ball about the identity times the covering constant of
`Matrix.unitaryGroupOf.integrable_and_integral_norm_mul_rpow_neg_le`. This is useful when the
weight bounds the error of a translated test against a decaying kernel.

## Provenance

* The weight absorption follows the step `integrand_le` in the proof of
  `New.Exchange.norm_le_half_of_le_firstMinimum`, and the one-place mass the factor bound in
  `New.Exchange.integral_typeKernelMajorant_le`, both in
  `grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC). The Haar normalization is left explicit.
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #50924](https://github.com/TauCetiProject/TauCeti/pull/50924).
-/

public section

open MeasureTheory Module
open scoped Matrix.Norms.L2Operator NNReal

namespace Matrix.unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n 𝕜}
variable {S : Type*} [Group S] [MeasurableSpace S] [MeasurableMul S]

/-- A kernel bounded by `C * ‖y * j s‖ ^ (-a)` has an integrable absolute moment with weight
`‖y * j s‖ ^ k` provided `a - k` exceeds twice the real dimension of the matrices. The moment
bound is uniform in the translating matrix `y`; only the translated norm needs to be measurable. -/
theorem integrable_and_integral_rpow_mul_norm_le_of_decay {E : Type*} [SeminormedAddCommGroup E]
    (μ : Measure S) [μ.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    (hj : AEMeasurable (fun s ↦ ‖((y * j s : unitaryGroupOf J) : GL n 𝕜).val‖) μ)
    (hμ : μ {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    {f : S → E} (hf : AEStronglyMeasurable f μ) (C : ℝ≥0) {a k : ℝ}
    (hak : 2 * finrank ℝ (Matrix n n 𝕜) < a - k)
    (hdecay : ∀ᵐ s ∂μ, ‖f s‖ ≤ (C : ℝ) *
      ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-a)) :
    Integrable (fun s ↦
        ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ k * ‖f s‖) μ ∧
      ∫ s, ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ k * ‖f s‖ ∂μ ≤
        (C : ℝ) * (3 ^ finrank ℝ (Matrix n n 𝕜) * (a - k) /
          (a - k - 2 * finrank ℝ (Matrix n n 𝕜))) *
          μ.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  let r (s : S) := ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖
  have hbound : (fun s ↦ r s ^ k * ‖f s‖) ≤ᵐ[μ] fun s ↦ (C : ℝ) * r s ^ (-(a - k)) := by
    filter_upwards [hdecay] with s hs
    calc
      _ ≤ r s ^ k * ((C : ℝ) * r s ^ (-a)) :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add' (norm_nonneg _) (by linarith : k + -a ≠ 0)]
        congr 2
        ring
  obtain ⟨hint₀, hle⟩ := integrable_and_integral_norm_mul_rpow_neg_le μ hJ j y hj hμ hak
  have hmajor := hint₀.const_mul (C : ℝ)
  have hint : Integrable (fun s ↦ r s ^ k * ‖f s‖) μ := by
    refine hmajor.mono' ((hj.pow_const k).aestronglyMeasurable.mul hf.norm) ?_
    filter_upwards [hbound] with s hs
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hint, (integral_mono_ae hint hmajor hbound).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle C.coe_nonneg

end Matrix.unitaryGroupOf
