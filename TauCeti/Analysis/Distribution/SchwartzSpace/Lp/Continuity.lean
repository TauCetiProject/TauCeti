/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Continuity on the Schwartz space from bounds by `Lᵖ` seminorms

A linear map on the Schwartz functions that is bounded by a multiple of an `Lᵖ` seminorm,
`1 ≤ p ≤ ∞`, is continuous for the topology of the Schwartz space, since the inclusion of the
Schwartz functions in `Lᵖ` is continuous (`SchwartzMap.continuous_of_norm_apply_le_mul_eLpNorm`).
Hence a bilinear map with `‖P f g‖ ≤ c * ‖f‖_p * ‖g‖_q` is continuous in each variable
(`SchwartzMap.continuous_apply_left_and_right_of_norm_apply_apply_le_mul_eLpNorm`).
-/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap Topology

namespace SchwartzMap

variable {E F 𝕜 H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [SecondCountableTopologyEither E F] [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] {μ : Measure E} [μ.HasTemperateGrowth] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- A linear map on the Schwartz functions that is bounded by a multiple of the `Lᵖ` seminorm for a
measure of temperate growth, `1 ≤ p ≤ ∞`, is continuous. -/
theorem continuous_of_norm_apply_le_mul_eLpNorm {T : 𝓢(E, F) →ₗ[𝕜] H} {c : ℝ}
    (hT : ∀ f, ‖T f‖ ≤ c * (eLpNorm f p μ).toReal) : Continuous T := by
  have h0 := ((continuous_toLp (E := E) (F := F) (p := p) (μ := μ)).norm.const_mul c).tendsto 0
  simp only [norm_toLp] at h0
  refine continuous_of_continuousAt_zero T ?_
  rw [ContinuousAt, map_zero]
  exact squeeze_zero_norm hT (by simpa using h0)

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
  [OpensMeasurableSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [SecondCountableTopologyEither E' F'] [NormedSpace 𝕜 F'] [SMulCommClass ℝ 𝕜 F']
  {ν : Measure E'} [ν.HasTemperateGrowth] {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- A bilinear map on Schwartz functions with `‖P f g‖ ≤ c * ‖f‖_p * ‖g‖_q`, for measures of
temperate growth and `1 ≤ p, q ≤ ∞`, is continuous in each variable. -/
theorem continuous_apply_left_and_right_of_norm_apply_apply_le_mul_eLpNorm
    {P : 𝓢(E, F) →ₗ[𝕜] 𝓢(E', F') →ₗ[𝕜] H} {c : ℝ}
    (h : ∀ f g, ‖P f g‖ ≤ c * (eLpNorm f p μ).toReal * (eLpNorm g q ν).toReal) :
    (∀ g, Continuous fun f ↦ P f g) ∧ ∀ f, Continuous (P f) := by
  refine ⟨fun g ↦ (continuous_of_norm_apply_le_mul_eLpNorm (T := P.flip g) (p := p) (μ := μ)
    (c := c * (eLpNorm g q ν).toReal) fun f ↦ ?_).congr fun f ↦ LinearMap.flip_apply P f g,
    fun f ↦ continuous_of_norm_apply_le_mul_eLpNorm (h f)⟩
  rw [LinearMap.flip_apply]
  exact (h f g).trans_eq (by ring)

end SchwartzMap
