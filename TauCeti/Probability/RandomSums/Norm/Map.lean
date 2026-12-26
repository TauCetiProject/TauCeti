/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Linear maps and moments of random sums

A norm bound on a linear map gives the same bound on finite random sums, at every
moment including the essential supremum. A lower norm bound similarly recovers the
random norm in the domain. No moment assumption on the coefficient law is needed.
These estimates allow transport of type and cotype tests along linear embeddings.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

/-- A measure-preserving change of coefficients preserves every random norm when the
new coefficients act on the vectors in the same way as the original ones. -/
theorem MeasureTheory.MeasurePreserving.lawNorm_eq_of_smul
    {𝕜 𝕜' E ι : Type*} [NormedField 𝕜] [NormedField 𝕜'] [MeasurableSpace 𝕜]
    [MeasurableSpace 𝕜'] [OpensMeasurableSpace 𝕜'] [SecondCountableTopology 𝕜']
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [Fintype ι]
    {μ : Measure 𝕜} {ν : Measure 𝕜'} [SigmaFinite ν] {e : 𝕜 → 𝕜'}
    (he : MeasurePreserving e μ ν) (h : ∀ a (v : E), e a • v = a • v) (s : ℝ≥0∞) (x : ι → E) :
    lawNorm ν s x = lawNorm μ s x := by
  have hm : Continuous (fun z : ι → 𝕜' ↦ ∑ i, z i • x i) := by fun_prop
  have hp := measurePreserving_pi (fun _ : ι ↦ μ) (fun _ ↦ ν) (f := fun _ ↦ e) fun _ ↦ he
  rw [lawNorm_def, lawNorm_def, ← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hp]
  simp only [Function.comp_def, h]

namespace LinearMap

variable {𝕜 E F ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]
  {ν : Measure 𝕜} {s : ℝ≥0∞} {C : ℝ}

/-- An upper norm bound on a linear map bounds the moment of every finite random sum
by the same factor, including for laws with infinite moments. -/
theorem lawNorm_comp_le (f : E →ₗ[𝕜] F) (hf : ∀ v, ‖f v‖ ≤ C * ‖v‖) (x : ι → E) :
    lawNorm ν s (fun i ↦ f (x i)) ≤ ENNReal.ofReal C * lawNorm ν s x := by
  rw [lawNorm_def, lawNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (.of_forall fun z ↦ ?_) s
  · exact (by fun_prop : StronglyMeasurable _).aestronglyMeasurable
  · simpa only [_root_.map_sum, map_smul] using hf (∑ i, z i • x i)

/-- A lower norm bound on a linear map recovers the moment of every finite random
sum in its domain, without a finiteness assumption on either moment. -/
theorem lawNorm_le_mul_comp (f : E →ₗ[𝕜] F) (hf : ∀ v, ‖v‖ ≤ C * ‖f v‖) (x : ι → E) :
    lawNorm ν s x ≤ ENNReal.ofReal C * lawNorm ν s (fun i ↦ f (x i)) := by
  rw [lawNorm_def, lawNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (.of_forall fun z ↦ ?_) s
  · exact (by fun_prop : StronglyMeasurable _).aestronglyMeasurable
  · simpa only [_root_.map_sum, map_smul] using hf (∑ i, z i • x i)

end LinearMap

namespace LinearIsometry

variable {𝕜 E F ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]
  {ν : Measure 𝕜} {s : ℝ≥0∞}

/-- A linear isometry preserves every moment of a finite random sum. -/
@[simp]
theorem lawNorm_comp (f : E →ₗᵢ[𝕜] F) (x : ι → E) :
    lawNorm ν s (fun i ↦ f (x i)) = lawNorm ν s x := by
  apply le_antisymm
  · simpa using f.toLinearMap.lawNorm_comp_le (C := 1) (fun v ↦ by simp) x
  · simpa using f.toLinearMap.lawNorm_le_mul_comp (C := 1) (fun v ↦ by simp) x

end LinearIsometry
