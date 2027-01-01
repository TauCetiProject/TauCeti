/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Linear maps and moments of random sums

If every linear combination of one finite tuple is bounded in norm by `C` times the same
combination of another, then so are their random norms, for every coefficient law and moment
(`MeasureTheory.Measure.lawNorm_le_ofReal_mul_of_forall_norm_sum_le`). In particular, a norm bound
on a linear map gives the same bound on finite random sums, at every moment including the
essential supremum. For a bounded operator the factor is its operator norm
(`ContinuousLinearMap.lawNorm_comp_le`). A lower norm bound similarly recovers the random norm in
the domain. No moment assumption on the coefficient law is needed. These estimates allow transport
of type and cotype tests along linear embeddings.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E F ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]

/-- If every linear combination of the vectors `x i` has norm at most `C` times the norm of the
same combination of the vectors `y i`, then the random norm of `x` is at most `C` times that of
`y`, for every coefficient law and every exponent. -/
theorem lawNorm_le_ofReal_mul_of_forall_norm_sum_le {x : ι → E} {y : ι → F} {C : ℝ}
    (h : ∀ c : ι → 𝕜, ‖∑ i, c i • x i‖ ≤ C * ‖∑ i, c i • y i‖) (ν : Measure 𝕜) (s : ℝ≥0∞) :
    lawNorm ν s x ≤ ENNReal.ofReal C * lawNorm ν s y := by
  rw [lawNorm_def, lawNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := C.toNNReal)
    (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun c ↦ ?_) s
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal, ← ENNReal.ofReal_mul' (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h c)

end MeasureTheory.Measure

namespace LinearMap

variable {𝕜 E F ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]
  {ν : Measure 𝕜} {s : ℝ≥0∞} {C : ℝ}

/-- An upper norm bound on a linear map bounds the moment of every finite random sum
by the same factor, including for laws with infinite moments. -/
theorem lawNorm_comp_le (f : E →ₗ[𝕜] F) (hf : ∀ v, ‖f v‖ ≤ C * ‖v‖) (x : ι → E) :
    lawNorm ν s (fun i ↦ f (x i)) ≤ ENNReal.ofReal C * lawNorm ν s x := by
  refine lawNorm_le_ofReal_mul_of_forall_norm_sum_le (fun z ↦ ?_) ν s
  simpa only [_root_.map_sum, map_smul] using hf (∑ i, z i • x i)

/-- A lower norm bound on a linear map recovers the moment of every finite random
sum in its domain, without a finiteness assumption on either moment. -/
theorem lawNorm_le_mul_comp (f : E →ₗ[𝕜] F) (hf : ∀ v, ‖v‖ ≤ C * ‖f v‖) (x : ι → E) :
    lawNorm ν s x ≤ ENNReal.ofReal C * lawNorm ν s (fun i ↦ f (x i)) := by
  refine lawNorm_le_ofReal_mul_of_forall_norm_sum_le (fun z ↦ ?_) ν s
  simpa only [_root_.map_sum, map_smul] using hf (∑ i, z i • x i)

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]
  {ν : Measure 𝕜} {s : ℝ≥0∞}

/-- A bounded operator increases the moment of every finite random sum by at most its operator
norm, including for laws with infinite moments. -/
theorem lawNorm_comp_le (f : E →L[𝕜] F) (x : ι → E) :
    lawNorm ν s (fun i ↦ f (x i)) ≤ ‖f‖ₑ * lawNorm ν s x := by
  simpa only [ofReal_norm, coe_coe] using f.toLinearMap.lawNorm_comp_le f.le_opNorm x

end ContinuousLinearMap

namespace LinearIsometry

variable {𝕜 E F ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]
  {ν : Measure 𝕜} {s : ℝ≥0∞}

/-- A linear isometry preserves every moment of a finite random sum. -/
@[simp]
theorem lawNorm_comp (f : E →ₗᵢ[𝕜] F) (x : ι → E) :
    lawNorm ν s (fun i ↦ f (x i)) = lawNorm ν s x := by
  rw [lawNorm_def, lawNorm_def]
  refine eLpNorm_congr_eNorm_ae ?_ ?_ (.of_forall fun z ↦ ?_)
  · exact (by fun_prop : StronglyMeasurable _).aestronglyMeasurable
  · exact (by fun_prop : StronglyMeasurable _).aestronglyMeasurable
  · simp only [← map_smul, ← _root_.map_sum, f.eNorm_map]

end LinearIsometry
