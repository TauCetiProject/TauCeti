/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.QPSumming
import TauCeti.Probability.RandomSums.Norm.Endpoints

/-!
# Operators into spaces of finite cotype are `(q, 1)`-summing

Let `F` have cotype `q` with optimal constant `cot F ν q s` for a coefficient law `ν` of modulus
at most one, at any moment `s`. Then every bounded operator `T : E →L[𝕜] F` is `(q, 1)`-summing
with `π_{q,1}(T) ≤ cot F ν q s * ‖T‖`. Indeed every combination of a finite family with
coefficients of modulus at most one has norm at most the weak `L¹` norm of the family, so the
random norm of `(T xᵢ)ᵢ` is at most `‖T‖` times the weak `L¹` norm of `x`, and cotype bounds the
`L^q` norm of `(T xᵢ)ᵢ` by that random norm.

This is the input of Pisier's domination theorem on `C(K)`
(`ContinuousLinearMap.exists_isProbabilityMeasure_mixed_bound_of_summing`) for operators into
spaces of finite cotype, and hence of the bounds for random sums with function coefficients.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.2.2, p. 74.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure TauCeti TauCeti.TypeCotype
open scoped ENNReal

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {q s : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Cotype gives `(q, 1)`-summing operators.** For a coefficient law `ν` of modulus at most
one, every bounded operator into `F` has `(q, 1)`-summing gauge at most the optimal cotype
constant `cot F ν q s` times its norm, at every moment `s`. -/
theorem qpSummingENorm_one_le_cot_mul (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (T : E →L[𝕜] F) :
    T.qpSummingENorm q 1 ≤ cot F ν q s * ‖T‖ₑ := by
  rcases eq_or_ne ‖T‖ₑ 0 with hT | hT
  · have hT' : ‖T‖ = 0 := by simpa using congrArg ENNReal.toReal hT
    simp [qpSummingENorm_eq_zero_of_norm_eq_zero hT']
  rcases eq_or_ne (cot F ν q s) ∞ with hc | hc
  · simp [hc, ENNReal.top_mul hT]
  have hm : MemLp id s ν :=
    (memLp_top_of_bound aestronglyMeasurable_id 1 hν).mono_exponent le_top
  rw [qpSummingENorm_le_iff (ENNReal.mul_ne_top hc eNorm_ne_top)]
  intro n x
  calc
    ‖WithLp.toLp q (fun i ↦ T (x i))‖ₑ = ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ T (x i))‖ :=
      (ofReal_norm _).symm
    _ ≤ cot F ν q s * lawNorm ν s (fun i ↦ T (x i)) :=
      hm.ofReal_norm_toLp_le_cot_mul hc _
    _ ≤ cot F ν q s * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) 1 (fun i ↦ T (x i))) := by
      gcongr
      exact lawNorm_le_ofReal_weakLpNorm_one_of_ae_norm_le_one hν _
    _ ≤ cot F ν q s * (‖T‖ₑ * ENNReal.ofReal (weakLpNorm (𝕜 := 𝕜) 1 x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      gcongr
      exact weakLpNorm_comp_le 1 T x
    _ = _ := (mul_assoc _ _ _).symm

end ContinuousLinearMap
