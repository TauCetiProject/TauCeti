/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
import TauCeti.MeasureTheory.Integral.EReal.Truncation
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Integral

/-!
# Extended-real interactions of Coulomb and Riesz gases

The self-interaction and mutual interaction of finite measures are the lower-truncated integrals of
the gas kernel on the corresponding product measures. Their difference form is the interaction of
the formal difference of two measures. The predicate `HasGasMoment` records the probability and tail
moment hypotheses used for these interactions.

For `-2 < s < 0`, probability measures with moments of order `-s` have finite real interactions.
The extended-real interaction of their difference is nonnegative, by the conditional negative
definiteness of powers of distances. This is the convexity input for growing Riesz kernels.

## Main definitions

* `TauCeti.IsRieszExponent`: the exponent range `-2 < s < d`.
* `TauCeti.HasGasMoment`: probability measures with the tail moment appropriate to the exponent.
* `TauCeti.gasInteraction`, `TauCeti.gasMutualInteraction`, `TauCeti.gasInteractionDiff`:
  self-interactions, mutual interactions, and their difference form.

## Main statements

* `TauCeti.gasInteraction_eq_integral_of_neg` and
  `TauCeti.gasMutualInteraction_eq_integral_of_neg`: finite interactions as Bochner integrals.
* `TauCeti.gasInteractionDiff_nonneg_of_neg`: conditional positive definiteness for `-2 < s < 0`.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, Lemma 2.1 and
  Remark 2.3.
* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, Theorem 4.4.8.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The exponents of the macroscopic gas problem in dimension `d`: `1 ≤ d` and `-2 < s < d`. -/
def IsRieszExponent (d : ℕ) (s : ℝ) : Prop :=
  1 ≤ d ∧ -2 < s ∧ s < d

/-- The defining exponent inequalities. -/
theorem isRieszExponent_iff {d : ℕ} {s : ℝ} :
    IsRieszExponent d s ↔ 1 ≤ d ∧ -2 < s ∧ s < d := (Iff.rfl)

/-- A Riesz exponent is greater than `-2`. -/
theorem IsRieszExponent.neg_two_lt {d : ℕ} {s : ℝ} (h : IsRieszExponent d s) : -2 < s :=
  (isRieszExponent_iff.mp h).2.1

/-- A Riesz exponent is less than the dimension. -/
theorem IsRieszExponent.lt {d : ℕ} {s : ℝ} (h : IsRieszExponent d s) : s < d :=
  (isRieszExponent_iff.mp h).2.2

/-- A probability measure with the tail moment used by the gas interaction: a power moment for
`s < 0`, a logarithmic moment for `s = 0`, and no additional condition for `s > 0`. -/
def HasGasMoment {E : Type*} [NormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧
    (0 < s ∨ Integrable (fun x ↦ if s = 0 then Real.log (1 + ‖x‖) else ‖x‖ ^ (-s)) μ)

section Moment

variable {E : Type*} [NormedAddGroup E] [MeasurableSpace E] {s : ℝ} {μ : Measure E}

/-- The probability and moment conditions defining `HasGasMoment`. -/
theorem hasGasMoment_iff : HasGasMoment s μ ↔ IsProbabilityMeasure μ ∧
    (0 < s ∨ Integrable (fun x ↦ if s = 0 then Real.log (1 + ‖x‖) else ‖x‖ ^ (-s)) μ) :=
  (Iff.rfl)

/-- A measure with a gas moment is a probability measure. -/
theorem HasGasMoment.isProbabilityMeasure (h : HasGasMoment s μ) : IsProbabilityMeasure μ :=
  (hasGasMoment_iff.mp h).1

/-- For positive exponents there is no additional moment condition. -/
@[simp]
theorem hasGasMoment_iff_of_pos (hs : 0 < s) :
    HasGasMoment s μ ↔ IsProbabilityMeasure μ := by
  simp [hasGasMoment_iff, hs]

/-- At exponent zero the required tail moment is logarithmic. -/
@[simp]
theorem hasGasMoment_zero_iff : HasGasMoment 0 μ ↔
    IsProbabilityMeasure μ ∧ Integrable (fun x ↦ Real.log (1 + ‖x‖)) μ := by
  simp [hasGasMoment_iff]

/-- For negative exponents the required tail moment has order `-s`. -/
@[simp]
theorem hasGasMoment_iff_of_neg (hs : s < 0) : HasGasMoment s μ ↔
    IsProbabilityMeasure μ ∧ Integrable (fun x ↦ ‖x‖ ^ (-s)) μ := by
  simp [hasGasMoment_iff, hs.not_gt, hs.ne]

end Moment

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The mutual interaction, the double integral of `g(x - y)` against `μ` and then `ν`,
computed by truncation from below. -/
def gasMutualInteraction (s : ℝ) (μ ν : Measure E) : EReal :=
  ⨅ a : ℝ, ((∫⁻ z, (gasKernel s (z.1 - z.2) - a).toENNReal ∂μ.prod ν : ℝ≥0∞) : EReal) +
    ((a * (μ.prod ν Set.univ).toReal : ℝ) : EReal)

/-- The self-interaction, obtained by using the same measure in both arguments of the mutual
interaction. -/
def gasInteraction (s : ℝ) (μ : Measure E) : EReal :=
  gasMutualInteraction s μ μ

/-- The interaction of the formal difference `μ - ν`, namely
`I(μ, μ) + I(ν, ν) - 2 I(μ, ν)`. -/
def gasInteractionDiff (s : ℝ) (μ ν : Measure E) : EReal :=
  gasInteraction s μ + gasInteraction s ν - 2 * gasMutualInteraction s μ ν

/-- The defining formula for the self-interaction. -/
theorem gasInteraction_def (s : ℝ) (μ : Measure E) :
    gasInteraction s μ = gasMutualInteraction s μ μ := (rfl)

/-- The mutual interaction on the diagonal is the self-interaction. -/
@[simp]
theorem gasMutualInteraction_self (s : ℝ) (μ : Measure E) :
    gasMutualInteraction s μ μ = gasInteraction s μ := (rfl)

/-- The defining formula for the mutual interaction. -/
theorem gasMutualInteraction_def (s : ℝ) (μ ν : Measure E) :
    gasMutualInteraction s μ ν =
      ⨅ a : ℝ, ((∫⁻ z, (gasKernel s (z.1 - z.2) - a).toENNReal ∂μ.prod ν : ℝ≥0∞) : EReal) +
        ((a * (μ.prod ν Set.univ).toReal : ℝ) : EReal) := (rfl)

/-- The defining formula for the interaction of a difference. -/
theorem gasInteractionDiff_def (s : ℝ) (μ ν : Measure E) :
    gasInteractionDiff s μ ν =
      gasInteraction s μ + gasInteraction s ν - 2 * gasMutualInteraction s μ ν := (rfl)

@[simp]
theorem gasMutualInteraction_zero_left (s : ℝ) (ν : Measure E) :
    gasMutualInteraction s 0 ν = 0 := by
  simp [gasMutualInteraction_def]

@[simp]
theorem gasMutualInteraction_zero_right (s : ℝ) (μ : Measure E) :
    gasMutualInteraction s μ 0 = 0 := by
  simp [gasMutualInteraction_def]

@[simp]
theorem gasInteraction_zero_measure (s : ℝ) : gasInteraction s (0 : Measure E) = 0 := by
  rw [gasInteraction_def, gasMutualInteraction_zero_left]

/-- Mutual interaction is symmetric in its two measures. -/
theorem gasMutualInteraction_comm (s : ℝ) (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    gasMutualInteraction s μ ν = gasMutualInteraction s ν μ := by
  simp only [gasMutualInteraction_def]
  congr 1
  funext a
  have hswap : ∫⁻ z : E × E, (gasKernel s (z.1 - z.2) - a).toENNReal ∂μ.prod ν =
      ∫⁻ z : E × E, (gasKernel s (z.1 - z.2) - a).toENNReal ∂ν.prod μ := by
    rw [← lintegral_prod_swap]
    apply lintegral_congr
    intro z
    dsimp only [Prod.swap]
    rw [← neg_sub z.1 z.2, gasKernel_neg]
  rw [hswap]
  simp only [← Set.univ_prod_univ, Measure.prod_prod, mul_comm]

/-- The interaction of a difference is unchanged when its two measures are swapped. -/
theorem gasInteractionDiff_comm (s : ℝ) (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    gasInteractionDiff s μ ν = gasInteractionDiff s ν μ := by
  rw [gasInteractionDiff_def, gasInteractionDiff_def, gasMutualInteraction_comm s μ ν, add_comm]

section NegativeExponent

variable [BorelSpace E] {s : ℝ}

/-- For `s < 0`, the truncated mutual interaction of finite measures with moments of order
`-s` is the Bochner integral of the real-valued kernel. -/
theorem gasMutualInteraction_eq_integral_of_neg [SecondCountableTopology E] (hs0 : s < 0)
    (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x ↦ ‖x‖ ^ (-s)) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ (-s)) ν) :
    gasMutualInteraction s μ ν =
      ((∫ z, ‖z.1 - z.2‖ ^ (-s) / s ∂μ.prod ν : ℝ) : EReal) := by
  let k : E × E → ℝ := fun z ↦ ‖z.1 - z.2‖ ^ (-s) / s
  have hk : Integrable k (μ.prod ν) :=
    (integrable_norm_sub_rpow_prod (neg_nonneg.mpr hs0.le) hμ hν).div_const s
  have hK : (fun z : E × E ↦ gasKernel s (z.1 - z.2)) =ᵐ[μ.prod ν]
      fun z ↦ (k z : EReal) :=
    .of_forall fun z ↦ gasKernel_of_neg hs0 _
  rw [gasMutualInteraction_def]
  simpa [k] using iInf_coe_lintegral_toENNReal_sub_add_mul_eq_integral hk hK

/-- For `s < 0`, the truncated self-interaction of a finite measure with a moment of order
`-s` is the Bochner integral of the real-valued kernel. -/
theorem gasInteraction_eq_integral_of_neg [SecondCountableTopology E] (hs0 : s < 0) (μ : Measure E)
    [IsFiniteMeasure μ] (hμ : Integrable (fun x ↦ ‖x‖ ^ (-s)) μ) :
    gasInteraction s μ =
      ((∫ z, ‖z.1 - z.2‖ ^ (-s) / s ∂μ.prod μ : ℝ) : EReal) := by
  simpa only [gasMutualInteraction_self] using
    gasMutualInteraction_eq_integral_of_neg hs0 μ μ hμ hμ

/-- **Conditional positive definiteness for `-2 < s < 0`.** The extended-real interaction of the
difference of two probability measures with moments of order `-s` is nonnegative. -/
theorem gasInteractionDiff_nonneg_of_neg [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hs : -2 < s) (hs0 : s < 0) {μ ν : Measure E} (hμ : HasGasMoment s μ) (hν : HasGasMoment s ν) :
    0 ≤ gasInteractionDiff s μ ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hμm := (hasGasMoment_iff_of_neg hs0).mp hμ |>.2
  have hνm := (hasGasMoment_iff_of_neg hs0).mp hν |>.2
  rw [gasInteractionDiff_def, gasInteraction_eq_integral_of_neg hs0 μ hμm,
    gasInteraction_eq_integral_of_neg hs0 ν hνm,
    gasMutualInteraction_eq_integral_of_neg hs0 μ ν hμm hνm]
  have h : 0 ≤ (∫ z, ‖z.1 - z.2‖ ^ (-s) / s ∂μ.prod μ) +
      (∫ z, ‖z.1 - z.2‖ ^ (-s) / s ∂ν.prod ν) -
      2 * ∫ z, ‖z.1 - z.2‖ ^ (-s) / s ∂μ.prod ν := by
    have hle := integral_norm_sub_rpow_add_le (μ := μ) (ν := ν)
      (by simp) (neg_pos.2 hs0) (by linarith) hμm hνm
    simp only [integral_div]
    rw [← mul_div_assoc, ← add_div, ← sub_div]
    exact div_nonneg_of_nonpos (by linarith) hs0.le
  have h2 : ((2 : ℝ) : EReal) = 2 := by norm_cast
  rw [← h2, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
  exact EReal.coe_nonneg.mpr h

end NegativeExponent

end TauCeti
