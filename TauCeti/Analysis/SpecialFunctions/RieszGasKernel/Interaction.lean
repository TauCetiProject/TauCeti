/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
import TauCeti.MeasureTheory.Integral.EReal.Truncation
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Integral

/-!
# Extended-real interactions of Coulomb and Riesz gases

The self-interaction and mutual interaction of finite measures are the lower-truncated integrals of
the gas kernel on the corresponding product measures. Their difference form is the interaction of
the formal difference of two measures. The predicate `HasGasMoment` records the probability and tail
moment hypotheses used for these interactions.

For `-2 < s < 0`, probability measures with moments of order `-s` have finite real interactions.
The extended-real interaction of their difference is nonnegative, by the conditional negative
definiteness of powers of distances. This is the strict-convexity input for growing Riesz kernels.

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

/-- A probability measure with the tail moment used by the gas interaction: a power moment for
nonzero `s`, a logarithmic moment for `s = 0`, and no additional condition for `s > 0`. -/
def HasGasMoment {E : Type*} [NormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧
    (0 < s ∨ Integrable (fun x ↦ if s = 0 then Real.log (1 + ‖x‖) else ‖x‖ ^ (-s)) μ)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The self-interaction, the double integral of `g(x - y)` against `μ` in both variables,
computed by truncation from below. -/
def gasInteraction (s : ℝ) (μ : Measure E) : EReal :=
  ⨅ a : ℝ, ((∫⁻ z, (gasKernel s (z.1 - z.2) - a).toENNReal ∂μ.prod μ : ℝ≥0∞) : EReal) +
    ((a * (μ.prod μ Set.univ).toReal : ℝ) : EReal)

/-- The mutual interaction, the double integral of `g(x - y)` against `μ` and then `ν`,
computed by truncation from below. -/
def gasMutualInteraction (s : ℝ) (μ ν : Measure E) : EReal :=
  ⨅ a : ℝ, ((∫⁻ z, (gasKernel s (z.1 - z.2) - a).toENNReal ∂μ.prod ν : ℝ≥0∞) : EReal) +
    ((a * (μ.prod ν Set.univ).toReal : ℝ) : EReal)

/-- The interaction of the formal difference `μ - ν`, namely
`I(μ, μ) + I(ν, ν) - 2 I(μ, ν)`. -/
def gasInteractionDiff (s : ℝ) (μ ν : Measure E) : EReal :=
  gasInteraction s μ + gasInteraction s ν - 2 * gasMutualInteraction s μ ν

/-- The defining formula for the self-interaction. -/
theorem gasInteraction_def (s : ℝ) (μ : Measure E) :
    gasInteraction s μ =
      ⨅ a : ℝ, ((∫⁻ z, (gasKernel s (z.1 - z.2) - a).toENNReal ∂μ.prod μ : ℝ≥0∞) : EReal) +
        ((a * (μ.prod μ Set.univ).toReal : ℝ) : EReal) := (rfl)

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
theorem gasInteraction_zero_measure (s : ℝ) : gasInteraction s (0 : Measure E) = 0 := by
  simp [gasInteraction_def]

@[simp]
theorem gasMutualInteraction_zero_left (s : ℝ) (ν : Measure E) :
    gasMutualInteraction s 0 ν = 0 := by
  simp [gasMutualInteraction_def]

@[simp]
theorem gasMutualInteraction_zero_right (s : ℝ) (μ : Measure E) :
    gasMutualInteraction s μ 0 = 0 := by
  simp [gasMutualInteraction_def]

section NegativeExponent

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {s : ℝ}

/-- For `s < 0`, the truncated mutual interaction of probability measures with moments of order
`-s` is the Bochner integral of the real-valued kernel. -/
theorem gasMutualInteraction_eq_integral_of_neg (hs0 : s < 0) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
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
  simpa [k] using iInf_coe_lintegral_toENNReal_sub_add_eq_integral hk hK

/-- For `s < 0`, the truncated self-interaction of a probability measure with a moment of order
`-s` is the Bochner integral of the real-valued kernel. -/
theorem gasInteraction_eq_integral_of_neg (hs0 : s < 0) (μ : Measure E)
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x ↦ ‖x‖ ^ (-s)) μ) :
    gasInteraction s μ =
      ((∫ z, ‖z.1 - z.2‖ ^ (-s) / s ∂μ.prod μ : ℝ) : EReal) := by
  simpa only [gasInteraction_def, gasMutualInteraction_def] using
    gasMutualInteraction_eq_integral_of_neg hs0 μ μ hμ hμ

/-- **Conditional positive definiteness for `-2 < s < 0`.** The extended-real interaction of the
difference of two probability measures with moments of order `-s` is nonnegative. -/
theorem gasInteractionDiff_nonneg_of_neg (hs : IsRieszExponent (Module.finrank ℝ E) s)
    (hs0 : s < 0) {μ ν : Measure E} (hμ : HasGasMoment s μ) (hν : HasGasMoment s ν) :
    0 ≤ gasInteractionDiff s μ ν := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  have hm (ρ : Measure E) (hρ : HasGasMoment s ρ) : Integrable (fun x ↦ ‖x‖ ^ (-s)) ρ := by
    rcases hρ.2 with hs' | h
    · exact (hs0.asymm hs').elim
    · simpa [hs0.ne] using h
  have hμm := hm μ hμ
  have hνm := hm ν hν
  rw [gasInteractionDiff_def, gasInteraction_eq_integral_of_neg hs0 μ hμm,
    gasInteraction_eq_integral_of_neg hs0 ν hνm,
    gasMutualInteraction_eq_integral_of_neg hs0 μ ν hμm hνm]
  rw [show (2 : EReal) = ((2 : ℝ) : EReal) from EReal.coe_natCast,
    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
  apply EReal.coe_nonneg.mpr
  have hμk : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-s) / s) (μ.prod μ) :=
    (integrable_norm_sub_rpow_prod (neg_nonneg.mpr hs0.le) hμm hμm).div_const s
  have hνk : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-s) / s) (ν.prod ν) :=
    (integrable_norm_sub_rpow_prod (neg_nonneg.mpr hs0.le) hνm hνm).div_const s
  have hμνk : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-s) / s) (μ.prod ν) :=
    (integrable_norm_sub_rpow_prod (neg_nonneg.mpr hs0.le) hμm hνm).div_const s
  rw [integral_prod _ hμk, integral_prod _ hνk, integral_prod _ hμνk]
  exact integral_gasKernel_sub_nonneg hs.2.1 hs0 (by simp) hμm hνm

end NegativeExponent

end TauCeti
