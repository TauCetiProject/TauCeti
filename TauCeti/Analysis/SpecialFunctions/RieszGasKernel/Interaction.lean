/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Truncation
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Integral
import TauCeti.Analysis.PositiveDefinite.Kernel.GaussianEnergy
import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Gaussian
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.Frullani.Exp
public import TauCeti.MeasureTheory.Integral.RieszPotential.Positivity
import TauCeti.MeasureTheory.Measure.Prod.Diagonal

/-!
# Extended-real interactions of Coulomb and Riesz gases

The self-interaction and mutual interaction of finite measures are the lower-truncated integrals of
the gas kernel on the corresponding product measures. When all three interactions are finite,
their difference form represents the interaction of the formal difference of two measures.
The predicate `HasGasMoment` records the probability and tail moment hypotheses used for these
interactions.

For `s < 0`, finite measures with moments of order `-s` have finite real interactions.
On a finite-dimensional real inner product space, the extended-real interaction of the difference
of two probability measures with the appropriate moments and finite self-interactions is
nonnegative throughout `-2 < s < finrank ℝ E`. The growing case uses conditional negative
definiteness, the logarithmic case Gaussian superposition, and the positive case the Riesz energy
principle. This is the convexity input for the gas energy.

## Main definitions

* `TauCeti.IsRieszExponent`: the dimension and exponent range `1 ≤ d` and `-2 < s < d`.
* `TauCeti.HasGasMoment`: probability measures with the tail moment appropriate to the exponent.
* `TauCeti.gasInteraction`, `TauCeti.gasMutualInteraction`, `TauCeti.gasInteractionDiff`:
  self-interactions, mutual interactions, and their difference form.

## Main statements

* `TauCeti.gasInteraction_eq_integral_of_neg` and
  `TauCeti.gasMutualInteraction_eq_integral_of_neg`: finite interactions as Bochner integrals.
* `TauCeti.gasInteractionDiff_eq_integral_of_neg`: the difference interaction as a real integral
  combination.
* `TauCeti.gasInteractionDiff_nonneg_of_neg`: conditional positive definiteness for `-2 < s < 0`.
* `TauCeti.gasMutualInteraction_eq_integral_of_zero`: the logarithmic interaction as a Bochner
  integral.
* `TauCeti.gasInteractionDiff_nonneg_of_zero`: the logarithmic case by Gaussian superposition.
* `TauCeti.gasInteractionDiff_eq_rieszEnergyDiff`: the positive case as rescaled Riesz energy.
* `TauCeti.gasInteractionDiff_nonneg`: conditional positive definiteness for all Riesz exponents.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, Lemma 2.1 and
  Remark 2.3.
* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, Theorems 4.4.5 and 4.4.7–4.4.8.
* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972, Theorem 1.15.
-/

public section

noncomputable section

open MeasureTheory Set Module ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- The exponents of the macroscopic gas problem in dimension `d`: `1 ≤ d` and `-2 < s < d`. -/
def IsRieszExponent (d : ℕ) (s : ℝ) : Prop :=
  1 ≤ d ∧ -2 < s ∧ s < d

/-- The defining exponent inequalities. -/
theorem isRieszExponent_iff {d : ℕ} {s : ℝ} :
    IsRieszExponent d s ↔ 1 ≤ d ∧ -2 < s ∧ s < d := (Iff.rfl)

/-- A Riesz exponent has positive ambient dimension. -/
theorem IsRieszExponent.one_le {d : ℕ} {s : ℝ} (h : IsRieszExponent d s) : 1 ≤ d :=
  (isRieszExponent_iff.mp h).1

/-- A Riesz exponent is greater than `-2`. -/
theorem IsRieszExponent.neg_two_lt {d : ℕ} {s : ℝ} (h : IsRieszExponent d s) : -2 < s :=
  (isRieszExponent_iff.mp h).2.1

/-- A Riesz exponent is less than the dimension. -/
theorem IsRieszExponent.lt {d : ℕ} {s : ℝ} (h : IsRieszExponent d s) : s < d :=
  (isRieszExponent_iff.mp h).2.2

/-- A probability measure with the tail moment used by the gas interaction: a power moment for
`s < 0`, a logarithmic moment for `s = 0`, and no additional condition for `s > 0`. -/
def HasGasMoment {E : Type*} [Norm E] [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧
    (0 < s ∨ Integrable (fun x ↦ if s = 0 then Real.log (1 + ‖x‖) else ‖x‖ ^ (-s)) μ)

section Moment

variable {E : Type*} [Norm E] [MeasurableSpace E] {s : ℝ} {μ : Measure E}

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

section Interaction

variable {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E]

/-- The mutual interaction, intended for finite measures: the infimum over real levels `a` of
the integral of `max (g(x - y)) a` against `μ.prod ν`. Each truncated integral is expressed as
the lower integral of the part above `a`, plus `a` times the total product mass. -/
def gasMutualInteraction (s : ℝ) (μ ν : Measure E) : EReal :=
  truncatedIntegral (fun z : E × E ↦ gasKernel s (z.1 - z.2)) (μ.prod ν)

/-- The self-interaction, intended for finite measures and obtained by using the same measure
in both arguments of the mutual interaction. -/
def gasInteraction (s : ℝ) (μ : Measure E) : EReal :=
  gasMutualInteraction s μ μ

/-- The difference form `I(μ, μ) + I(ν, ν) - 2 I(μ, ν)`. It represents the interaction of
the formal difference `μ - ν` when all three interactions are finite. For infinite terms,
extended-real subtraction need not represent a signed integral; in particular, `⊤ - ⊤ = ⊥`. -/
def gasInteractionDiff (s : ℝ) (μ ν : Measure E) : EReal :=
  gasInteraction s μ + gasInteraction s ν - 2 * gasMutualInteraction s μ ν

/-- The mutual interaction on the diagonal is the self-interaction. -/
@[simp]
theorem gasMutualInteraction_self (s : ℝ) (μ : Measure E) :
    gasMutualInteraction s μ μ = gasInteraction s μ := (rfl)

/-- The defining formula for the mutual interaction. -/
theorem gasMutualInteraction_def (s : ℝ) (μ ν : Measure E) :
    gasMutualInteraction s μ ν =
      truncatedIntegral (fun z : E × E ↦ gasKernel s (z.1 - z.2)) (μ.prod ν) := (rfl)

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
  rw [← gasMutualInteraction_self, gasMutualInteraction_zero_left]

@[simp]
theorem gasInteractionDiff_zero_left (s : ℝ) (ν : Measure E) :
    gasInteractionDiff s 0 ν = gasInteraction s ν := by
  simp [gasInteractionDiff_def]

@[simp]
theorem gasInteractionDiff_zero_right (s : ℝ) (μ : Measure E) :
    gasInteractionDiff s μ 0 = gasInteraction s μ := by
  simp [gasInteractionDiff_def]

/-- Scaling the first measure scales the mutual interaction. -/
@[simp]
theorem gasMutualInteraction_smul_left (s : ℝ) (μ ν : Measure E) [SFinite ν] (c : ℝ≥0) :
    gasMutualInteraction s (c • μ) ν = ((c : ℝ) : EReal) * gasMutualInteraction s μ ν := by
  rw [gasMutualInteraction_def, Measure.prod_smul_left, truncatedIntegral_smul_measure,
    ← gasMutualInteraction_def]

/-- Scaling the second measure scales the mutual interaction. -/
@[simp]
theorem gasMutualInteraction_smul_right (s : ℝ) (μ ν : Measure E) [SFinite ν] (c : ℝ≥0) :
    gasMutualInteraction s μ (c • ν) = ((c : ℝ) : EReal) * gasMutualInteraction s μ ν := by
  rw [gasMutualInteraction_def, Measure.prod_smul_right, truncatedIntegral_smul_measure,
    ← gasMutualInteraction_def]

/-- Self-interaction scales quadratically with the measure. -/
@[simp]
theorem gasInteraction_smul (s : ℝ) (μ : Measure E) [SFinite μ] (c : ℝ≥0) :
    gasInteraction s (c • μ) = (((c : ℝ) ^ 2 : ℝ) : EReal) * gasInteraction s μ := by
  rw [← gasMutualInteraction_self, gasMutualInteraction_smul_left,
    gasMutualInteraction_smul_right, gasMutualInteraction_self, ← mul_assoc, ← EReal.coe_mul,
    ← pow_two]

/-- Scaling both measures scales their difference interaction quadratically. -/
@[simp]
theorem gasInteractionDiff_smul (s : ℝ) (μ ν : Measure E) [SFinite μ] [SFinite ν] (c : ℝ≥0) :
    gasInteractionDiff s (c • μ) (c • ν) =
      (((c : ℝ) ^ 2 : ℝ) : EReal) * gasInteractionDiff s μ ν := by
  simp only [gasInteractionDiff_def, gasInteraction_smul, gasMutualInteraction_smul_left,
    gasMutualInteraction_smul_right]
  rw [EReal.mul_sub_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _),
    EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _)]
  congr 1
  simp only [pow_two, EReal.coe_mul]
  ac_rfl

/-- Two point masses interact by the gas kernel of their displacement. -/
@[simp]
theorem gasMutualInteraction_dirac [MeasurableSingletonClass E] (s : ℝ) (x y : E) :
    gasMutualInteraction s (Measure.dirac x) (Measure.dirac y) = gasKernel s (x - y) := by
  rw [gasMutualInteraction_def, Measure.dirac_prod_dirac, truncatedIntegral_dirac]

/-- The self-interaction of a point mass is the gas kernel at zero. -/
@[simp]
theorem gasInteraction_dirac [MeasurableSingletonClass E] (s : ℝ) (x : E) :
    gasInteraction s (Measure.dirac x) = gasKernel s (0 : E) := by
  rw [← gasMutualInteraction_self, gasMutualInteraction_dirac, sub_self]

/-- Mutual interaction is symmetric in its two measures. -/
theorem gasMutualInteraction_comm (s : ℝ) (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    gasMutualInteraction s μ ν = gasMutualInteraction s ν μ := by
  simp only [gasMutualInteraction_def, truncatedIntegral_def]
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

end Interaction

section NegativeExponent

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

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
  exact truncatedIntegral_eq_integral hk hK

/-- For `s < 0`, the truncated self-interaction of a finite measure with a moment of order
`-s` is the Bochner integral of the real-valued kernel. -/
theorem gasInteraction_eq_integral_of_neg [SecondCountableTopology E] (hs0 : s < 0) (μ : Measure E)
    [IsFiniteMeasure μ] (hμ : Integrable (fun x ↦ ‖x‖ ^ (-s)) μ) :
    gasInteraction s μ =
      ((∫ z, ‖z.1 - z.2‖ ^ (-s) / s ∂μ.prod μ : ℝ) : EReal) := by
  simpa only [gasMutualInteraction_self] using
    gasMutualInteraction_eq_integral_of_neg hs0 μ μ hμ hμ

/-- For `s < 0`, the difference interaction of finite measures with moments of order `-s`
is the coercion of the real combination of the three iterated kernel integrals. -/
theorem gasInteractionDiff_eq_integral_of_neg [SecondCountableTopology E] (hs0 : s < 0)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x ↦ ‖x‖ ^ (-s)) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ (-s)) ν) :
    gasInteractionDiff s μ ν =
      (((∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂μ ∂μ) +
        (∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂ν ∂ν) -
        2 * ∫ x, ∫ y, ‖x - y‖ ^ (-s) / s ∂ν ∂μ : ℝ) : EReal) := by
  rw [gasInteractionDiff_def, gasInteraction_eq_integral_of_neg hs0 μ hμ,
    gasInteraction_eq_integral_of_neg hs0 ν hν,
    gasMutualInteraction_eq_integral_of_neg hs0 μ ν hμ hν,
    integral_prod _ ((integrable_norm_sub_rpow_prod (neg_nonneg.mpr hs0.le) hμ hμ).div_const s),
    integral_prod _ ((integrable_norm_sub_rpow_prod (neg_nonneg.mpr hs0.le) hν hν).div_const s),
    integral_prod _ ((integrable_norm_sub_rpow_prod (neg_nonneg.mpr hs0.le) hμ hν).div_const s)]
  norm_cast

end NegativeExponent

section PositiveDefinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- **Conditional positive definiteness for `-2 < s < 0` on a finite-dimensional real inner
product space.** The difference interaction of two finite measures of equal mass with moments
of order `-s` is nonnegative. -/
theorem gasInteractionDiff_nonneg_of_neg (hs : -2 < s) (hs0 : s < 0) {μ ν : Measure E}
    [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ (-s)) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ (-s)) ν) :
    0 ≤ gasInteractionDiff s μ ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  rw [gasInteractionDiff_eq_integral_of_neg hs0 μ ν hμ hν]
  exact EReal.coe_nonneg.mpr (integral_gasKernel_sub_nonneg hs hs0 hmass hμ hν)

/-- On a finite-dimensional real inner product space, two probability measures with gas moments
have nonnegative difference interaction for `-2 < s < 0`. -/
theorem HasGasMoment.gasInteractionDiff_nonneg_of_neg {μ ν : Measure E}
    (hμ : HasGasMoment s μ) (hν : HasGasMoment s ν) (hs : -2 < s) (hs0 : s < 0) :
    0 ≤ gasInteractionDiff s μ ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  exact TauCeti.gasInteractionDiff_nonneg_of_neg hs hs0 (by simp)
    ((hasGasMoment_iff_of_neg hs0).mp hμ).2 ((hasGasMoment_iff_of_neg hs0).mp hν).2

end PositiveDefinite

section PositiveExponent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem toENNReal_gasKernel_of_pos (hs : 0 < s) (z : E) :
    (gasKernel s z).toENNReal = ENNReal.ofReal s⁻¹ * ‖z‖ₑ ^ (-s) := by
  by_cases hz : z = 0
  · subst z
    simp [hs.le, hs]
  rw [gasKernel_of_ne_zero hs.ne' hz, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe, ← ofReal_norm z,
    ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hz), ENNReal.ofReal_div_of_pos hs,
    ENNReal.ofReal_inv_of_pos hs, ENNReal.div_eq_inv_mul]

/-- For positive `s`, the gas mutual interaction is `s⁻¹` times the bare Riesz mutual energy of
order `finrank ℝ E - s`. -/
theorem gasMutualInteraction_eq_rieszMutualEnergy (hs : 0 < s) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    gasMutualInteraction s μ ν =
      ((ENNReal.ofReal s⁻¹ * rieszMutualEnergy ((finrank ℝ E : ℝ) - s) μ ν : ℝ≥0∞) : EReal) := by
  have hnonneg : ∀ᵐ z : E × E ∂μ.prod ν, (0 : EReal) ≤ gasKernel s (z.1 - z.2) := by
    filter_upwards with z
    by_cases hz : z.1 - z.2 = 0
    · simp [hz, hs.le]
    rw [gasKernel_of_ne_zero hs.ne' hz]
    exact EReal.coe_nonneg.mpr (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.le)
  rw [gasMutualInteraction_def, truncatedIntegral_def]
  simp only [measure_univ, ENNReal.toReal_one, mul_one]
  rw [iInf_coe_lintegral_toENNReal_sub_add_eq_of_ae_le (a := 0) (by simpa using hnonneg)]
  simp only [EReal.coe_zero, sub_zero, add_zero]
  congr 1
  simp_rw [toENNReal_gasKernel_of_pos hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [rieszMutualEnergy_def, sub_sub_cancel_left]
  exact (lintegral_prod _ (by fun_prop : AEMeasurable (fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (-s))
    (μ.prod ν)))

private theorem energy_ne_top_of_gasInteraction_lt_top (hs : 0 < s)
    (ρ : Measure E) [IsProbabilityMeasure ρ] (hρ : gasInteraction s ρ < ⊤) :
    energy s ρ ≠ ∞ := by
  intro he
  apply hρ.ne
  rw [← gasMutualInteraction_self, gasMutualInteraction_eq_rieszMutualEnergy hs,
    rieszMutualEnergy_self, sub_sub_cancel, he]
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne',
    EReal.coe_ennreal_top]

/-- For `0 < s < finrank ℝ E`, the difference interaction is `s⁻¹` times the Riesz energy of the
difference, with order `finrank ℝ E - s`. -/
theorem gasInteractionDiff_eq_rieszEnergyDiff (hs : 0 < s) (hsd : s < finrank ℝ E)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμf : gasInteraction s μ < ⊤) (hνf : gasInteraction s ν < ⊤) :
    gasInteractionDiff s μ ν =
      ((s⁻¹ * rieszEnergyDiff ((finrank ℝ E : ℝ) - s) μ ν : ℝ) : EReal) := by
  have hα : 0 < (finrank ℝ E : ℝ) - s := sub_pos.mpr hsd
  have hαn : (finrank ℝ E : ℝ) - s < finrank ℝ E := by linarith
  have hμ := energy_ne_top_of_gasInteraction_lt_top hs μ hμf
  have hν := energy_ne_top_of_gasInteraction_lt_top hs ν hνf
  have hμ' : energy ((finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) - s)) μ ≠ ∞ := by
    simpa only [sub_sub_cancel] using hμ
  have hν' : energy ((finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) - s)) ν ≠ ∞ := by
    simpa only [sub_sub_cancel] using hν
  have hcross : rieszMutualEnergy ((finrank ℝ E : ℝ) - s) μ ν ≠ ∞ :=
    rieszMutualEnergy_ne_top hα hαn hμ' hν'
  have hconvert (R : ℝ≥0∞) (hR : R ≠ ∞) :
      ((ENNReal.ofReal s⁻¹ * R : ℝ≥0∞) : EReal) = ((s⁻¹ * R.toReal : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
      max_eq_left (inv_nonneg.mpr hs.le), ← EReal.coe_ennreal_toReal hR, ← EReal.coe_mul]
  rw [gasInteractionDiff_def, ← gasMutualInteraction_self s μ,
    ← gasMutualInteraction_self s ν, gasMutualInteraction_eq_rieszMutualEnergy hs,
    gasMutualInteraction_eq_rieszMutualEnergy hs, gasMutualInteraction_eq_rieszMutualEnergy hs,
    rieszMutualEnergy_self, rieszMutualEnergy_self, sub_sub_cancel,
    hconvert _ hμ, hconvert _ hν, hconvert _ hcross]
  rw [rieszEnergyDiff_def]
  simp only [rieszMutualEnergy_self, sub_sub_cancel]
  have hmul (x : ℝ) : (2 : EReal) * (x : EReal) = ((2 * x : ℝ) : EReal) := by norm_cast
  rw [hmul, ← EReal.coe_add, ← EReal.coe_sub]
  norm_cast
  ring

/-- Conditional positive definiteness for `0 < s < finrank ℝ E`, rescaled from positivity of the
Riesz energy. -/
theorem gasInteractionDiff_nonneg_of_pos (hs : 0 < s) (hsd : s < finrank ℝ E)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμf : gasInteraction s μ < ⊤) (hνf : gasInteraction s ν < ⊤) :
    0 ≤ gasInteractionDiff s μ ν := by
  rw [gasInteractionDiff_eq_rieszEnergyDiff hs hsd hμf hνf]
  have hμ := energy_ne_top_of_gasInteraction_lt_top hs μ hμf
  have hν := energy_ne_top_of_gasInteraction_lt_top hs ν hνf
  have hμ' : energy ((finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) - s)) μ ≠ ∞ := by
    simpa only [sub_sub_cancel] using hμ
  have hν' : energy ((finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) - s)) ν ≠ ∞ := by
    simpa only [sub_sub_cancel] using hν
  exact EReal.coe_nonneg.mpr (mul_nonneg (inv_nonneg.mpr hs.le)
    (rieszEnergyDiff_nonneg (sub_pos.mpr hsd) (by linarith) hμ' hν'))

end PositiveExponent

section LogarithmicExponent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem nullSingletonClass_of_gasInteraction_zero_lt_top (μ : Measure E)
    [IsProbabilityMeasure μ] (h : gasInteraction 0 μ < ⊤) : NullSingletonClass μ := by
  refine ⟨fun x ↦ by_contra fun hx ↦ h.ne ?_⟩
  have hprod : (μ.prod μ) ({(x, x)} : Set (E × E)) ≠ 0 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    exact mul_ne_zero hx hx
  rw [← gasMutualInteraction_self, gasMutualInteraction_def, truncatedIntegral_def]
  simp only [measure_univ, ENNReal.toReal_one, mul_one]
  exact iInf_coe_lintegral_toENNReal_sub_add_eq_top_of_atom hprod (by simp)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem log_norm_sub_le_log_one_add_add (x y : E) :
    Real.log ‖x - y‖ ≤ Real.log (1 + ‖x‖) + Real.log (1 + ‖y‖) := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, Real.log_zero]
    exact add_nonneg (Real.log_nonneg (by linarith [norm_nonneg x]))
      (Real.log_nonneg (by linarith [norm_nonneg x]))
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hle : ‖x - y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
    have h := TauCeti.one_add_norm_add_le x (-y)
    simp only [norm_neg, ← sub_eq_add_neg] at h
    linarith
  rw [← Real.log_mul (by positivity : 0 < 1 + ‖x‖).ne'
    (by positivity : 0 < 1 + ‖y‖).ne']
  exact Real.log_le_log hnorm hle

private theorem exists_integrable_max_neg_log_norm_sub (μ : Measure E) [IsProbabilityMeasure μ]
    (hfin : gasInteraction 0 μ < ⊤) :
    ∃ a : ℝ, Integrable (fun z : E × E ↦ max (-Real.log ‖z.1 - z.2‖) a - a) (μ.prod μ) := by
  let _ := nullSingletonClass_of_gasInteraction_zero_lt_top μ hfin
  have hdiag : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := Measure.ae_fst_ne_snd_prod μ μ
  have htrunc : (⨅ a : ℝ, ((∫⁻ z : E × E,
      (gasKernel 0 (z.1 - z.2) - a).toENNReal ∂μ.prod μ : ℝ≥0∞) : EReal) + a) < ⊤ := by
    simpa only [← gasMutualInteraction_self, gasMutualInteraction_def, truncatedIntegral_def,
      measure_univ, ENNReal.toReal_one, mul_one] using hfin
  obtain ⟨a, ha⟩ := iInf_lt_top.mp htrunc
  have hlin : (∫⁻ z : E × E, (gasKernel 0 (z.1 - z.2) - a).toENNReal ∂μ.prod μ) ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at ha
    exact (lt_irrefl _ ha)
  let k : E × E → ℝ := fun z ↦ -Real.log ‖z.1 - z.2‖
  have hpt : ∀ᵐ z ∂μ.prod μ, (gasKernel 0 (z.1 - z.2) - a).toENNReal =
      ENNReal.ofReal (max (k z) a - a) := by
    filter_upwards [hdiag] with z hz
    rw [gasKernel_zero_apply_of_ne_zero (sub_ne_zero.mpr hz), ← EReal.coe_sub,
      EReal.real_coe_toENNReal]
    rcases le_total (k z) a with h | h
    · rw [max_eq_right h, sub_self, ENNReal.ofReal_zero,
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h)]
    · rw [max_eq_left h]
  have hmeas : AEStronglyMeasurable (fun z : E × E ↦ max (-Real.log ‖z.1 - z.2‖) a - a)
      (μ.prod μ) :=
    (((Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).neg.max
      measurable_const).sub measurable_const).aestronglyMeasurable
  refine ⟨a, (lintegral_ofReal_ne_top_iff_integrable hmeas
    (.of_forall fun z ↦ sub_nonneg.mpr (le_max_right _ _))).mp ?_⟩
  rwa [← lintegral_congr_ae hpt]

private theorem integrable_min_neg_log_norm_sub (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x ↦ Real.log (1 + ‖x‖)) μ) (a : ℝ) :
    Integrable (fun z : E × E ↦ min (-Real.log ‖z.1 - z.2‖ - a) 0) (μ.prod μ) := by
  have hmajor : Integrable (fun z : E × E ↦ |a| +
      (Real.log (1 + ‖z.1‖) + Real.log (1 + ‖z.2‖))) (μ.prod μ) :=
    (integrable_const _).add ((hm.comp_fst μ).add (hm.comp_snd μ))
  apply hmajor.mono (f := fun z : E × E ↦ min (-Real.log ‖z.1 - z.2‖ - a) 0)
    ((((Real.measurable_log.comp
    (measurable_fst.sub measurable_snd).norm).neg.sub measurable_const).min
      measurable_const).aestronglyMeasurable)
  filter_upwards with z
  have hnon : 0 ≤ |a| + (Real.log (1 + ‖z.1‖) + Real.log (1 + ‖z.2‖)) :=
    add_nonneg (abs_nonneg _) (add_nonneg
      (Real.log_nonneg (by linarith [norm_nonneg z.1]))
      (Real.log_nonneg (by linarith [norm_nonneg z.2])))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnon]
  rcases le_total 0 (-Real.log ‖z.1 - z.2‖ - a) with h | h
  · rw [min_eq_right h, abs_zero]
    exact hnon
  rw [min_eq_left h, abs_of_nonpos h]
  have ha' : a ≤ |a| := le_abs_self a
  have hlog := log_norm_sub_le_log_one_add_add z.1 z.2
  linarith

private theorem integrable_log_norm_sub_self (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x ↦ Real.log (1 + ‖x‖)) μ)
    (hfin : gasInteraction 0 μ < ⊤) :
    Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ) := by
  obtain ⟨a, hq⟩ := exists_integrable_max_neg_log_norm_sub μ hfin
  have hmin := integrable_min_neg_log_norm_sub μ hm a
  let k : E × E → ℝ := fun z ↦ -Real.log ‖z.1 - z.2‖
  have hk : Integrable k (μ.prod μ) := by
    have h := (hq.add hmin).add (integrable_const a)
    refine h.congr (.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rcases le_total (k z) a with h | h
    · rw [max_eq_right h, min_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, min_eq_right (sub_nonneg.mpr h)]
      ring
  exact hk.neg.congr (.of_forall fun z ↦ by simp [k])

private theorem log_one_add_inv_sq_nonneg (r : ℝ) : 0 ≤ Real.log (1 + (r ^ 2)⁻¹) :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_log_norm_sub_le (x y : E) :
    |Real.log ‖x - y‖| ≤ Real.log (1 + ‖x‖) + Real.log (1 + ‖y‖) +
      Real.log (1 + (‖x - y‖ ^ 2)⁻¹) / 2 := by
  have hA : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
  have hB : 0 ≤ Real.log (1 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
  have hC := log_one_add_inv_sq_nonneg ‖x - y‖
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, norm_zero, Real.log_zero, abs_zero, zero_pow, inv_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    positivity
  have ht : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hu : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos ht
  rw [abs_le]
  constructor
  · have he : -Real.log ‖x - y‖ = Real.log ((‖x - y‖ ^ 2)⁻¹) / 2 := by
      rw [Real.log_inv, Real.log_pow]
      push_cast
      ring
    have hle : Real.log ((‖x - y‖ ^ 2)⁻¹) ≤ Real.log (1 + (‖x - y‖ ^ 2)⁻¹) :=
      Real.log_le_log (inv_pos.mpr hu) (by linarith)
    linarith
  · have h := log_norm_sub_le_log_one_add_add x y
    linarith

private theorem integrable_log_one_add_inv_sq_sub {α : Measure (E × E)} [IsFiniteMeasure α]
    (hlog : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) α) :
    Integrable (fun z : E × E ↦ Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) α := by
  refine ((integrable_const (Real.log 2)).add (hlog.norm.const_mul 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun z ↦ ?_)
  have h₀ := log_one_add_inv_sq_nonneg ‖z.1 - z.2‖
  have h := Real.log_one_add_le_abs_log_add_log_two ((‖z.1 - z.2‖ ^ 2)⁻¹)
  rw [Real.log_inv, abs_neg, Real.log_pow, abs_mul] at h
  rw [Real.norm_eq_abs, abs_of_nonneg h₀]
  push_cast at h
  rw [abs_two] at h
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith

private theorem lintegral_ofReal_log_one_add_inv_sq_sub {α : Measure (E × E)} [SFinite α]
    (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2) :
    ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂α =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t⁻¹ * (1 - Real.exp (-t))) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (-(t * ‖z.1 - z.2‖ ^ 2))) ∂α := by
  have hpt (z : E × E) (hz : z.1 ≠ z.2) :
      ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) =
        ∫⁻ t in Ioi 0, ENNReal.ofReal (t⁻¹ * (1 - Real.exp (-t))) *
          ENNReal.ofReal (Real.exp (-(t * ‖z.1 - z.2‖ ^ 2))) := by
    set u := ‖z.1 - z.2‖ ^ 2
    have hu : 0 < u := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
    have hcongr : EqOn (fun t ↦ ENNReal.ofReal (t⁻¹ * (1 - Real.exp (-t))) *
          ENNReal.ofReal (Real.exp (-(t * u))))
        (fun t ↦ ENNReal.ofReal (t⁻¹ * (Real.exp (-(u * t)) - Real.exp (-((u + 1) * t)))))
        (Ioi 0) := by
      intro t ht
      have ht : 0 < t := ht
      have h₁ : 0 ≤ t⁻¹ * (1 - Real.exp (-t)) :=
        mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
      dsimp only
      rw [← ENNReal.ofReal_mul h₁, show -((u + 1) * t) = -(t * u) + -t by ring, Real.exp_add,
        show -(u * t) = -(t * u) by ring]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (Real.integrableOn_inv_mul_exp_neg_mul_sub hu
        (by linarith)), Real.integral_Ioi_inv_mul_exp_neg_mul_sub hu (by linarith),
      add_div, div_self hu.ne', one_div]
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ ?_)
      have ht : 0 < t := ht
      exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))
  rw [lintegral_congr_ae (hdiag.mono fun z hz ↦ hpt z hz), lintegral_lintegral_swap
    (Measurable.aemeasurable (by fun_prop))]
  refine lintegral_congr fun t ↦ ?_
  exact lintegral_const_mul _ (by fun_prop)

private theorem two_mul_lintegral_ofReal_log_one_add_inv_sq_sub_le (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    2 * ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂μ.prod ν ≤
      (∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂μ.prod μ) +
        ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂ν.prod ν := by
  have hexp (α : Measure (E × E)) [IsFiniteMeasure α] (t : ℝ) (ht : 0 ≤ t) :
      ∫⁻ z, ENNReal.ofReal (Real.exp (-(t * ‖z.1 - z.2‖ ^ 2))) ∂α =
        ENNReal.ofReal (∫ z, Real.exp (-(t * ‖z.1 - z.2‖ ^ 2)) ∂α) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq_norm_sub α ht)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  rw [← lintegral_add_measure,
    lintegral_ofReal_log_one_add_inv_sq_sub (Measure.ae_fst_ne_snd_prod μ ν),
    lintegral_ofReal_log_one_add_inv_sq_sub
      (ae_add_measure_iff.2 ⟨Measure.ae_fst_ne_snd_prod μ μ, Measure.ae_fst_ne_snd_prod ν ν⟩),
    ← lintegral_const_mul' 2 _ (by simp)]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ ?_))
  have ht : 0 < t := ht
  rw [mul_left_comm]
  gcongr
  have hG := integral_norm_charFun_sub_sq_stdGaussian (μ := μ) (ν := ν) ht.le
  have hD : 0 ≤ ∫ ξ, ‖charFun μ (√(2 * t) • ξ) - charFun ν (√(2 * t) • ξ)‖ ^ 2
      ∂stdGaussian E := integral_nonneg fun ξ ↦ sq_nonneg _
  rw [lintegral_add_measure, hexp _ t ht.le, hexp _ t ht.le, hexp _ t ht.le,
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem integrable_log_norm_sub_prod (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (hmμ : Integrable (fun x ↦ Real.log (1 + ‖x‖)) μ)
    (hmν : Integrable (fun x ↦ Real.log (1 + ‖x‖)) ν)
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod ν) := by
  let L : E × E → ℝ := fun z ↦ Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)
  have hL0 (z : E × E) : 0 ≤ L z := log_one_add_inv_sq_nonneg _
  have hself (ρ : Measure E) [IsFiniteMeasure ρ]
      (hρ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ρ.prod ρ)) :
      ∫⁻ z, ENNReal.ofReal (L z) ∂ρ.prod ρ < ∞ :=
    (hasFiniteIntegral_iff_ofReal (.of_forall hL0)).1
      (integrable_log_one_add_inv_sq_sub hρ).2
  have hcross : ∫⁻ z, ENNReal.ofReal (L z) ∂μ.prod ν < ∞ := by
    have h2 := two_mul_lintegral_ofReal_log_one_add_inv_sq_sub_le μ ν
    rw [two_mul] at h2
    exact (le_add_right le_rfl).trans_lt
      (h2.trans_lt (ENNReal.add_lt_top.2 ⟨hself μ hμ, hself ν hν⟩))
  have hLint : Integrable L (μ.prod ν) :=
    ⟨Measurable.aestronglyMeasurable (by fun_prop),
      (hasFiniteIntegral_iff_ofReal (.of_forall hL0)).2 hcross⟩
  refine (((hmμ.comp_fst ν).add ((hmν.comp_snd μ).add (hLint.div_const 2))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun z ↦ ?_))
  rw [Real.norm_eq_abs]
  have := abs_log_norm_sub_le z.1 z.2
  simp only [Pi.add_apply, L]
  linarith

/-- For two probability measures with logarithmic moments and finite self-interactions, the
logarithmic mutual interaction is the Bochner integral of `-log ‖x - y‖`. -/
theorem gasMutualInteraction_eq_integral_of_zero (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmμ : Integrable (fun x ↦ Real.log (1 + ‖x‖)) μ)
    (hmν : Integrable (fun x ↦ Real.log (1 + ‖x‖)) ν)
    (hμf : gasInteraction 0 μ < ⊤) (hνf : gasInteraction 0 ν < ⊤) :
    gasMutualInteraction 0 μ ν =
      ((∫ z : E × E, -Real.log ‖z.1 - z.2‖ ∂μ.prod ν : ℝ) : EReal) := by
  let _ := nullSingletonClass_of_gasInteraction_zero_lt_top μ hμf
  let _ := nullSingletonClass_of_gasInteraction_zero_lt_top ν hνf
  have hμ := integrable_log_norm_sub_self μ hmμ hμf
  have hν := integrable_log_norm_sub_self ν hmν hνf
  have hcross := integrable_log_norm_sub_prod μ ν hmμ hmν hμ hν
  rw [gasMutualInteraction_def]
  apply truncatedIntegral_eq_integral hcross.neg
  filter_upwards [Measure.ae_fst_ne_snd_prod μ ν] with z hz
  rw [gasKernel_zero_apply_of_ne_zero (sub_ne_zero.mpr hz)]
  simp only [Pi.neg_apply]

/-- The self-interaction at exponent zero as a Bochner integral. -/
theorem gasInteraction_eq_integral_of_zero (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x ↦ Real.log (1 + ‖x‖)) μ) (hμf : gasInteraction 0 μ < ⊤) :
    gasInteraction 0 μ =
      ((∫ z : E × E, -Real.log ‖z.1 - z.2‖ ∂μ.prod μ : ℝ) : EReal) := by
  simpa only [gasMutualInteraction_self] using
    gasMutualInteraction_eq_integral_of_zero μ μ hm hm hμf hμf

/-- The difference interaction at exponent zero as the real combination of the three Bochner
integrals. -/
theorem gasInteractionDiff_eq_integral_of_zero (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmμ : Integrable (fun x ↦ Real.log (1 + ‖x‖)) μ)
    (hmν : Integrable (fun x ↦ Real.log (1 + ‖x‖)) ν)
    (hμf : gasInteraction 0 μ < ⊤) (hνf : gasInteraction 0 ν < ⊤) :
    gasInteractionDiff 0 μ ν =
      (((∫ z : E × E, -Real.log ‖z.1 - z.2‖ ∂μ.prod μ) +
        (∫ z : E × E, -Real.log ‖z.1 - z.2‖ ∂ν.prod ν) -
        2 * ∫ z : E × E, -Real.log ‖z.1 - z.2‖ ∂μ.prod ν : ℝ) : EReal) := by
  rw [gasInteractionDiff_def, ← gasMutualInteraction_self 0 μ,
    ← gasMutualInteraction_self 0 ν, gasMutualInteraction_eq_integral_of_zero μ μ hmμ hmμ hμf hμf,
    gasMutualInteraction_eq_integral_of_zero ν ν hmν hmν hνf hνf,
    gasMutualInteraction_eq_integral_of_zero μ ν hmμ hmν hμf hνf]
  have hmul (x : ℝ) : (2 : EReal) * (x : EReal) = ((2 * x : ℝ) : EReal) := by norm_cast
  rw [hmul, ← EReal.coe_add, ← EReal.coe_sub]

open RieszGasKernel in
private theorem integrableOn_and_two_mul_integral_gasKernel_zero (ρ σ : Measure E)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] [NullSingletonClass σ]
    (hk : Integrable (fun z : E × E ↦ (gasKernel 0 (z.1 - z.2)).toReal) (ρ.prod σ)) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * ((∫ z : E × E,
        Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂ρ.prod σ) - Real.exp (-(Real.pi * t))))
      (Ioi 0) ∧
    2 * (∫ z : E × E, (gasKernel 0 (z.1 - z.2)).toReal ∂ρ.prod σ) =
      ∫ t in Ioi (0 : ℝ), t⁻¹ * ((∫ z : E × E,
        Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂ρ.prod σ) - Real.exp (-(Real.pi * t))) := by
  let sub : E × E → E := fun z ↦ z.1 - z.2
  let η : Measure E := (ρ.prod σ).map sub
  have hsub : Measurable sub := by fun_prop
  have hmap (f : E → ℝ) (hf : Measurable f) : ∫ w, f w ∂η = ∫ z, f (sub z) ∂ρ.prod σ :=
    integral_map hsub.aemeasurable hf.aestronglyMeasurable
  have hp0 : ∀ᵐ w ∂η, w ≠ 0 := by
    simp only [η]
    exact (ae_map_iff hsub.aemeasurable (p := fun w ↦ w ≠ 0)
      (measurableSet_singleton (0 : E)).compl).2
        ((Measure.ae_fst_ne_snd_prod ρ σ).mono fun z hz ↦ sub_ne_zero.mpr hz)
  have hp : ∀ᵐ w ∂η, (1 : ℝ) ≠ 0 → w ≠ 0 := hp0.mono fun w hw _ ↦ hw
  have hk' : Integrable (fun w ↦ (gasKernel 0 w).toReal) η :=
    (integrable_map_measure (measurable_gasKernel 0).ereal_toReal.aestronglyMeasurable
      hsub.aemeasurable).2 (by simpa [Function.comp_def, sub] using hk)
  have hg : Integrable (fun w ↦ (gasKernel 0 w).toReal • (1 : ℝ)) η := by simpa using hk'
  have hformula := gaussianConstant_smul_integral_gasKernel_smul_sub_gaussianOffset
    (s := 0) (μ := η) (f := fun _ ↦ (1 : ℝ)) (by norm_num) (fun _ ↦ hp) hg
      (fun _ ↦ integrable_const 1)
  have hformula0 : 2 * (∫ w, (gasKernel 0 w).toReal ∂η) =
      ∫ t in Ioi (0 : ℝ), t⁻¹ * ((∫ w, Real.exp (-(Real.pi * ‖w‖ ^ 2 * t)) ∂η) -
        Real.exp (-(Real.pi * t)) * ∫ _, (1 : ℝ) ∂η) := by
    simpa only [gaussianConstant_zero, gaussianOffset_zero, zero_div, zero_sub,
      Real.rpow_neg_one, smul_eq_mul, mul_one] using hformula
  have hformula' : 2 * (∫ z : E × E, (gasKernel 0 (z.1 - z.2)).toReal ∂ρ.prod σ) =
      ∫ t in Ioi (0 : ℝ), t⁻¹ * ((∫ z : E × E,
        Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂ρ.prod σ) - Real.exp (-(Real.pi * t))) := by
    rw [← hmap (fun w ↦ (gasKernel 0 w).toReal) (by fun_prop)]
    rw [hformula0]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hmap (fun w ↦ Real.exp (-(Real.pi * ‖w‖ ^ 2 * t))) (by fun_prop),
      hmap (fun _ ↦ (1 : ℝ)) measurable_const]
    simp only [sub, integral_const, probReal_univ, one_smul, mul_one]
  refine ⟨?_, hformula'⟩
  have hjoint := integrable_compensatedGaussian_smul (s := 0) (μ := η)
    (f := fun _ ↦ (1 : ℝ)) (by norm_num) (fun _ ↦ hp) hg
  refine IntegrableOn.congr_fun hjoint.integral_prod_right (fun t ht ↦ ?_) measurableSet_Ioi
  have ht : 0 < t := ht
  have hexp : Integrable (fun w ↦ Real.exp (-(Real.pi * ‖w‖ ^ 2 * t))) η :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) ht.le)))
  simp only [Function.uncurry_apply_pair, compensatedGaussian_zero, smul_eq_mul, mul_one]
  simp_rw [integral_const_mul]
  rw [integral_sub hexp (integrable_const _),
    hmap (fun w ↦ Real.exp (-(Real.pi * ‖w‖ ^ 2 * t))) (by fun_prop),
    hmap (fun _ ↦ Real.exp (-(Real.pi * t))) measurable_const]
  simp only [sub, integral_const, probReal_univ, one_smul]

private theorem gaussian_scale_nonneg (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (t : ℝ) (ht : 0 < t) :
    0 ≤ t⁻¹ * ((∫ z : E × E, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂μ.prod μ) -
        Real.exp (-(Real.pi * t))) +
      t⁻¹ * ((∫ z : E × E, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂ν.prod ν) -
        Real.exp (-(Real.pi * t))) -
      2 * (t⁻¹ * ((∫ z : E × E, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂μ.prod ν) -
        Real.exp (-(Real.pi * t)))) := by
  have hG := integral_norm_charFun_sub_sq_stdGaussian (μ := μ) (ν := ν)
    (c := Real.pi * t) (mul_nonneg Real.pi_pos.le ht.le)
  have hG' : (∫ ξ, ‖charFun μ (√(2 * (Real.pi * t)) • ξ) -
        charFun ν (√(2 * (Real.pi * t)) • ξ)‖ ^ 2 ∂stdGaussian E) =
      (∫ z : E × E, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂μ.prod μ) +
        (∫ z : E × E, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂ν.prod ν) -
      2 * ∫ z : E × E, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂μ.prod ν := by
    simpa only [mul_right_comm] using hG
  have hchar : 0 ≤ ∫ ξ, ‖charFun μ (√(2 * (Real.pi * t)) • ξ) -
      charFun ν (√(2 * (Real.pi * t)) • ξ)‖ ^ 2 ∂stdGaussian E :=
    integral_nonneg fun ξ ↦ sq_nonneg _
  calc
    _ = t⁻¹ * ((∫ z : E × E, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂μ.prod μ) +
        (∫ z : E × E, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂ν.prod ν) -
        2 * ∫ z : E × E, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂μ.prod ν) := by
      ring
    _ = t⁻¹ * ∫ ξ, ‖charFun μ (√(2 * (Real.pi * t)) • ξ) -
        charFun ν (√(2 * (Real.pi * t)) • ξ)‖ ^ 2 ∂stdGaussian E := by rw [hG']
    _ ≥ 0 := mul_nonneg (inv_nonneg.mpr ht.le) hchar

private theorem integral_gasKernel_zero_diff_nonneg (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (hkμ : Integrable (fun z : E × E ↦ (gasKernel 0 (z.1 - z.2)).toReal) (μ.prod μ))
    (hkν : Integrable (fun z : E × E ↦ (gasKernel 0 (z.1 - z.2)).toReal) (ν.prod ν))
    (hkc : Integrable (fun z : E × E ↦ (gasKernel 0 (z.1 - z.2)).toReal) (μ.prod ν)) :
    0 ≤ (∫ z : E × E, (gasKernel 0 (z.1 - z.2)).toReal ∂μ.prod μ) +
      (∫ z : E × E, (gasKernel 0 (z.1 - z.2)).toReal ∂ν.prod ν) -
      2 * ∫ z : E × E, (gasKernel 0 (z.1 - z.2)).toReal ∂μ.prod ν := by
  obtain ⟨hiμ, hμ⟩ := integrableOn_and_two_mul_integral_gasKernel_zero μ μ hkμ
  obtain ⟨hiν, hν⟩ := integrableOn_and_two_mul_integral_gasKernel_zero ν ν hkν
  obtain ⟨hic, hc⟩ := integrableOn_and_two_mul_integral_gasKernel_zero μ ν hkc
  let A := ∫ z : E × E, (gasKernel 0 (z.1 - z.2)).toReal ∂μ.prod μ
  let B := ∫ z : E × E, (gasKernel 0 (z.1 - z.2)).toReal ∂ν.prod ν
  let C := ∫ z : E × E, (gasKernel 0 (z.1 - z.2)).toReal ∂μ.prod ν
  let Rμ : ℝ → ℝ := fun t ↦ t⁻¹ * ((∫ z : E × E,
    Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂μ.prod μ) - Real.exp (-(Real.pi * t)))
  let Rν : ℝ → ℝ := fun t ↦ t⁻¹ * ((∫ z : E × E,
    Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂ν.prod ν) - Real.exp (-(Real.pi * t)))
  let Rc : ℝ → ℝ := fun t ↦ t⁻¹ * ((∫ z : E × E,
    Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 * t)) ∂μ.prod ν) - Real.exp (-(Real.pi * t)))
  have hdiff : 2 * (A + B - 2 * C) =
      ∫ t in Ioi (0 : ℝ), (Rμ + Rν - fun t ↦ 2 * Rc t) t := by
    rw [integral_sub' (hiμ.add hiν) (hic.const_mul 2), integral_add' hiμ hiν,
      integral_const_mul]
    dsimp only [A, B, C, Rμ, Rν, Rc] at hμ hν hc ⊢
    linarith
  have hnonneg : 0 ≤ ∫ t in Ioi (0 : ℝ), (Rμ + Rν - fun t ↦ 2 * Rc t) t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    change 0 ≤ Rμ t + Rν t - 2 * Rc t
    exact gaussian_scale_nonneg μ ν t ht
  change 0 ≤ A + B - 2 * C
  linarith

/-- Conditional positive definiteness of the logarithmic gas kernel. -/
theorem gasInteractionDiff_nonneg_of_zero (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmμ : Integrable (fun x ↦ Real.log (1 + ‖x‖)) μ)
    (hmν : Integrable (fun x ↦ Real.log (1 + ‖x‖)) ν)
    (hμf : gasInteraction 0 μ < ⊤) (hνf : gasInteraction 0 ν < ⊤) :
    0 ≤ gasInteractionDiff 0 μ ν := by
  let _ := nullSingletonClass_of_gasInteraction_zero_lt_top μ hμf
  let _ := nullSingletonClass_of_gasInteraction_zero_lt_top ν hνf
  have hμlog := integrable_log_norm_sub_self μ hmμ hμf
  have hνlog := integrable_log_norm_sub_self ν hmν hνf
  have hcrosslog := integrable_log_norm_sub_prod μ ν hmμ hmν hμlog hνlog
  have hkμ : Integrable (fun z : E × E ↦ (gasKernel 0 (z.1 - z.2)).toReal) (μ.prod μ) :=
    hμlog.neg.congr (.of_forall fun z ↦ by simp)
  have hkν : Integrable (fun z : E × E ↦ (gasKernel 0 (z.1 - z.2)).toReal) (ν.prod ν) :=
    hνlog.neg.congr (.of_forall fun z ↦ by simp)
  have hkc : Integrable (fun z : E × E ↦ (gasKernel 0 (z.1 - z.2)).toReal) (μ.prod ν) :=
    hcrosslog.neg.congr (.of_forall fun z ↦ by simp)
  rw [gasInteractionDiff_eq_integral_of_zero μ ν hmμ hmν hμf hνf]
  exact EReal.coe_nonneg.mpr (by
    simpa only [toReal_gasKernel_zero] using integral_gasKernel_zero_diff_nonneg μ ν hkμ hkν hkc)

/-- Conditional positive definiteness for `-2 < s < finrank ℝ E`. The positive case is the Riesz
energy principle rescaled by `s⁻¹`; the logarithmic case is proved by Gaussian superposition. -/
theorem gasInteractionDiff_nonneg {s : ℝ} (hs : IsRieszExponent (finrank ℝ E) s)
    {μ ν : Measure E} (hμ : HasGasMoment s μ) (hν : HasGasMoment s ν)
    (hμf : gasInteraction s μ < ⊤) (hνf : gasInteraction s ν < ⊤) :
    0 ≤ gasInteractionDiff s μ ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · exact hμ.gasInteractionDiff_nonneg_of_neg hν hs.neg_two_lt hs0
  · exact gasInteractionDiff_nonneg_of_zero μ ν
      (hasGasMoment_zero_iff.mp hμ).2 (hasGasMoment_zero_iff.mp hν).2 hμf hνf
  · exact gasInteractionDiff_nonneg_of_pos hs0 hs.lt hμf hνf

end LogarithmicExponent

end TauCeti
