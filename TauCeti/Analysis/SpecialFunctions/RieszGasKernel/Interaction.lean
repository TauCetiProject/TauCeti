/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Truncation
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Integral
import TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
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

The logarithmic development generalizes and reuses
`TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic`, in particular its singular-logarithm
representation `MeasureTheory.lintegral_ofReal_log_one_add_inv_sq_sub` and mixed-integrability
argument `MeasureTheory.integrable_log_abs_sub_prod`. The Gaussian representation follows the
proof of Anderson–Guionnet–Zeitouni, Lemma 2.6.2, as in that development.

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
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*,
  proof of Lemma 2.6.2, for the Gaussian representation of the logarithm.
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

private theorem integrable_log_norm_sub_self (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x ↦ Real.log (1 + ‖x‖)) μ)
    (hfin : gasInteraction 0 μ < ⊤) :
    Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ) := by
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
  have hk : Integrable (fun z : E × E ↦
      ((gasKernel 0 (z.1 - z.2) - a).toENNReal).toReal) (μ.prod μ) :=
    integrable_toReal_of_lintegral_ne_top (by fun_prop) hlin
  have hlower : Integrable (fun z : E × E ↦
      -(Real.log (1 + ‖z.1‖) + Real.log (1 + ‖z.2‖))) (μ.prod μ) :=
    ((hm.comp_fst μ).add (hm.comp_snd μ)).neg
  have hupper : Integrable (fun z : E × E ↦
      ((gasKernel 0 (z.1 - z.2) - a).toENNReal).toReal + a) (μ.prod μ) :=
    hk.add (integrable_const a)
  have hlog : Integrable (fun z : E × E ↦ -Real.log ‖z.1 - z.2‖) (μ.prod μ) := by
    refine integrable_of_le_of_le
      ((Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).neg.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_) ?_ hlower hupper
    · dsimp only [Pi.neg_apply]
      have h := log_norm_sub_le_log_one_add_add z.1 z.2
      linarith
    · filter_upwards [hdiag] with z hz
      rw [gasKernel_zero_apply_of_ne_zero (sub_ne_zero.mpr hz), ← EReal.coe_sub,
        EReal.real_coe_toENNReal, ENNReal.toReal_ofReal']
      rcases le_total (-Real.log ‖z.1 - z.2‖) a with h | h
      · rw [max_eq_right (sub_nonpos.mpr h)]
        simpa only [zero_add] using h
      · rw [max_eq_left (sub_nonneg.mpr h)]
        linarith
  exact hlog.neg.congr (.of_forall fun z ↦ by simp)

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
  have hcross := MeasureTheory.integrable_log_norm_sub_prod μ ν hμ hν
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
  rw [gasInteractionDiff_eq_integral_of_zero μ ν hmμ hmν hμf hνf]
  have h := MeasureTheory.integral_log_norm_sub_add_le (μ := μ) (ν := ν) (by simp) hμlog hνlog
  exact EReal.coe_nonneg.mpr (by simp only [integral_neg]; linarith)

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
