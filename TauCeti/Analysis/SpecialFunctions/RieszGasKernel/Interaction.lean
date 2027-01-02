/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Truncation
import TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Integral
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
of two such measures of equal mass is nonnegative for `-2 < s < 0`, by conditional positive
definiteness of the gas kernel. This is the convexity input for growing Riesz kernels.

For the logarithmic exponent `s = 0`, finite measures with no atoms whose pair logarithm is
integrable against their square have finite real interactions. On a finite-dimensional real inner
product space, the interaction of the difference of two such measures of equal mass is
nonnegative, and it vanishes only when the measures agree, by conditional strict positive
definiteness of the logarithmic kernel.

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
* `TauCeti.gasInteractionDiff_nonneg_of_neg`: conditional positive definiteness for `-2 < s < 0`
  on finite-dimensional real inner product spaces.
* `TauCeti.gasMutualInteraction_zero_eq_integral`, `TauCeti.gasInteraction_zero_eq_integral` and
  `TauCeti.gasInteractionDiff_zero_eq_integral`: the logarithmic interactions as Bochner integrals.
* `TauCeti.gasInteractionDiff_zero_nonneg` and `TauCeti.gasInteractionDiff_zero_eq_zero_iff`:
  conditional strict positive definiteness for `s = 0` on finite-dimensional real inner product
  spaces.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, Lemma 2.1 and
  Remark 2.3.
* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, Theorem 4.4.8.
-/

public section

noncomputable section

open MeasureTheory Set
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

section LogarithmicExponent

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- For finite measures `μ` and `ν`, with `ν` giving no mass to points and the pair logarithm
integrable against `μ ⊗ ν`, the truncated logarithmic mutual interaction is the Bochner integral
of `-log ‖x - y‖`. -/
theorem gasMutualInteraction_zero_eq_integral (μ ν : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass ν]
    (h : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod ν)) :
    gasMutualInteraction 0 μ ν = ((-∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν : ℝ) : EReal) := by
  rw [gasMutualInteraction_def, ← integral_neg]
  refine truncatedIntegral_eq_integral h.neg ?_
  filter_upwards [Measure.ae_fst_ne_snd_prod μ ν] with z hz
  rw [gasKernel_zero_apply_of_ne_zero (sub_ne_zero.2 hz)]

/-- For a finite measure `μ` giving no mass to points, with the pair logarithm integrable against
`μ ⊗ μ`, the truncated logarithmic self-interaction is the Bochner integral of
`-log ‖x - y‖`. -/
theorem gasInteraction_zero_eq_integral (μ : Measure E) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (h : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ)) :
    gasInteraction 0 μ = ((-∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ : ℝ) : EReal) := by
  simpa only [gasMutualInteraction_self] using gasMutualInteraction_zero_eq_integral μ μ h

end LogarithmicExponent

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

variable {μ ν : Measure E}

/-- For finite measures `μ` and `ν` on a finite-dimensional real inner product space, giving no
mass to points and with pair logarithms integrable against `μ ⊗ μ` and `ν ⊗ ν`, the logarithmic
difference interaction is the real combination
`2 ∫∫ log ‖x - y‖ dμ dν - ∫∫ log ‖x - y‖ dμ dμ - ∫∫ log ‖x - y‖ dν dν`. -/
theorem gasInteractionDiff_zero_eq_integral [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    gasInteractionDiff 0 μ ν =
      ((2 * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν) - (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) -
        ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν : ℝ) : EReal) := by
  rw [gasInteractionDiff_def, gasInteraction_zero_eq_integral μ hμ,
    gasInteraction_zero_eq_integral ν hν,
    gasMutualInteraction_zero_eq_integral μ ν (integrable_log_norm_sub_prod hμ hν),
    ← EReal.coe_add, (by norm_cast : (2 : EReal) = ((2 : ℝ) : EReal)), ← EReal.coe_mul,
    ← EReal.coe_sub]
  congr 1
  ring

/-- **Conditional positive definiteness for `s = 0`.** On a finite-dimensional real inner product
space, the logarithmic difference interaction of two finite measures of equal mass, giving no mass
to points and with pair logarithms integrable against `μ ⊗ μ` and `ν ⊗ ν`, is nonnegative. -/
theorem gasInteractionDiff_zero_nonneg [IsFiniteMeasure μ] [NullSingletonClass μ]
    [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    0 ≤ gasInteractionDiff 0 μ ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  rw [gasInteractionDiff_zero_eq_integral hμ hν, EReal.coe_nonneg]
  linarith [integral_log_norm_sub_add_le hmass hμ hν]

/-- **Conditional strict positive definiteness for `s = 0`.** On a finite-dimensional real inner
product space, the logarithmic difference interaction of two finite measures of equal mass, giving
no mass to points and with pair logarithms integrable against `μ ⊗ μ` and `ν ⊗ ν`, vanishes only
when `μ = ν`. -/
theorem gasInteractionDiff_zero_eq_zero_iff [IsFiniteMeasure μ] [NullSingletonClass μ]
    [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    gasInteractionDiff 0 μ ν = 0 ↔ μ = ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  rw [gasInteractionDiff_zero_eq_integral hμ hν, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
    ← integral_log_norm_sub_add_eq_iff hmass hμ hν]
  constructor <;> intro h <;> linarith

end PositiveDefinite

end TauCeti
