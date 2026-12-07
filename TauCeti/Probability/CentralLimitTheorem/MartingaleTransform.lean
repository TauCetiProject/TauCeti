/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.CentralLimitTheorem.ConditionalVariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation

/-!
# The central limit theorem for martingale transforms

Let `ξ 0, ξ 1, …` be bounded centred random variables, each `ξ j` measurable for `ℱ (j + 1)` and
independent of `ℱ j`, and let `H 0, H 1, …` be bounded predictable factors, `H j` measurable for
`ℱ j`. The products `H j * ξ j` are bounded martingale differences for `ℱ` whose conditional
variances are `E[(ξ j) ^ 2] (H j) ^ 2`. Hence, if the averages
`n⁻¹ ∑_{j < n} E[(ξ j) ^ 2] (H j) ^ 2` tend in probability to a constant `σ² ≥ 0`, the martingale
transform `n^{-1/2} ∑_{j < n} H j ξ j` converges in law to the centred Gaussian law `N(0, σ²)`
(`TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_mul_of_indep`).

The basic case is that of signs, `|ξ j| = 1` with mean `0`: then the conditional variances are
`(H j) ^ 2` and the condition reads `n⁻¹ ∑_{j < n} (H j) ^ 2 → σ²` in probability
(`TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_mul_of_indep_of_abs_eq_one`). For an
independent sequence of signs and its natural filtration this is the central limit theorem for
the gains `∑_{j < n} H j ξ (j + 1)` of a bounded betting strategy that stakes `H j`, chosen after
seeing `ξ 0, …, ξ j`, on the next sign
(`TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_mul_succ_of_iIndepFun`). Constant
stakes `H j = 1` give the de Moivre–Laplace theorem for `n^{-1/2} ∑_{j < n} ξ (j + 1)`. The limit
is not a mixture of Gaussian laws even though the stakes are random, because the averages of their
squares are required to converge to a constant.

These are applications of the martingale central limit theorem for bounded martingale
differences, `TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_of_condVar_of_abs_le`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  §8.2 (Theorem 8.2.8).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The central limit theorem for martingale transforms.** Let `ξ j` be `ℱ (j + 1)`-measurable,
independent of `ℱ j`, centred and bounded by `C`, and let `H j` be `ℱ j`-measurable and bounded by
`B`. If the averages `n⁻¹ ∑_{j < n} E[(ξ j) ^ 2] (H j) ^ 2` of the conditional variances of the
products `H j * ξ j` tend in probability to a constant `σ² ≥ 0`, then
`n^{-1/2} ∑_{j < n} H j ξ j` converges in law to any random variable `Z` with law `N(0, σ²)`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_mul_of_indep [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {H ξ : ℕ → Ω → ℝ} (hH : ∀ j, StronglyMeasurable[ℱ j] (H j))
    (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hindep : ∀ j, Indep (MeasurableSpace.comap (ξ j) inferInstance) (ℱ j) μ)
    (hmean : ∀ j, μ[ξ j] = 0) {B C : ℝ} (hHB : ∀ j, ∀ᵐ ω ∂μ, |H j ω| ≤ B)
    (hξC : ∀ j, ∀ᵐ ω ∂μ, |ξ j ω| ≤ C) (σ2 : ℝ≥0)
    (hV : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, μ[fun ω ↦ ξ j ω ^ 2] * H j ω ^ 2) atTop
      (fun _ ↦ (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ * ∑ j ∈ range n, H j ω * ξ j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  have hξm (j : ℕ) : Measurable (ξ j) := ((hξ j).mono (ℱ.le _)).measurable
  -- A function of `ξ j` has constant conditional expectation given `ℱ j`.
  have hcond (j : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
      μ[fun ω ↦ φ (ξ j ω) | ℱ j] =ᵐ[μ] fun _ ↦ μ[fun ω ↦ φ (ξ j ω)] :=
    condExp_indep_eq (hξm j).comap_le (ℱ.le j)
      (hφ.comp (comap_measurable (ξ j))).stronglyMeasurable (hindep j)
  have hξint (j : ℕ) : Integrable (ξ j) μ :=
    .of_bound (hξm j).aestronglyMeasurable C ((hξC j).mono fun ω hω ↦ by rwa [Real.norm_eq_abs])
  have hξ2int (j : ℕ) : Integrable (fun ω ↦ ξ j ω ^ 2) μ :=
    .of_bound ((hξm j).pow_const 2).aestronglyMeasurable (C ^ 2) ((hξC j).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  -- Pulling out the `ℱ j`-measurable factor, `E[H j ξ j | ℱ j] = H j E[ξ j] = 0` and
  -- `E[(H j ξ j) ^ 2 | ℱ j] = E[(ξ j) ^ 2] (H j) ^ 2`.
  have hmds (j : ℕ) : μ[fun ω ↦ H j ω * ξ j ω | ℱ j] =ᵐ[μ] 0 := by
    filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le j) (hH j) (hξint j) B
      ((hHB j).mono fun ω hω ↦ by rwa [Real.norm_eq_abs]), hcond j (φ := fun x ↦ x) measurable_id]
      with ω h₁ h₂
    rw [← Pi.mul_def, h₁, Pi.mul_apply, h₂, hmean j, mul_zero, Pi.zero_apply]
  have hvar (j : ℕ) :
      μ[fun ω ↦ (H j ω * ξ j ω) ^ 2 | ℱ j] =ᵐ[μ] fun ω ↦ μ[fun ω ↦ ξ j ω ^ 2] * H j ω ^ 2 := by
    have hsq : (fun ω ↦ (H j ω * ξ j ω) ^ 2) = H j ^ 2 * fun ω ↦ ξ j ω ^ 2 := by
      ext ω
      simp only [Pi.mul_apply, Pi.pow_apply, mul_pow]
    rw [hsq]
    filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le j) ((hH j).pow 2) (hξ2int j)
      (B ^ 2) ((hHB j).mono fun ω hω ↦ by
        rw [Pi.pow_apply, Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2),
      hcond j (φ := fun x ↦ x ^ 2) (by fun_prop)] with ω h₁ h₂
    rw [h₁, Pi.mul_apply, h₂, mul_comm, Pi.pow_apply]
  refine tendstoInDistribution_inv_sqrt_mul_sum_of_condVar_of_abs_le
    (X := fun j ω ↦ H j ω * ξ j ω) (fun j ↦ ((hH j).mono (ℱ.mono j.le_succ)).mul (hξ j)) hmds
    (B * C) (fun j ↦ (hHB j).mp ((hξC j).mono fun ω hξω hHω ↦ ?_)) σ2
    (hV.congr_left fun n ↦ ?_) hZ
  · rw [abs_mul]
    exact mul_le_mul hHω hξω (abs_nonneg _) ((abs_nonneg _).trans hHω)
  · filter_upwards [ae_all_iff.2 hvar] with ω hω
    simp only [hω]

/-- **The central limit theorem for martingale transforms of signs.** Let `ξ j` be
`ℱ (j + 1)`-measurable, independent of `ℱ j`, centred, with `|ξ j| = 1`, and let `H j` be
`ℱ j`-measurable and bounded. If the averages `n⁻¹ ∑_{j < n} (H j) ^ 2` tend in probability to a
constant `σ² ≥ 0`, then `n^{-1/2} ∑_{j < n} H j ξ j` converges in law to any random variable `Z`
with law `N(0, σ²)`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_mul_of_indep_of_abs_eq_one
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {H ξ : ℕ → Ω → ℝ}
    (hH : ∀ j, StronglyMeasurable[ℱ j] (H j)) (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hindep : ∀ j, Indep (MeasurableSpace.comap (ξ j) inferInstance) (ℱ j) μ)
    (hmean : ∀ j, μ[ξ j] = 0) (hsign : ∀ j, ∀ᵐ ω ∂μ, |ξ j ω| = 1) {B : ℝ}
    (hHB : ∀ j, ∀ᵐ ω ∂μ, |H j ω| ≤ B) (σ2 : ℝ≥0)
    (hV : TendstoInMeasure μ (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, H j ω ^ 2) atTop
      (fun _ ↦ (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ * ∑ j ∈ range n, H j ω * ξ j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  have hsq (j : ℕ) : μ[fun ω ↦ ξ j ω ^ 2] = 1 := by
    rw [integral_congr_ae ((hsign j).mono fun ω hω ↦ by
      rw [← sq_abs, hω, one_pow])]
    simp
  refine tendstoInDistribution_inv_sqrt_mul_sum_mul_of_indep hH hξ hindep hmean hHB
    (fun j ↦ (hsign j).mono fun ω hω ↦ hω.le) σ2 ?_ hZ
  simpa only [hsq, one_mul] using hV

/-- **The central limit theorem for betting on independent signs.** Let `ξ 0, ξ 1, …` be
independent, with `ξ (j + 1)` centred and `|ξ (j + 1)| = 1`, and let the stake `H j` be bounded and
measurable for the σ-algebra generated by `ξ 0, …, ξ j`. If the averages `n⁻¹ ∑_{j < n} (H j) ^ 2`
tend in probability to a constant `σ² ≥ 0`, then the normalized gains
`n^{-1/2} ∑_{j < n} H j ξ (j + 1)` converge in law to any random variable `Z` with law
`N(0, σ²)`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_mul_succ_of_iIndepFun [IsProbabilityMeasure μ]
    {H ξ : ℕ → Ω → ℝ}
    (hξm : ∀ j, StronglyMeasurable (ξ j)) (hind : iIndepFun ξ μ)
    (hmean : ∀ j, μ[ξ (j + 1)] = 0) (hsign : ∀ j, ∀ᵐ ω ∂μ, |ξ (j + 1) ω| = 1)
    (hH : ∀ j, StronglyMeasurable[Filtration.natural ξ hξm j] (H j)) {B : ℝ}
    (hHB : ∀ j, ∀ᵐ ω ∂μ, |H j ω| ≤ B) (σ2 : ℝ≥0)
    (hV : TendstoInMeasure μ (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, H j ω ^ 2) atTop
      (fun _ ↦ (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ * ∑ j ∈ range n, H j ω * ξ (j + 1) ω) atTop Z
      (fun _ ↦ μ) μ' :=
  tendstoInDistribution_inv_sqrt_mul_sum_mul_of_indep_of_abs_eq_one
    (ξ := fun j ↦ ξ (j + 1)) hH (fun j ↦ Filtration.stronglyAdapted_natural hξm (j + 1))
    (fun j ↦ hind.indep_comap_natural_of_lt hξm j.lt_succ_self) hmean hsign hHB σ2 hV hZ

end MeasureTheory

end TauCeti
