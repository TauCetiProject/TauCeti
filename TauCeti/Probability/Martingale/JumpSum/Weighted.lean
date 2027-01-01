/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.Stieltjes.Doleans
import TauCeti.Probability.Martingale.SquareIntegrable.DoleansMeasure
import TauCeti.Probability.Process.Jump.Weighted

/-!
# The weighted Bessel inequality for the jumps of a martingale

Let `M` be a martingale with values in a Hilbert space and with square-integrable values, indexed by
a second countable linear order with a least element, with right-continuous paths which have left
values `M' s ω`. Let `A` have nondecreasing right-continuous paths and be such that `‖M‖² - A` is a
martingale, for example the predictable quadratic variation of `M`. For every predictable process
`V`,

`E[∑ s ∈ (⊥, t], ‖V s‖² ‖M s - M' s‖²] ≤ E[∫_(⊥, t] ‖V s‖² dA s]`

(`MeasureTheory.Martingale.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le_stieltjesMeasureOfMono`).
Hence almost surely `∑ s ∈ (⊥, t], ‖V s‖² ‖M s - M' s‖² < ∞` for every `t` when the right-hand side
is finite for every `t`: the predictable integrand `V` may be unbounded.

This is the weighted Bessel inequality for the Doléans measure of `A`. The inequality for a general
dominating measure needs neither the martingale property nor an inner product, and is proved in
`TauCeti.Probability.Process.Jump.Weighted`.

The left value of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when `s` is
not isolated on the left, and the value at the predecessor of `s` when there is one. A càdlàg
process has left values by `TauCeti.exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.22 for the case `V = 1`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

namespace MeasureTheory.Martingale

variable {ι Ω E F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {M M' : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- **The weighted Bessel inequality for the jumps of a martingale**, for a compensator. Let `M` be
a Hilbert-valued martingale with square-integrable values, whose paths are almost surely
right-continuous after the initial time with left values `M' s ω`, and let `A` have nondecreasing
right-continuous paths and be such that `‖M‖² - A` is a martingale, for example the predictable
quadratic variation of `M`. For every predictable `V`,
`E[∑ s ∈ (⊥, t], ‖V s‖² ‖M s - M' s‖²] ≤ E[∫_{(⊥, t]} ‖V s‖² dA s]`. -/
theorem lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le_stieltjesMeasureOfMono (hM : Martingale M 𝓕 P)
    (hM₂ : ∀ t, MemLp (M t) 2 P) (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) (t : ι) :
    ∫⁻ ω, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  refine le_of_le_of_eq ?_ ((hM.setLIntegral_doleansMeasureOfMono hMA hA_mono hA_rc
    measurableSet_Ioc .univ ((hV.stronglyMeasurable_uncurry.mono
      𝓕.predictable_le_prod).eNorm.pow_const 2).aemeasurable).trans (setLIntegral_univ _))
  exact TauCeti.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le
    (fun s ↦ (hM₂ s).aestronglyMeasurable)
    (fun u v huv S hS ↦ (hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
      (hM₂ v) hS).ge)
    (fun s ↦ hM.doleansMeasureOfMono_Ioc_prod_univ_ne_top hMA hA_mono hA_rc (hM₂ s)) hcont hM' hV t

/-- **The weighted squared jumps of a martingale are summable**, for a compensator: under the
hypotheses of
`MeasureTheory.Martingale.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le_stieltjesMeasureOfMono`, if
`E[∫_{(⊥, t]} ‖V s‖² dA s]` is finite for every `t`, then almost surely
`∑ s ∈ (⊥, t], ‖V s‖² ‖M s - M' s‖²` is finite for every `t`. -/
theorem ae_forall_tsum_eNorm_sq_mul_eNorm_sub_sq_lt_top_of_stieltjesMeasureOfMono
    (hM : Martingale M 𝓕 P) (hM₂ : ∀ t, MemLp (M t) 2 P)
    (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) (hV_fin : ∀ t,
      ∫⁻ ω, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ := by
  refine TauCeti.ae_forall_tsum_eNorm_sq_mul_eNorm_sub_sq_lt_top
    (fun s ↦ (hM₂ s).aestronglyMeasurable)
    (fun _ v huv _ hS ↦ (hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
      (hM₂ v) hS).ge)
    (fun s ↦ hM.doleansMeasureOfMono_Ioc_prod_univ_ne_top hMA hA_mono hA_rc (hM₂ s)) hcont hM' hV
    fun t ↦ ne_of_eq_of_ne ?_ (hV_fin t)
  exact (hM.setLIntegral_doleansMeasureOfMono hMA hA_mono hA_rc measurableSet_Ioc .univ
    ((hV.stronglyMeasurable_uncurry.mono
      𝓕.predictable_le_prod).eNorm.pow_const 2).aemeasurable).trans (setLIntegral_univ _)

end MeasureTheory.Martingale
