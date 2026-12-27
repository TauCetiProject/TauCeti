/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.OuterIntegral.LIntegral
public import TauCeti.Probability.Martingale.SquareIntegrable.Basic
public import TauCeti.Probability.Process.Stieltjes.Doleans
import TauCeti.Probability.Martingale.SquareIntegrable.DoleansMeasure
import TauCeti.Probability.Process.Predictable.JumpSum

/-!
# Bessel's inequality for the weighted jumps of a square-integrable martingale

Let `M` be a Hilbert-valued square-integrable martingale, and let `A` be a process with
nondecreasing right-continuous paths such that `‖M‖² - A` is a martingale, for example the
predictable quadratic variation of `M`. Let `μ` be the Doléans measure of `A`. For every predictable
process `V`,
`E[∑ s, ‖V s‖² ‖ΔM s‖²] ≤ ∫ ‖V‖² dμ`,
where the sum is over all times `s > ⊥` and `ΔM s` is the difference between `M s` and its left
value `M' s`. For `V = 1` this is Bessel's inequality for the jumps of `M`, see
`MeasureTheory.Martingale.lintegral_tsum_Ioi_eNorm_sub_sq_le`.

The left value of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when `s` is
not isolated on the left, and the value at the predecessor of `s` when there is one. A
square-integrable martingale has left values
(`TauCeti.exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag`).

## Main statements

* `TauCeti.IsSquareIntegrable.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le`,
  `TauCeti.IsSquareIntegrable.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le`: the inequality, for the
  outer expectation and for the expectation.
* `TauCeti.IsSquareIntegrable.ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top`: if `‖V‖²` is
  integrable for `μ` on `(⊥, t] × Ω` for every `t`, then almost surely the sum over `(⊥, t]` is
  finite for every `t`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.22 for `V = 1`.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace TauCeti.IsSquareIntegrable

variable {ι Ω E F : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [SeminormedAddCommGroup E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {M M' : ι → Ω → F}
  {A : ι → Ω → ℝ} {V : ι → Ω → E}
  (hM : IsSquareIntegrable M 𝓕 P) (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
  (hV : IsStronglyPredictable 𝓕 V)

include hM hMA hA_mono hA_rc hM' hV

/-- **Bessel's inequality for the weighted jumps**, for the outer expectation: the outer expectation
of the sum of `‖V s‖² ‖M s - M' s‖²` over the times `s > ⊥` is at most the integral of `‖V‖²` for
the Doléans measure of `A`. The sum is not assumed to be measurable. -/
theorem outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2) ≤
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A :=
  have := hM.isFiniteMeasure_doleansMeasureOfMono hMA hA_mono hA_rc
  TauCeti.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le
    (fun t ↦ (hM.memLp_two t).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ (hM.isCadlag ω).isRightContinuous.isRightContinuousOn) hM'
    (fun _ v huv _ hS ↦ (hM.martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono
      hA_rc huv (hM.memLp_two v) hS).ge) (fun _ ↦ measure_ne_top _ _) hV

/-- **Bessel's inequality for the weighted jumps** of a square-integrable martingale:
`E[∑ s, ‖V s‖² ‖M s - M' s‖²] ≤ ∫ ‖V‖² dμ`, where `μ` is the Doléans measure of `A`. -/
theorem lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le :
    ∫⁻ ω, ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A :=
  (lintegral_le_outerLIntegral _ _).trans
    (hM.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le hMA hA_mono hA_rc hM' hV)

/-- If `‖V‖²` is integrable on `(⊥, t] × Ω` for the Doléans measure of `A`, for every `t`, then
almost surely the sum of `‖V s‖² ‖M s - M' s‖²` over the times `s` of `(⊥, t]` is finite for every
`t`. -/
theorem ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top
    (hV_fin : ∀ t, ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ :=
  have := hM.isFiniteMeasure_doleansMeasureOfMono hMA hA_mono hA_rc
  TauCeti.ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top
    (fun t ↦ (hM.memLp_two t).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ (hM.isCadlag ω).isRightContinuous.isRightContinuousOn) hM'
    (fun _ v huv _ hS ↦ (hM.martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono
      hA_rc huv (hM.memLp_two v) hS).ge) (fun _ ↦ measure_ne_top _ _) hV hV_fin

end TauCeti.IsSquareIntegrable
