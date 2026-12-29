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

Let `M` be a Hilbert-valued martingale with `M t ∈ L²` for every `t`, and let `A` be a process with
nondecreasing right-continuous paths such that `‖M‖² - A` is a martingale, for example the
predictable quadratic variation of `M`. Let `μ` be the Doléans measure of `A`. For every predictable
process `V`,
`E[∑ s, ‖V s‖² ‖ΔM s‖²] ≤ ∫ ‖V‖² dμ`,
where the sum is over all times `s > ⊥` and `ΔM s` is the difference between `M s` and its left
value `M' s`. For `V = 1` this is Bessel's inequality for the jumps of `M`, see
`MeasureTheory.Martingale.lintegral_tsum_Ioi_eNorm_sub_sq_le`.

The second moments of `M` need not be bounded, so that a Brownian motion on `[0, ∞)` is allowed. For
a square-integrable martingale in the sense of `TauCeti.IsSquareIntegrable`, which is bounded in
`L²` with càdlàg paths, the statements are repeated without the hypotheses on the moments and on the
right-continuity.

The left value of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when `s` is
not isolated on the left, and the value at the predecessor of `s` when there is one. A martingale
with càdlàg paths has left values
(`TauCeti.exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag`).

## Main statements

* `MeasureTheory.Martingale.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le`,
  `MeasureTheory.Martingale.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le`: the inequality, for the
  outer expectation and for the expectation.
* `MeasureTheory.Martingale.ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top`: if `‖V‖²` is
  integrable for `μ` on `(⊥, t] × Ω` for every `t`, then almost surely the sum over `(⊥, t]` is
  finite for every `t`.
* `TauCeti.IsSquareIntegrable.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le`,
  `TauCeti.IsSquareIntegrable.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le`,
  `TauCeti.IsSquareIntegrable.ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top`: the case of a
  square-integrable martingale.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.22 for `V = 1`.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

variable {ι Ω E F : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [SeminormedAddCommGroup E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {M M' : ι → Ω → F}
  {A : ι → Ω → ℝ} {V : ι → Ω → E}

namespace MeasureTheory.Martingale

variable (hM : Martingale M 𝓕 P) (hM₂ : ∀ t, MemLp (M t) 2 P)
  (hM_rc : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
  (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
  (hV : IsStronglyPredictable 𝓕 V)

include hM hM₂ hM_rc hMA hA_mono hA_rc hM' hV

/-- **Bessel's inequality for the weighted jumps**, for the outer expectation: the outer expectation
of the sum of `‖V s‖² ‖M s - M' s‖²` over the times `s > ⊥` is at most the integral of `‖V‖²` for
the Doléans measure of `A`. The sum is not assumed to be measurable, and the second moments of `M`
need not be bounded. -/
theorem outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le :
    TauCeti.outerLIntegral P
        (fun ω ↦ ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2) ≤
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A :=
  TauCeti.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le
    (fun t ↦ (hM₂ t).aestronglyMeasurable) hM_rc hM'
    (fun _ v huv _ hS ↦ (hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
      (hM₂ v) hS).ge)
    (fun t ↦ hM.doleansMeasureOfMono_Iic_prod_univ_ne_top hMA hA_mono hA_rc (hM₂ t)) hV

/-- **Bessel's inequality for the weighted jumps** of a martingale `M` with `M t ∈ L²` for every
`t`: `E[∑ s, ‖V s‖² ‖M s - M' s‖²] ≤ ∫ ‖V‖² dμ`, where `μ` is the Doléans measure of `A`. -/
theorem lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le :
    ∫⁻ ω, ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A :=
  (TauCeti.lintegral_le_outerLIntegral _ _).trans
    (hM.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le hM₂ hM_rc hMA hA_mono hA_rc hM' hV)

/-- If `‖V‖²` is integrable on `(⊥, t] × Ω` for the Doléans measure of `A`, for every `t`, then
almost surely the sum of `‖V s‖² ‖M s - M' s‖²` over the times `s` of `(⊥, t]` is finite for every
`t`. The second moments of `M` need not be bounded. -/
theorem ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top
    (hV_fin : ∀ t, ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ :=
  TauCeti.ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top
    (fun t ↦ (hM₂ t).aestronglyMeasurable) hM_rc hM'
    (fun _ v huv _ hS ↦ (hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
      (hM₂ v) hS).ge)
    (fun t ↦ hM.doleansMeasureOfMono_Iic_prod_univ_ne_top hMA hA_mono hA_rc (hM₂ t)) hV hV_fin

end MeasureTheory.Martingale

namespace TauCeti.IsSquareIntegrable

variable (hM : IsSquareIntegrable M 𝓕 P) (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
  (hV : IsStronglyPredictable 𝓕 V)

include hM hMA hA_mono hA_rc hM' hV

/-- **Bessel's inequality for the weighted jumps** of a square-integrable martingale, for the outer
expectation: the outer expectation of the sum of `‖V s‖² ‖M s - M' s‖²` over the times `s > ⊥` is at
most the integral of `‖V‖²` for the Doléans measure of `A`. The sum is not assumed to be
measurable. -/
theorem outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2) ≤
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A :=
  hM.martingale.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le hM.memLp_two
    (ae_of_all _ fun ω ↦ (hM.isCadlag ω).isRightContinuous.isRightContinuousOn) hMA hA_mono hA_rc
    hM' hV

/-- **Bessel's inequality for the weighted jumps** of a square-integrable martingale:
`E[∑ s, ‖V s‖² ‖M s - M' s‖²] ≤ ∫ ‖V‖² dμ`, where `μ` is the Doléans measure of `A`. -/
theorem lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le :
    ∫⁻ ω, ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A :=
  (lintegral_le_outerLIntegral _ _).trans
    (hM.outerLIntegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le hMA hA_mono hA_rc hM' hV)

/-- For a square-integrable martingale `M`, if `‖V‖²` is integrable on `(⊥, t] × Ω` for the Doléans
measure of `A`, for every `t`, then almost surely the sum of `‖V s‖² ‖M s - M' s‖²` over the times
`s` of `(⊥, t]` is finite for every `t`. -/
theorem ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top
    (hV_fin : ∀ t, ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ :=
  hM.martingale.ae_forall_tsum_Ioc_eNorm_sq_mul_eNorm_sub_sq_lt_top hM.memLp_two
    (ae_of_all _ fun ω ↦ (hM.isCadlag ω).isRightContinuous.isRightContinuousOn) hMA hA_mono hA_rc
    hM' hV hV_fin

end TauCeti.IsSquareIntegrable
