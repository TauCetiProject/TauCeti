/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
public import TauCeti.Probability.StochasticIntegral.Isometric.Basic
import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# Agreement of the stochastic integral with the isometric integral

Two stochastic integrals are available against a square-integrable martingale `M`. The integral
`B.stochIntegral V M 𝓕 P` is built from a control process of `M`, as an almost sure limit of
elementary integrals. The isometric integral `TauCeti.stochasticIntegralL2 B hM ν V` is the
continuous extension of the elementary integral from `L²(ν)` to `ℳ²`, for a finite measure `ν` on
`ι × Ω` which dominates the masses `E[1_C ‖M v - M u‖²]` on the predictable rectangles
`(u, v] × C`. This file shows that they are indistinguishable for every integrand to which both
apply, and deduces for the former the estimates of the latter.

## Main statements

* `TauCeti.IsSquareIntegrable.ae_stochIntegral_eq_stochasticIntegralL2_of_isStochIntegrable`: if
  `V` is `M`-integrable and square integrable for `ν`, then `∫ B(V, dM)` is the isometric integral.
* `TauCeti.IsSquareIntegrable.setLIntegral_eNorm_stochIntegral_sub_sq_le`,
  `setLIntegral_eNorm_stochIntegral_sub_sq_eq`: the bound, and the isometry, for the increments of
  `∫ B(V, dM)` over `(s, t]`, on an event known at time `s`.
* `TauCeti.IsSquareIntegrable.lintegral_eNorm_stochIntegral_sq_le`,
  `lintegral_eNorm_stochIntegral_sq_eq`: the same for the value at a time `t`.

The usual choice for `ν` is the Doléans measure of a nondecreasing right-continuous process `A`
such that `‖M‖² - A` is a martingale, such as the predictable quadratic variation of `M`; see
`MeasureTheory.Martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.4.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal TauCeti.SimpleProcess

namespace TauCeti.IsSquareIntegrable

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsComplete P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {M : ι → Ω → F} {B : E →L[ℝ] F →L[ℝ] G} {ν : Measure (ι × Ω)} [IsFiniteMeasure ν]
  {V : ι → Ω → E} (hM : IsSquareIntegrable M 𝓕 P)
include hM

/-- **Agreement with the isometric integral** (Métivier, 24.4). Let `M` be a square-integrable
martingale and let the finite measure `ν` dominate the masses `E[1_C ‖M v - M u‖²]` on the
predictable rectangles `(u, v] × C`. If `V` is `M`-integrable and square integrable for `ν`, then
the stochastic integral `∫ B(V, dM)` is indistinguishable from the isometric integral of `V`.

A predictable process with bounded paths is `M`-integrable as soon as `M` has a control process, by
`ContinuousLinearMap.IsControlProcess.isStochIntegrable_of_bddAbove`. -/
theorem ae_stochIntegral_eq_stochasticIntegralL2_of_isStochIntegrable
    (hν : ∀ u v, u ≤ v → ∀ C, MeasurableSet[𝓕 u] C →
      ∫⁻ ω in C, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ C))
    (hV : B.IsStochIntegrable V M 𝓕 P) (hV_mem : MemLp (uncurry V) 2 ν) :
    B.stochIntegral V M 𝓕 P ≡ᵐ[P]
      stochasticIntegralL2 B hM ν (hV.isStronglyPredictable.toL2Predictable hV_mem) := by
  have hV_pred := hV.isStronglyPredictable
  obtain ⟨A, hA, hVA⟩ := ContinuousLinearMap.isStochIntegrable_iff.1 hV
  -- one sequence of simple processes approximates `V` for the control process and in `L²(ν)`
  obtain ⟨W, hW, hW_sum⟩ := hA.exists_isApproxSeq_tsum_eLpNorm_sub_ne_top hVA ν hV_mem
  have hW_sum' : ∑' n, ‖SimpleProcess.toL2Predictable E 𝓕 ν (W n) -
      hV_pred.toL2Predictable hV_mem‖ₑ ≠ ∞ := by
    simpa only [SimpleProcess.toL2Predictable_apply, ← IsStronglyPredictable.toL2Predictable_sub,
      IsStronglyPredictable.eNorm_toL2Predictable, Function.uncurry_sub] using hW_sum
  filter_upwards [hW.ae_tendsto_stochIntegral (fun t ↦ (hM.memLp_two t).aestronglyMeasurable)
      (.of_forall fun ω ↦ (hM.isCadlag ω).isRightContinuous),
    ae_tendstoUniformly_stochasticIntegralL2 (B := B) hM hW_sum',
    ae_all_iff.2 fun n ↦ SimpleProcess.coeFn_integralL2ₗ (B := B) hM (W n)]
    with ω h_lim h_unif h_coe t
  -- both integrals are the limit of the same elementary integrals
  refine tendsto_nhds_unique (h_lim t) ((h_unif.tendsto_at t).congr fun n ↦ ?_)
  rw [stochasticIntegralL2_toL2Predictable hM hν, h_coe n t]

/-- If `ν` dominates the masses `E[1_C ‖M v - M u‖²]` on the predictable rectangles, then for
`N = ∫ B(V, dM)`, `s ≤ t` and `C ∈ 𝓕 s`,
`E[1_C ‖N t - N s‖²] ≤ ‖B‖² ∫_{(s, t] × C} ‖V‖² dν`. -/
theorem setLIntegral_eNorm_stochIntegral_sub_sq_le
    (hν : ∀ u v, u ≤ v → ∀ C, MeasurableSet[𝓕 u] C →
      ∫⁻ ω in C, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ C))
    (hV : B.IsStochIntegrable V M 𝓕 P) (hV_mem : MemLp (uncurry V) 2 ν) {s t : ι} (hst : s ≤ t)
    {C : Set Ω} (hC : MeasurableSet[𝓕 s] C) :
    ∫⁻ ω in C, ‖B.stochIntegral V M 𝓕 P t ω - B.stochIntegral V M 𝓕 P s ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc s t ×ˢ C, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  rw [← hV.isStronglyPredictable.setLIntegral_eNorm_toL2Predictable_sq hV_mem]
  refine (lintegral_congr_ae (ae_restrict_of_ae ?_)).trans_le
    (setLIntegral_eNorm_stochasticIntegralL2_sub_sq_le hM hν _ hst hC)
  filter_upwards [hM.ae_stochIntegral_eq_stochasticIntegralL2_of_isStochIntegrable hν hV hV_mem]
    with ω hω
  rw [hω s, hω t]

/-- **The isometry for the increments.** If `‖B e x‖ = ‖e‖ ‖x‖` and if `ν` gives the mass
`E[1_C ‖M v - M u‖²]` to the predictable rectangles `(u, v] × C`, then for `N = ∫ B(V, dM)`,
`s ≤ t` and `C ∈ 𝓕 s`, `E[1_C ‖N t - N s‖²] = ∫_{(s, t] × C} ‖V‖² dν`. -/
theorem setLIntegral_eNorm_stochIntegral_sub_sq_eq (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, u ≤ v → ∀ C, MeasurableSet[𝓕 u] C →
      ν (Ioc u v ×ˢ C) = ∫⁻ ω in C, ‖M v ω - M u ω‖ₑ ^ 2 ∂P)
    (hV : B.IsStochIntegrable V M 𝓕 P) (hV_mem : MemLp (uncurry V) 2 ν) {s t : ι} (hst : s ≤ t)
    {C : Set Ω} (hC : MeasurableSet[𝓕 s] C) :
    ∫⁻ ω in C, ‖B.stochIntegral V M 𝓕 P t ω - B.stochIntegral V M 𝓕 P s ω‖ₑ ^ 2 ∂P =
      ∫⁻ q in Ioc s t ×ˢ C, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  rw [← hV.isStronglyPredictable.setLIntegral_eNorm_toL2Predictable_sq hV_mem]
  refine (lintegral_congr_ae (ae_restrict_of_ae ?_)).trans
    (setLIntegral_eNorm_stochasticIntegralL2_sub_sq_eq hM hB hν _ hst hC)
  filter_upwards [hM.ae_stochIntegral_eq_stochasticIntegralL2_of_isStochIntegrable
    (fun u v huv C hC ↦ (hν u v huv C hC).ge) hV hV_mem] with ω hω
  rw [hω s, hω t]

/-- If `ν` dominates the masses `E[1_C ‖M v - M u‖²]` on the predictable rectangles, then
`E ‖(∫ B(V, dM))_t‖² ≤ ‖B‖² ∫_{(⊥, t] × Ω} ‖V‖² dν`. -/
theorem lintegral_eNorm_stochIntegral_sq_le
    (hν : ∀ u v, u ≤ v → ∀ C, MeasurableSet[𝓕 u] C →
      ∫⁻ ω in C, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ C))
    (hV : B.IsStochIntegrable V M 𝓕 P) (hV_mem : MemLp (uncurry V) 2 ν) (t : ι) :
    ∫⁻ ω, ‖B.stochIntegral V M 𝓕 P t ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simpa using hM.setLIntegral_eNorm_stochIntegral_sub_sq_le hν hV hV_mem (bot_le (a := t))
    MeasurableSet.univ

/-- **The isometry at a fixed time.** If `‖B e x‖ = ‖e‖ ‖x‖` and if `ν` gives the mass
`E[1_C ‖M v - M u‖²]` to the predictable rectangles `(u, v] × C`, then
`E ‖(∫ B(V, dM))_t‖² = ∫_{(⊥, t] × Ω} ‖V‖² dν`. -/
theorem lintegral_eNorm_stochIntegral_sq_eq (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, u ≤ v → ∀ C, MeasurableSet[𝓕 u] C →
      ν (Ioc u v ×ˢ C) = ∫⁻ ω in C, ‖M v ω - M u ω‖ₑ ^ 2 ∂P)
    (hV : B.IsStochIntegrable V M 𝓕 P) (hV_mem : MemLp (uncurry V) 2 ν) (t : ι) :
    ∫⁻ ω, ‖B.stochIntegral V M 𝓕 P t ω‖ₑ ^ 2 ∂P =
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simpa using hM.setLIntegral_eNorm_stochIntegral_sub_sq_eq hB hν hV hV_mem (bot_le (a := t))
    MeasurableSet.univ

end TauCeti.IsSquareIntegrable
