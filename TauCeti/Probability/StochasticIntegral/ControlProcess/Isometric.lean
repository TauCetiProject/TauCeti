/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
public import TauCeti.Probability.StochasticIntegral.Isometric.Basic
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.StochasticIntegral.ControlProcess.Extension
import TauCeti.Probability.StochasticIntegral.Extension.Stopping

/-!
# Agreement of the stochastic integral with the isometric integral

Two stochastic integrals are available against a square-integrable martingale `M`. The integral
`B.stochIntegral V M 𝓕 P` is built from a control process of `M`, as an almost sure limit of
elementary integrals. The isometric integral `TauCeti.stochasticIntegralL2 B hM ν V` is the
continuous extension of the elementary integral to `ℳ²` from the space `L2Predictable E 𝓕 ν` of the
predictable processes in `L²(ν)`, for a finite measure `ν` on `ι × Ω` which dominates the masses
`E[1_C ‖M v - M u‖²]` on the predictable rectangles `(u, v] × C`. This file shows that they are
indistinguishable for every integrand to which both apply, and deduces for the former the estimates
of the latter.

## Main statements

* `TauCeti.IsSquareIntegrable.stochIntegral_indist_stochasticIntegralL2_of_isStochIntegrable`: if
  `V` is `M`-integrable and square integrable for `ν`, then `∫ B(V, dM)` is the isometric integral.
* `TauCeti.IsSquareIntegrable.setLIntegral_eNorm_stochIntegral_sub_sq_le`,
  `setLIntegral_eNorm_stochIntegral_sub_sq_eq`: the bound, and the isometry, for the increments of
  `∫ B(V, dM)` over `(s, t]`, on an event `C` known at time `s`. The bound holds for every `V`, and
  the isometry for `M`-integrable `V` which is square integrable for `ν` on `(s, t] × C`.
* `TauCeti.IsSquareIntegrable.lintegral_eNorm_stochIntegral_sq_le`,
  `lintegral_eNorm_stochIntegral_sq_eq`: the same for the value at a time `t`.

When `F` is a Hilbert space, the usual choice for `ν` is the Doléans measure of a nondecreasing
right-continuous process `A` such that `‖M‖² - A` is a martingale, such as the predictable quadratic
variation of `M`; see `MeasureTheory.Martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral`.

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
theorem stochIntegral_indist_stochasticIntegralL2_of_isStochIntegrable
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

/-- The increment over `(s, t]` of `∫ B(V, dM)`, on an event `C ∈ 𝓕 s`, is the increment of the
isometric integral of the restriction `U` of `V` to `(s, t] × C`. -/
private theorem exists_toL2Predictable_stochIntegral_sub_eq
    (hν : ∀ u v, u ≤ v → ∀ C, MeasurableSet[𝓕 u] C →
      ∫⁻ ω in C, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ C))
    (hV : B.IsStochIntegrable V M 𝓕 P) {s t : ι} (hst : s ≤ t) {C : Set Ω}
    (hC : MeasurableSet[𝓕 s] C) (hV_mem : MemLp (uncurry V) 2 (ν.restrict (Ioc s t ×ˢ C))) :
    ∃ U : L2Predictable E 𝓕 ν,
      ∫⁻ q in Ioc s t ×ˢ C, ‖U q‖ₑ ^ 2 ∂ν = ∫⁻ q in Ioc s t ×ˢ C, ‖V q.1 q.2‖ₑ ^ 2 ∂ν ∧
        ∀ᵐ ω ∂P.restrict C,
          B.stochIntegral V M 𝓕 P t ω - B.stochIntegral V M 𝓕 P s ω =
            stochasticIntegralL2 B hM ν U t ω - stochasticIntegralL2 B hM ν U s ω := by
  classical
  have hS : MeasurableSet (Ioc s t ×ˢ C) := measurableSet_Ioc.prod (𝓕.le s C hC)
  -- the restriction of `V` to `(s, t] × C` is its restriction to a stochastic interval
  let σ : Ω → WithTop ι := fun _ ↦ s
  let τ : Ω → WithTop ι := Cᶜ.piecewise (fun _ ↦ (s : WithTop ι)) fun _ ↦ t
  let V' : ι → Ω → E := fun u ω ↦ if σ ω < u ∧ (u : WithTop ι) ≤ τ ω then V u ω else 0
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_const 𝓕 s
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_piecewise_const hst hC.compl
  have hστ : σ ≤ τ := fun ω ↦ by by_cases hω : ω ∈ C <;> simp [σ, τ, hω, hst]
  have hV'_eq : uncurry V' = (Ioc s t ×ˢ C).indicator (uncurry V) := by
    ext ⟨u, ω⟩
    by_cases hω : ω ∈ C <;> simp [V', σ, τ, hω, indicator_apply, uncurry]
  have hV_pred := hV.isStronglyPredictable
  have hV'_pred : IsStronglyPredictable 𝓕 V' := by
    rw [IsStronglyPredictable, hV'_eq]
    exact hV_pred.indicator (measurableSet_predictable_Ioc_prod s t hC)
  have hV'_mem : MemLp (uncurry V') 2 ν :=
    hV'_eq ▸ (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hV_mem
  have hV' : B.IsStochIntegrable V' M 𝓕 P :=
    hV.mono hV'_pred fun u _ ω ↦ by dsimp only [V']; split_ifs <;> simp
  obtain ⟨A, hA, hVA⟩ := ContinuousLinearMap.isStochIntegrable_iff.1 hV
  have hM_rc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω) :=
    .of_forall fun ω ↦ (hM.isCadlag ω).isRightContinuous
  have h_stop := (hA.isElementaryIntegralExtension_stochIntegral
    (fun u ↦ (hM.memLp_two u).aestronglyMeasurable) hM_rc).indist_ite_Ioc hM_rc hV_pred hVA
      hσ hτ hστ
  refine ⟨hV'_pred.toL2Predictable hV'_mem, ?_, ?_⟩
  · rw [hV'_pred.setLIntegral_eNorm_toL2Predictable_sq hV'_mem]
    refine setLIntegral_congr_fun hS fun q hq ↦ ?_
    change ‖uncurry V' q‖ₑ ^ 2 = ‖uncurry V q‖ₑ ^ 2
    rw [hV'_eq, indicator_of_mem hq]
  · filter_upwards [ae_restrict_mem (𝓕.le s C hC), ae_restrict_of_ae h_stop, ae_restrict_of_ae
      (hM.stochIntegral_indist_stochasticIntegralL2_of_isStochIntegrable hν hV' hV'_mem)]
      with ω hω h_stop h_eq
    rw [← h_eq t, ← h_eq s, h_stop t, h_stop s]
    simp [stoppedProcess, σ, τ, hω, hst]

/-- **The bound for the increments.** If `ν` dominates the masses `E[1_C ‖M v - M u‖²]` on the
predictable rectangles, then for `N = ∫ B(V, dM)`, `s ≤ t` and `C ∈ 𝓕 s`,
`E[1_C ‖N t - N s‖²] ≤ ‖B‖² ∫_{(s, t] × C} ‖V‖² dν`. No hypothesis on `V` is needed: if `V` is not
`M`-integrable, then `N = 0`. -/
theorem setLIntegral_eNorm_stochIntegral_sub_sq_le
    (hν : ∀ u v, u ≤ v → ∀ C, MeasurableSet[𝓕 u] C →
      ∫⁻ ω in C, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ C))
    {s t : ι} (hst : s ≤ t) {C : Set Ω} (hC : MeasurableSet[𝓕 s] C) :
    ∫⁻ ω in C, ‖B.stochIntegral V M 𝓕 P t ω - B.stochIntegral V M 𝓕 P s ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc s t ×ˢ C, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  by_cases hV : B.IsStochIntegrable V M 𝓕 P
  swap
  · simp [ContinuousLinearMap.stochIntegral_of_not_isStochIntegrable hV]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  by_cases h_top : ∫⁻ q in Ioc s t ×ˢ C, ‖V q.1 q.2‖ₑ ^ 2 ∂ν = ∞
  · simp [h_top, hB]
  have hVm : AEStronglyMeasurable (uncurry V) (ν.restrict (Ioc s t ×ˢ C)) :=
    (hV.isStronglyPredictable.stronglyMeasurable_uncurry.mono
      𝓕.predictable_le_prod).aestronglyMeasurable
  have hV_mem := hVm.memLp_two_iff_lintegral_enorm_sq_lt_top.2 (lt_top_iff_ne_top.2 h_top)
  obtain ⟨U, hU, h⟩ := hM.exists_toL2Predictable_stochIntegral_sub_eq hν hV hst hC hV_mem
  rw [← hU]
  refine (lintegral_congr_ae ?_).trans_le
    (setLIntegral_eNorm_stochasticIntegralL2_sub_sq_le hM hν U hst hC)
  filter_upwards [h] with ω hω
  rw [hω]

/-- **The isometry for the increments.** If `‖B e x‖ = ‖e‖ ‖x‖` and if `ν` gives the mass
`E[1_C ‖M v - M u‖²]` to the predictable rectangles `(u, v] × C`, then for `N = ∫ B(V, dM)`,
`s ≤ t`, `C ∈ 𝓕 s` and `M`-integrable `V` square integrable for `ν` on `(s, t] × C`,
`E[1_C ‖N t - N s‖²] = ∫_{(s, t] × C} ‖V‖² dν`. -/
theorem setLIntegral_eNorm_stochIntegral_sub_sq_eq (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, u ≤ v → ∀ C, MeasurableSet[𝓕 u] C →
      ν (Ioc u v ×ˢ C) = ∫⁻ ω in C, ‖M v ω - M u ω‖ₑ ^ 2 ∂P)
    (hV : B.IsStochIntegrable V M 𝓕 P) {s t : ι} (hst : s ≤ t) {C : Set Ω}
    (hC : MeasurableSet[𝓕 s] C) (hV_mem : MemLp (uncurry V) 2 (ν.restrict (Ioc s t ×ˢ C))) :
    ∫⁻ ω in C, ‖B.stochIntegral V M 𝓕 P t ω - B.stochIntegral V M 𝓕 P s ω‖ₑ ^ 2 ∂P =
      ∫⁻ q in Ioc s t ×ˢ C, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  obtain ⟨U, hU, h⟩ := hM.exists_toL2Predictable_stochIntegral_sub_eq
    (fun u v huv C hC ↦ (hν u v huv C hC).ge) hV hst hC hV_mem
  rw [← hU]
  refine (lintegral_congr_ae ?_).trans
    (setLIntegral_eNorm_stochasticIntegralL2_sub_sq_eq hM hB hν U hst hC)
  filter_upwards [h] with ω hω
  rw [hω]

/-- **The bound at a fixed time.** If `ν` dominates the masses `E[1_C ‖M v - M u‖²]` on the
predictable rectangles, then `E ‖(∫ B(V, dM))_t‖² ≤ ‖B‖² ∫_{(⊥, t] × Ω} ‖V‖² dν`, without any
hypothesis on `V`. -/
theorem lintegral_eNorm_stochIntegral_sq_le
    (hν : ∀ u v, u ≤ v → ∀ C, MeasurableSet[𝓕 u] C →
      ∫⁻ ω in C, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ C))
    (t : ι) :
    ∫⁻ ω, ‖B.stochIntegral V M 𝓕 P t ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simpa using hM.setLIntegral_eNorm_stochIntegral_sub_sq_le (B := B) (V := V) hν (bot_le (a := t))
    MeasurableSet.univ

/-- **The isometry at a fixed time.** If `‖B e x‖ = ‖e‖ ‖x‖` and if `ν` gives the mass
`E[1_C ‖M v - M u‖²]` to the predictable rectangles `(u, v] × C`, then
`E ‖(∫ B(V, dM))_t‖² = ∫_{(⊥, t] × Ω} ‖V‖² dν` for `M`-integrable `V` square integrable for `ν` on
`(⊥, t] × Ω`. -/
theorem lintegral_eNorm_stochIntegral_sq_eq (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, u ≤ v → ∀ C, MeasurableSet[𝓕 u] C →
      ν (Ioc u v ×ˢ C) = ∫⁻ ω in C, ‖M v ω - M u ω‖ₑ ^ 2 ∂P)
    (hV : B.IsStochIntegrable V M 𝓕 P) (t : ι)
    (hV_mem : MemLp (uncurry V) 2 (ν.restrict (Ioc ⊥ t ×ˢ univ))) :
    ∫⁻ ω, ‖B.stochIntegral V M 𝓕 P t ω‖ₑ ^ 2 ∂P =
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simpa using hM.setLIntegral_eNorm_stochIntegral_sub_sq_eq hB hν hV (bot_le (a := t))
    MeasurableSet.univ hV_mem

end TauCeti.IsSquareIntegrable
