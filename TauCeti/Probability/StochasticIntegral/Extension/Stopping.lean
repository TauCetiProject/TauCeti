/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.ElementaryPredictableSet
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.StochasticIntegral.Extension.Associativity
import TauCeti.Probability.StochasticIntegral.Extension.Integrator
import TauCeti.Probability.StochasticIntegral.Extension.Path

/-!
# Stopping the stochastic integral

Let `I` be an extension of the elementary integral against a process `X` whose paths are almost
surely right-continuous. For a stopping time `τ` and a predictable process `V` of the domain of `I`,
the integral stopped at `τ` is the integral of the restriction of `V` to the times `t ≤ τ`:
`(∫ B(V, dX))^τ = ∫ B(1_{⟦⊥, τ⟧} V, dX)`
(`TauCeti.IsElementaryIntegralExtension.indist_ite_le`). It is also the integral of `V` against the
stopped process `X^τ`.

As a consequence, the integral is local: if two integrands agree up to `τ`, so do their integrals;
if an integrand vanishes after `τ`, its integral is constant after `τ`.

The proof starts with the integrand `1_{(s, ∞) × A} V`, for an event `A ∈ 𝓕 s`, which is the limit
of the products of `V` by the simple processes `1_{(s, u n] × A}`: by associativity its integral is
`1_A (I V - (I V)^s)`. Finite sums of these integrands give the stopping times with finite range,
and a general stopping time is the limit of a nonincreasing sequence of these. The right-continuity
of the paths is only used in the last step.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.indicator_Ioi_prod_mem`,
  `TauCeti.IsElementaryIntegralExtension.ite_le_mem`,
  `TauCeti.IsElementaryIntegralExtension.ite_Ioc_mem`: the restrictions of a predictable process of
  the domain considered in this file belong to the domain.
* `TauCeti.IsElementaryIntegralExtension.indist_indicator_Ioi_prod`: the integral over the times
  after a deterministic time `s`, on an event of `𝓕 s`.
* `TauCeti.IsElementaryIntegralExtension.indist_ite_le_of_finite_range`: **stopping the integrand**
  at a stopping time with finite range, without any condition on the paths of the integrator.
* `TauCeti.IsElementaryIntegralExtension.indist_ite_le`: **stopping the integrand** at any stopping
  time.
* `TauCeti.IsElementaryIntegralExtension.indist_ite_Ioc`: the integral over `⟧σ, τ⟧`.
* `TauCeti.IsElementaryIntegralExtension.stoppedProcess_indist_of_forall_le`: **locality** of the
  integral, with the special case
  `TauCeti.IsElementaryIntegralExtension.stoppedProcess_indist_zero_of_forall_le`.
* `TauCeti.IsElementaryIntegralExtension.indist_stoppedProcess_of_forall_lt_eq_zero`: the integral
  of a process which vanishes after `τ` is constant after `τ`.
* `TauCeti.IsElementaryIntegralExtension.indist_ite_le_stoppedProcess_integrator`: stopping the
  integrator is stopping the integrand.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.

## Provenance

The statements follow brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, file
`BrownianMotion/Integral/Stopping.lean` by Rémy Degenne, declarations
`ae_stochIntegral_eq_zero_of_eq_zero`, `ae_stochIntegral_eq_min_of_eq_zero`,
`ae_stoppedProcess_stochIntegral_of_eq_zero` and `ae_stoppedProcess_stochIntegral`. They are about
the integral built from a control process of the integrator, and use the control inequality; here
the extension of the elementary integral is arbitrary. The proofs were written for this file from
the mathematics.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology TauCeti.SimpleProcess

namespace TauCeti.IsElementaryIntegralExtension

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  {I J : (ι → Ω → E) → ι → Ω → G} {S S' : Set (ι → Ω → E)} {V W : ι → Ω → E}
  {σ τ : Ω → WithTop ι}

section Countable

variable [(atTop : Filter ι).IsCountablyGenerated]

/-! ### Restriction of the integrand to the times after a deterministic time -/

/-- Restricting a predictable process of the domain to the times after `s`, on an event of `𝓕 s`,
gives a process of the domain. -/
theorem indicator_Ioi_prod_mem (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) {s : ι} {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    (fun t ↦ A.indicator fun ω ↦ if s < t then V t ω else 0) ∈ S := by
  refine hI.mem_of_norm_le ?_ hVS fun t ω ↦ ?_
  · convert hV.indicator (measurableSet_predictable_Ioi_prod hA) using 1
    ext t ω
    by_cases hω : ω ∈ A <;> by_cases hst : s < t <;> simp [hω, hst]
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    split_ifs <;> simp

/-- **Integral after a deterministic time.** For an event `A` of `𝓕 s`, the integral of
`1_{(s, ∞) × A} V` is the increment of the integral of `V` after the time `s`, on the event `A`. -/
theorem indist_indicator_Ioi_prod (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) {s : ι} {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    I (fun t ↦ A.indicator fun ω ↦ if s < t then V t ω else 0) ≡ᵐ[P]
      fun t ↦ A.indicator (I V t - I V (min s t)) := by
  -- approximate the integrand by `1_{(s, u n] × A} V`, for a sequence `u n` tending to infinity
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  let K (n : ℕ) : SimpleProcess ℝ 𝓕 := (ElementaryPredictableSet.IocProd s (u n) hA).indicator 1
  have hK (n : ℕ) (t : ι) (ω : Ω) :
      K n t ω = (Ioc s (u n) ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (t, ω) := by
    simp [K, ElementaryPredictableSet.indicator_apply]
  have h_simple (n : ℕ) := hI.indist_bilin_simple (B₁ := ContinuousLinearMap.lsmul ℝ ℝ)
    (B₃ := ContinuousLinearMap.lsmul ℝ ℝ) hI (fun w v x ↦ by simp) hV hVS hVS
    (fun _ _ ↦ le_rfl) (K n)
  have h_le (n : ℕ) (t : ι) (ω : Ω) : ‖K n t ω • V t ω‖ ≤ ‖V t ω‖ := by
    rw [hK, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((norm_indicator_le_norm_self _ _).trans (by simp))
  have h_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ K n t ω • V t ω) atTop
      (𝓝 (A.indicator (fun ω ↦ if s < t then V t ω else 0) ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu.eventually_ge_atTop t] with n hn
    by_cases hω : ω ∈ A <;> by_cases hst : s < t <;> simp [hK, hω, hst, hn]
  obtain ⟨φ, hφ, hφ_lim⟩ := (hI.tendstoUcp
    (fun n ↦ hI.mem_of_norm_le ((K n).isStronglyPredictable.smul hV) hVS (h_le n)) hVS h_le
    h_lim).exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hφ_lim, ae_all_iff.2 h_simple] with ω hω h_eq t
  refine tendsto_nhds_unique ((hω t).tendsto_at self_mem_Iic) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hφ.tendsto_atTop.eventually (hu.eventually_ge_atTop (max s t))] with n hn
  have hsn : s ≤ u (φ n) := (le_max_left s t).trans hn
  have h := h_eq (φ n) t
  simp only [ContinuousLinearMap.lsmul_apply] at h
  classical
  rw [h, ElementaryPredictableSet.integral_indicator_apply, ElementaryPredictableSet.I_IocProd,
    ite_eq_left hsn, Finset.sum_singleton, ElementaryPredictableSet.set_IocProd]
  by_cases hωA : ω ∈ A <;> simp [hωA, hsn, (le_max_right s t).trans hn]

/-! ### Stopping the integrand -/

/-- **Stopping the integrand at a stopping time with finite range.** The integral of the restriction
of `V` to the times `t ≤ σ` is the integral of `V` stopped at `σ`. No condition is put on the paths
of the integrator. -/
theorem indist_ite_le_of_finite_range (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) (hσ : IsStoppingTime 𝓕 σ)
    (hfin : (range σ).Finite) :
    I (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ σ ω then V t ω else 0) ≡ᵐ[P]
      stoppedProcess (I V) σ := by
  let F : Finset ι := (hfin.preimage WithTop.coe_injective.injOn).toFinset
  have hF (ω : Ω) (s : ι) (hs : σ ω = s) : s ∈ F := by simp [F, ← hs]
  have hA (s : ι) : MeasurableSet[𝓕 s] {ω | σ ω = s} :=
    hσ.measurableSet_eq_of_countable_range hfin.countable s
  -- the part of `V` after the time `s`, on the event `{σ = s}`
  let U (s t : ι) : Ω → E := {ω | σ ω = s}.indicator fun ω ↦ if s < t then V t ω else 0
  have hUS (s : ι) : U s ∈ S := hI.indicator_Ioi_prod_mem hV hVS (hA s)
  have h_eq : (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ σ ω then V t ω else 0) = V - ∑ s ∈ F, U s := by
    ext t ω
    simp only [Pi.sub_apply, Finset.sum_apply, U]
    rw [sum_indicator_eq_recTopCoe (hF ω)]
    cases σ ω with
    | top => simp
    | coe r => rcases le_or_gt t r with h | h <;> simp [h, not_lt.2, not_le.2]
  rw [h_eq]
  filter_upwards [hI.sub hVS (hI.sum_mem fun s _ ↦ hUS s), hI.sum fun s (_ : s ∈ F) ↦ hUS s,
    (Finset.eventually_all F).2 fun s _ ↦ hI.indist_indicator_Ioi_prod hV hVS (hA s)]
    with ω h_sub h_sum h_int t
  rw [h_sub t, Pi.sub_apply, Pi.sub_apply, h_sum t]
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl fun s hs ↦ h_int s hs t, sum_indicator_eq_recTopCoe (hF ω),
    stoppedProcess]
  cases σ ω with
  | top => simp
  | coe r => simp only [← WithTop.coe_min, WithTop.untopD_coe, WithTop.recTopCoe_coe, Pi.sub_apply,
      sub_sub_cancel, min_comm]

end Countable

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- Restricting a predictable process of the domain to the times `t ≤ τ` gives a process of the
domain. -/
theorem ite_le_mem (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) (hτ : IsStoppingTime 𝓕 τ) :
    (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) ∈ S :=
  hI.mem_of_norm_le (hV.ite_le hτ) hVS fun t ω ↦ by split_ifs <;> simp

/-- Restricting a predictable process of the domain to the stochastic interval `⟧σ, τ⟧` gives a
process of the domain. -/
theorem ite_Ioc_mem (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) :
    (fun (t : ι) ω ↦ if σ ω < t ∧ (t : WithTop ι) ≤ τ ω then V t ω else 0) ∈ S :=
  hI.mem_of_norm_le (hV.ite_Ioc hσ hτ) hVS fun t ω ↦ by split_ifs <;> simp

/-- **Stopping the integrand.** If the paths of the integrator are almost surely right-continuous,
then for every stopping time `τ` the integral of the restriction of `V` to the times `t ≤ τ` is the
integral of `V` stopped at `τ`. -/
theorem indist_ite_le (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S)
    (hτ : IsStoppingTime 𝓕 τ) :
    I (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) ≡ᵐ[P]
      stoppedProcess (I V) τ := by
  obtain ⟨σ, hσ, hfin, -, hle, hlim⟩ := hτ.exists_seq_antitone_finite_range_tendsto
  have h_lim (t : ι) (ω : Ω) :
      Tendsto (fun n ↦ if (t : WithTop ι) ≤ σ n ω then V t ω else 0) atTop
        (𝓝 (if (t : WithTop ι) ≤ τ ω then V t ω else 0)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases h : (t : WithTop ι) ≤ τ ω
    · exact .of_forall fun n ↦ by simp [h, h.trans (hle n ω)]
    · filter_upwards [(hlim ω).eventually (Iio_mem_nhds (not_le.1 h))] with n hn
      simp [h, not_le.2 hn]
  obtain ⟨φ, hφ, hφ_lim⟩ := (hI.tendstoUcp (fun n ↦ hI.ite_le_mem hV hVS (hσ n)) hVS
    (fun n t ω ↦ by split_ifs <;> simp) h_lim).exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hφ_lim, hI.ae_isRightContinuous hX hV hVS, ae_all_iff.2 fun n ↦
    hI.indist_ite_le_of_finite_range hV hVS (hσ n) (hfin n)] with ω hω h_right h_eq t
  refine tendsto_nhds_unique ((hω t).tendsto_at self_mem_Iic) ?_
  simp only [h_eq _ t, stoppedProcess_eq_stoppedValue_apply]
  have h_min : Tendsto (fun n ↦ min (t : WithTop ι) (σ (φ n) ω)) atTop
      (𝓝 (min (t : WithTop ι) (τ ω))) :=
    tendsto_const_nhds.min ((hlim ω).comp hφ.tendsto_atTop)
  exact tendsto_stoppedValue_of_tendsto_of_le (I V) (σ := fun n ω ↦ min (t : WithTop ι) (σ (φ n) ω))
    (τ := fun ω ↦ min (t : WithTop ι) (τ ω))
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)) h_min
    (.of_forall fun n ↦ min_le_min_left _ (hle _ ω)) (continuousWithinAt_Ioi_iff_Ici.1 (h_right _))

/-- **Integral over a stochastic interval.** For stopping times `σ ≤ τ`, the integral of the
restriction of `V` to `⟧σ, τ⟧` is the difference of the integrals of `V` stopped at `τ` and at `σ`.
-/
theorem indist_ite_Ioc (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S)
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (hστ : σ ≤ τ) :
    I (fun (t : ι) ω ↦ if σ ω < t ∧ (t : WithTop ι) ≤ τ ω then V t ω else 0) ≡ᵐ[P]
      stoppedProcess (I V) τ - stoppedProcess (I V) σ := by
  have h_eq : (fun (t : ι) ω ↦ if σ ω < t ∧ (t : WithTop ι) ≤ τ ω then V t ω else 0) =
      (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) -
        fun (t : ι) ω ↦ if (t : WithTop ι) ≤ σ ω then V t ω else 0 := by
    ext t ω
    rcases lt_or_ge (σ ω) t with h | h
    · simp [h, h.not_ge]
    · simp [h, h.not_gt, h.trans (hστ ω)]
  rw [h_eq]
  exact (hI.sub (hI.ite_le_mem hV hVS hτ) (hI.ite_le_mem hV hVS hσ)).trans
    ((hI.indist_ite_le hX hV hVS hτ).sub (hI.indist_ite_le hX hV hVS hσ))

/-- **Locality of the integral.** If two predictable processes agree almost surely up to a stopping
time `τ`, then so do their integrals. -/
theorem stoppedProcess_indist_of_forall_le (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S)
    (hW : IsStronglyPredictable 𝓕 W) (hWS : W ∈ S) (hτ : IsStoppingTime 𝓕 τ)
    (h : ∀ᵐ ω ∂P, ∀ t : ι, t ≤ τ ω → V t ω = W t ω) :
    stoppedProcess (I V) τ ≡ᵐ[P] stoppedProcess (I W) τ := by
  refine (hI.indist_ite_le hX hV hVS hτ).symm.trans
    ((hI.congr (hI.ite_le_mem hV hVS hτ) (hI.ite_le_mem hW hWS hτ) ?_).trans
      (hI.indist_ite_le hX hW hWS hτ))
  filter_upwards [h] with ω hω t
  split_ifs with ht
  exacts [hω t ht, rfl]

/-- If a predictable process vanishes almost surely up to a stopping time `τ`, then so does its
integral. -/
theorem stoppedProcess_indist_zero_of_forall_le (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S)
    (hτ : IsStoppingTime 𝓕 τ) (h : ∀ᵐ ω ∂P, ∀ t : ι, t ≤ τ ω → V t ω = 0) :
    stoppedProcess (I V) τ ≡ᵐ[P] 0 :=
  (hI.stoppedProcess_indist_of_forall_le hX hV hVS (isStronglyPredictable_const 𝓕 0)
    hI.zero_mem hτ h).trans (hI.zero.stoppedProcess τ)

/-- The integral of a predictable process which vanishes after a stopping time is constant after
this time. -/
theorem indist_stoppedProcess_of_forall_lt_eq_zero (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S)
    (hτ : IsStoppingTime 𝓕 τ) (h : ∀ᵐ ω ∂P, ∀ t : ι, τ ω < t → V t ω = 0) :
    I V ≡ᵐ[P] stoppedProcess (I V) τ := by
  refine (hI.congr hVS (hI.ite_le_mem hV hVS hτ) ?_).trans (hI.indist_ite_le hX hV hVS hτ)
  filter_upwards [h] with ω hω t
  split_ifs with ht
  exacts [rfl, hω t (not_le.1 ht)]

/-- **Stopping the integrator is stopping the integrand**: the integral of `V` against the stopped
process `X^τ` is the integral against `X` of the restriction of `V` to the times `t ≤ τ`. -/
theorem indist_ite_le_stoppedProcess_integrator
    (hJ : IsElementaryIntegralExtension B (stoppedProcess X τ) 𝓕 P J S')
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hV : IsStronglyPredictable 𝓕 V)
    (hVJ : V ∈ S') (hVI : V ∈ S) (hτ : IsStoppingTime 𝓕 τ) :
    J V ≡ᵐ[P] I fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0 :=
  (hJ.indist_stoppedProcess_integrator hI hV hVJ hVI).trans (hI.indist_ite_le hX hV hVI hτ).symm

end TauCeti.IsElementaryIntegralExtension
