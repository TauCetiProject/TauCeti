/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.Foretellable.Basic
public import TauCeti.Probability.Process.Jump.At
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.PredictableTime

/-!
# Jumps of local martingales at predictable times

A local martingale does not jump in conditional mean at a predictable time: if `M` is a local
martingale and `S` a foretellable time at which the jump `ΔM_S 1_{S < ∞}` is integrable, then
`E[ΔM_S 1_{S < ∞} | 𝓕_{S−}] = 0`. Consequently, let `X - C` be a local martingale where `C` is
predictable and its paths have left limits, and let `S` be a foretellable time at which the jump of
`X` is integrable. Then the jump of `C` is the conditional expectation of the jump of `X` given the
strict past:
`ΔC_S 1_{S < ∞} = E[ΔX_S 1_{S < ∞} | 𝓕_{S−}]`.
Without this integrability, there are events `G n` of `𝓕_{S−}` which exhaust `{S < ∞}`, on which the
jump of `X` is integrable and `1_{G n} ΔC_S = E[1_{G n} ΔX_S | 𝓕_{S−}]`.

The measure is finite and the values are in a Banach space. No condition is imposed on the
filtration, and the time index may have gaps or a last element. The statements are made for
foretellable times (`TauCeti.IsForetellable`). They apply to every predictable time when the
filtration is right-continuous and the time index is conditionally complete with a second-countable
order topology, through `MeasureTheory.IsPredictableTime.isForetellable`.

## Main statements

* `ProbabilityTheory.IsLocalMartingale.setIntegral_jumpAt_eq_zero`: the jump of a local martingale
  at a foretellable time `S` has integral `0` over every event of `𝓕_{S−}`.
* `ProbabilityTheory.IsLocalMartingale.condExp_jumpAt_ae_eq_zero`: the jump of a local martingale at
  a foretellable time has zero conditional mean given the strict past.
* `ProbabilityTheory.IsLocalMartingale.ae_jumpAt_sub`: if `X - C` is a local martingale and the
  paths of `C` almost surely have left limits, then the jump of `X - C` is the difference of the
  jumps of `X` and `C`.
* `ProbabilityTheory.IsLocalMartingale.indicator_jumpAt_ae_eq_condExp`,
  `ProbabilityTheory.IsLocalMartingale.jumpAt_ae_eq_condExp`: the jumps of the predictable part `C`
  of a decomposition `X = (X - C) + C`.
* `ProbabilityTheory.IsLocalMartingale.exists_indicator_jumpAt_ae_eq_condExp`: events of the strict
  past on which the jump of `X` is integrable exhaust `{S < ∞}`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §13.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter V.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I.

## Provenance

The statements on the integral and the conditional mean of the jump of a local martingale, and on
the jumps of the predictable part, follow
`BrownianMotion/MartingaleStructure/CompensatorJump.lean` of
[brownian-motion](https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Copyright (c) 2026 Rémy Degenne, Apache 2.0:
declarations `IsLocalMartingale.setIntegral_jumpAt_eq_zero`,
`IsLocalMartingale.condExp_jumpAt_eq_zero`, `IsLocalMartingale.ae_jumpAt_sub`,
`IsLocalMartingale.indicator_jumpAt_ae_eq_condExp` and
`IsLocalMartingale.jumpAt_ae_eq_condExp`. They are restated for foretellable times on a general
linearly ordered time index, and proved from the lemmas of this library.
`IsLocalMartingale.exists_indicator_jumpAt_ae_eq_condExp` extends the declaration
`IsCompensator.exists_indicator_jumpAt_ae_eq_condExp` of the same file to every decomposition
`X = (X - C) + C`, without integrability of the variation.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped Topology

namespace ProbabilityTheory.IsLocalMartingale

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {M X C : ι → Ω → E} {S : Ω → WithTop ι}

/-- Let `X - C` be a local martingale, where the paths of `C` almost surely have left limits. Then,
at every random time `S`, the jump of `X - C` is almost surely the difference of the jumps of `X`
and of `C`. -/
theorem ae_jumpAt_sub (hXC : IsLocalMartingale (X - C) 𝓕 P)
    (hC : ∀ᵐ ω ∂P, ∀ t, ∃ l, Tendsto (C · ω) (𝓝[<] t) (𝓝 l)) (S : Ω → WithTop ι) :
    jumpAt (X - C) S =ᵐ[P] jumpAt X S - jumpAt C S := by
  filter_upwards [hXC.ae_isCadlag, hC] with ω hω hCω
  refine jumpAt_sub (fun t ↦ ?_) hCω
  obtain ⟨l, hl⟩ := hCω t
  obtain ⟨r, hr⟩ := hω.tendsto_nhdsLT t
  exact ⟨_, (hr.add hl).congr fun s ↦ sub_add_cancel (X s ω) (C s ω)⟩

variable [SecondCountableTopology ι] [IsFiniteMeasure P] [CompleteSpace E]

/-- For a martingale `N` with càdlàg paths, the jump at a foretellable time `S` is integrable on
`{S ≤ t}` and has zero conditional expectation there. -/
private lemma integrable_indicator_jumpAt_and_condExp_ae_eq_zero {N : ι → Ω → E}
    (hN : Martingale N 𝓕 P) (hc : ∀ ω, IsCadlag (N · ω)) (hS : IsForetellable 𝓕 S P) (t : ι) :
    Integrable ({ω | S ω ≤ t}.indicator (jumpAt N S)) P ∧
      P[{ω | S ω ≤ t}.indicator (jumpAt N S) | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0 := by
  borelize ι
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (N · ω) := .of_forall fun ω ↦ (hc ω).isRightContinuous
  have hprog := hN.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hc ω).isRightContinuous
  have he : {ω | S ω ≤ t}.indicator (jumpAt N S) = {ω | S ω ≤ t}.indicator
      (stoppedValue N S - stoppedValue (leftLimProcess N) S) := by
    have hsub : {ω | S ω ≤ t} ⊆ {ω | S ω ≠ ⊤} := fun ω hω ↦
      (lt_of_le_of_lt hω (WithTop.coe_lt_top _)).ne
    rw [jumpAt_eq_indicator_sub, indicator_indicator, inter_eq_left.2 hsub]
  rw [he]
  refine ⟨?_, hN.condExp_indicator_Iic_sub_leftLimProcess_ae_eq_zero hprog (.of_forall hc) hS t⟩
  rw [indicator_sub']
  exact (hN.integrable_indicator_stoppedValue hrc hS.isStoppingTime _).sub
    (hN.integrable_indicator_stoppedValue_leftLimProcess hprog (.of_forall hc) hS _)

/-- For a local martingale `M` and a foretellable time `S`, there are events of `𝓕_{S−}` which
exhaust `{S < ∞}`, on which the jump of `M` is integrable with zero conditional expectation. -/
private lemma exists_integrable_indicator_jumpAt_and_condExp_ae_eq_zero
    (hM : IsLocalMartingale M 𝓕 P) (hS : IsForetellable 𝓕 S P) :
    ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet[𝓕.leftMeasurableSpace S] (G n)) ∧
      (∀ᵐ ω ∂P, S ω ≠ ⊤ → ∀ᶠ n in atTop, ω ∈ G n) ∧
      ∀ n, Integrable ((G n).indicator (jumpAt M S)) P ∧
        P[(G n).indicator (jumpAt M S) | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0 := by
  obtain ⟨ρ, hρ, h⟩ := locally_iff_stopIndicator.1 (isLocalMartingale_iff.1 hM)
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ι)
  -- On `G n`, the jump of `M` is that of the `n`-th stopped martingale, at a time at most `u n`.
  refine ⟨fun n ↦ {ω | ⊥ < ρ n ω ∧ S ω ≤ ρ n ω} ∩ {ω | S ω ≤ u n}, fun n ↦ ?_, ?_, fun n ↦ ?_⟩
  · refine ((hρ.isStoppingTime n).measurableSet_leftMeasurableSpace_bot_lt_le S).inter ?_
    simpa only [compl_ofPred, not_lt] using
      (𝓕.measurableSet_leftMeasurableSpace_const_lt S (u n)).compl
  · filter_upwards [hρ.tendsto_top] with ω hω hSω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hSω
    filter_upwards [hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top s)),
      hu.eventually_ge_atTop s] with n hρn hun
    exact ⟨⟨bot_le.trans_lt hρn, hs ▸ hρn.le⟩, hs.symm.trans_le (WithTop.coe_le_coe.2 hun)⟩
  · have he : ({ω | ⊥ < ρ n ω ∧ S ω ≤ ρ n ω} ∩ {ω | S ω ≤ u n}).indicator (jumpAt M S) =
        {ω | S ω ≤ u n}.indicator (jumpAt (stopIndicator (ρ n) M) S) := by
      rw [jumpAt_stopIndicator, indicator_indicator, inter_comm]
    rw [he]
    exact integrable_indicator_jumpAt_and_condExp_ae_eq_zero (h n).1 (h n).2 hS (u n)

omit [CompleteSpace E] in
/-- **A local martingale does not jump in mean at a foretellable time**: for a local martingale `M`,
a foretellable time `S` and an event `B` of the strict past `𝓕_{S−}`,
`E[1_B ΔM_S 1_{S < ∞}] = 0`. The content is in the case where the jump is integrable on `B`;
otherwise the Bochner integral is zero by convention. -/
theorem setIntegral_jumpAt_eq_zero (hM : IsLocalMartingale M 𝓕 P) (hS : IsForetellable 𝓕 S P)
    {B : Set Ω} (hB : MeasurableSet[𝓕.leftMeasurableSpace S] B) :
    ∫ ω in B, jumpAt M S ω ∂P = 0 := by
  by_cases hint : IntegrableOn (jumpAt M S) B P
  swap
  · exact integral_undef hint
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  have hm := hS.isStoppingTime.leftMeasurableSpace_le_ambient
  obtain ⟨G, -, hGS, hG⟩ := hM.exists_integrable_indicator_jumpAt_and_condExp_ae_eq_zero hS
  have hzero (n : ℕ) : ∫ ω in B, (G n).indicator (jumpAt M S) ω ∂P = 0 := by
    rw [← setIntegral_condExp hm (hG n).1 hB,
      integral_congr_ae (ae_restrict_of_ae (hG n).2), Pi.zero_def, integral_zero]
  have hlim : Tendsto (fun n ↦ ∫ ω in B, (G n).indicator (jumpAt M S) ω ∂P) atTop
      (𝓝 (∫ ω in B, jumpAt M S ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖jumpAt M S ω‖)
      (fun n ↦ (hG n).1.aestronglyMeasurable.restrict) hint.norm
      (fun n ↦ .of_forall fun ω ↦ norm_indicator_le_norm_self _ _) (ae_restrict_of_ae ?_)
    filter_upwards [hGS] with ω hω
    by_cases hSω : S ω = ⊤
    · have h0 (n : ℕ) : (G n).indicator (jumpAt M S) ω = 0 :=
        indicator_apply_eq_zero.2 fun _ ↦ jumpAt_of_eq_top hSω
      simp only [h0, jumpAt_of_eq_top hSω, tendsto_const_nhds]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω hSω] with n hn
    rw [indicator_of_mem hn]
  simp only [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **A local martingale does not jump in conditional mean at a foretellable time**: for a local
martingale `M` and a foretellable time `S`, `E[ΔM_S 1_{S < ∞} | 𝓕_{S−}] = 0`. The content is in the
case where the jump is integrable; otherwise the conditional expectation is zero by convention. -/
theorem condExp_jumpAt_ae_eq_zero (hM : IsLocalMartingale M 𝓕 P) (hS : IsForetellable 𝓕 S P) :
    P[jumpAt M S | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0 := by
  by_cases hint : Integrable (jumpAt M S) P
  swap
  · exact .of_eq (condExp_of_not_integrable hint)
  exact (ae_eq_condExp_of_forall_setIntegral_eq hS.isStoppingTime.leftMeasurableSpace_le_ambient
    hint (g := 0) (fun _ _ _ ↦ integrableOn_zero)
    (fun _ hA _ ↦ by simpa using (hM.setIntegral_jumpAt_eq_zero hS hA).symm)
    aestronglyMeasurable_zero).symm

/-! ### The jumps of the predictable part -/

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The jump of a predictable process is integrable on the events of the strict past on which it is
bounded. -/
private lemma integrable_indicator_norm_jumpAt_le (hC : IsStronglyPredictable 𝓕 C)
    (hClim : ∀ ω t, ∃ l, Tendsto (C · ω) (𝓝[<] t) (𝓝 l)) (hS : IsStoppingTime 𝓕 S) {G : Set Ω}
    (hG : MeasurableSet[𝓕.leftMeasurableSpace S] G) (k : ℕ) :
    Integrable (({ω | ‖jumpAt C S ω‖ ≤ k} ∩ G).indicator (jumpAt C S)) P := by
  have hψ : StronglyMeasurable[𝓕.leftMeasurableSpace S] (jumpAt C S) :=
    hC.stronglyMeasurable_jumpAt hClim S
  have hKG := (hψ.norm.measurableSet_le (stronglyMeasurable_const (b := (k : ℝ)))).inter hG
  refine .of_bound ((hψ.indicator hKG).mono
    (hS.leftMeasurableSpace_le_ambient)).aestronglyMeasurable k (.of_forall fun ω ↦ ?_)
  rw [norm_indicator_eq_indicator_norm]
  exact indicator_le' (s := {ω | ‖jumpAt C S ω‖ ≤ k} ∩ G) (fun _ h ↦ h.1)
    (fun _ _ ↦ k.cast_nonneg) ω

/-- **Jumps of the predictable part.** Let `X - C` be a local martingale, where `C` is predictable
and its paths have left limits, and let `S` be a foretellable time. On an event `G` of the strict
past `𝓕_{S−}` on which the jump of `X` at `S` is integrable,
`1_G ΔC_S = E[1_G ΔX_S | 𝓕_{S−}]`. No integrability is assumed of the jump of `C`. -/
theorem indicator_jumpAt_ae_eq_condExp (hXC : IsLocalMartingale (X - C) 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hClim : ∀ ω t, ∃ l, Tendsto (C · ω) (𝓝[<] t) (𝓝 l))
    (hS : IsForetellable 𝓕 S P) {G : Set Ω} (hG : MeasurableSet[𝓕.leftMeasurableSpace S] G)
    (hX : IntegrableOn (jumpAt X S) G P) :
    G.indicator (jumpAt C S) =ᵐ[P]
      P[G.indicator (jumpAt X S) | 𝓕.leftMeasurableSpace S] := by
  have hm := hS.isStoppingTime.leftMeasurableSpace_le_ambient
  have hψ : StronglyMeasurable[𝓕.leftMeasurableSpace S] (jumpAt C S) :=
    hC.stronglyMeasurable_jumpAt hClim S
  have hXG : Integrable (G.indicator (jumpAt X S)) P := hX.integrable_indicator (hm _ hG)
  -- Cut down to the events of `𝓕_{S−}` on which the jump of `C` is bounded.
  have hK (k : ℕ) : MeasurableSet[𝓕.leftMeasurableSpace S] {ω | ‖jumpAt C S ω‖ ≤ k} :=
    hψ.norm.measurableSet_le stronglyMeasurable_const
  have key (k : ℕ) : {ω | ‖jumpAt C S ω‖ ≤ k}.indicator (G.indicator (jumpAt C S)) =ᵐ[P]
      {ω | ‖jumpAt C S ω‖ ≤ k}.indicator
        (P[G.indicator (jumpAt X S) | 𝓕.leftMeasurableSpace S]) := by
    have hKG := (hK k).inter hG
    have hCint : Integrable (({ω | ‖jumpAt C S ω‖ ≤ k} ∩ G).indicator (jumpAt C S)) P :=
      integrable_indicator_norm_jumpAt_le hC hClim hS.isStoppingTime hG k
    have hXint : Integrable (({ω | ‖jumpAt C S ω‖ ≤ k} ∩ G).indicator (jumpAt X S)) P := by
      rw [← indicator_indicator]
      exact hXG.indicator (hm _ (hK k))
    rw [indicator_indicator]
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hXint (fun _ _ _ ↦ hCint.integrableOn)
      (fun A hA _ ↦ ?_) (hψ.indicator hKG).aestronglyMeasurable).trans ?_
    · rw [setIntegral_indicator (hm _ hKG), setIntegral_indicator (hm _ hKG)]
      have hCA : IntegrableOn (jumpAt C S) (A ∩ ({ω | ‖jumpAt C S ω‖ ≤ k} ∩ G)) P :=
        ((integrable_indicator_iff (hm _ hKG)).1 hCint).mono_set inter_subset_right
      have hXA : IntegrableOn (jumpAt X S) (A ∩ ({ω | ‖jumpAt C S ω‖ ≤ k} ∩ G)) P :=
        hX.mono_set (inter_subset_right.trans inter_subset_right)
      -- The jump of the local martingale `X - C` has integral zero over this event.
      have hN : jumpAt (X - C) S =ᵐ[P.restrict (A ∩ ({ω | ‖jumpAt C S ω‖ ≤ k} ∩ G))]
          jumpAt X S - jumpAt C S :=
        ae_restrict_of_ae (hXC.ae_jumpAt_sub (.of_forall hClim) S)
      have h0 := hXC.setIntegral_jumpAt_eq_zero hS (hA.inter hKG)
      rw [integral_congr_ae hN, integral_sub' hXA hCA, sub_eq_zero] at h0
      exact h0.symm
    · rw [← indicator_indicator]
      exact condExp_indicator hXG (hK k)
  filter_upwards [ae_all_iff.2 key] with ω hω
  obtain ⟨k, hk⟩ := exists_nat_ge ‖jumpAt C S ω‖
  have hmem : ω ∈ {ω | ‖jumpAt C S ω‖ ≤ k} := hk
  simpa only [indicator_of_mem hmem] using hω k

/-- **Jumps of the predictable part.** Let `X - C` be a local martingale, where `C` is predictable
and its paths have left limits, and let `S` be a foretellable time at which the jump of `X` is
integrable. Then `ΔC_S 1_{S < ∞} = E[ΔX_S 1_{S < ∞} | 𝓕_{S−}]`. -/
theorem jumpAt_ae_eq_condExp (hXC : IsLocalMartingale (X - C) 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hClim : ∀ ω t, ∃ l, Tendsto (C · ω) (𝓝[<] t) (𝓝 l))
    (hS : IsForetellable 𝓕 S P) (hX : Integrable (jumpAt X S) P) :
    jumpAt C S =ᵐ[P] P[jumpAt X S | 𝓕.leftMeasurableSpace S] := by
  simpa only [indicator_univ] using
    hXC.indicator_jumpAt_ae_eq_condExp hC hClim hS (G := univ) MeasurableSet.univ hX.integrableOn

/-- **Jumps of the predictable part, without integrability.** Let `X - C` be a local martingale,
where `C` is predictable and its paths have left limits, and let `S` be a foretellable time. There
are events `G n` of the strict past `𝓕_{S−}`, which almost surely eventually contain every point of
`{S < ∞}`, such that `1_{G n} ΔX_S` is integrable and
`1_{G n} ΔC_S = E[1_{G n} ΔX_S | 𝓕_{S−}]`. -/
theorem exists_indicator_jumpAt_ae_eq_condExp (hXC : IsLocalMartingale (X - C) 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hClim : ∀ ω t, ∃ l, Tendsto (C · ω) (𝓝[<] t) (𝓝 l))
    (hS : IsForetellable 𝓕 S P) :
    ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet[𝓕.leftMeasurableSpace S] (G n)) ∧
      (∀ᵐ ω ∂P, S ω ≠ ⊤ → ∀ᶠ n in atTop, ω ∈ G n) ∧
      (∀ n, Integrable ((G n).indicator (jumpAt X S)) P) ∧
      ∀ n, (G n).indicator (jumpAt C S) =ᵐ[P]
        P[(G n).indicator (jumpAt X S) | 𝓕.leftMeasurableSpace S] := by
  have hm := hS.isStoppingTime.leftMeasurableSpace_le_ambient
  have hψ : StronglyMeasurable[𝓕.leftMeasurableSpace S] (jumpAt C S) :=
    hC.stronglyMeasurable_jumpAt hClim S
  obtain ⟨H, hH, hHS, h⟩ := hXC.exists_integrable_indicator_jumpAt_and_condExp_ae_eq_zero hS
  -- Also bound the jump of `C`, so that the jump of `X = (X - C) + C` is integrable.
  let G (n : ℕ) : Set Ω := {ω | ‖jumpAt C S ω‖ ≤ n} ∩ H n
  have hG (n : ℕ) : MeasurableSet[𝓕.leftMeasurableSpace S] (G n) :=
    (hψ.norm.measurableSet_le stronglyMeasurable_const).inter (hH n)
  have hX (n : ℕ) : Integrable ((G n).indicator (jumpAt X S)) P := by
    have hN : Integrable ((G n).indicator (jumpAt (X - C) S)) P := by
      rw [← indicator_indicator]
      exact (h n).1.indicator (hm _ (hψ.norm.measurableSet_le stronglyMeasurable_const))
    have hψG : Integrable ((G n).indicator (jumpAt C S)) P :=
      integrable_indicator_norm_jumpAt_le hC hClim hS.isStoppingTime (hH n) n
    refine (hN.add hψG).congr ?_
    filter_upwards [hXC.ae_jumpAt_sub (.of_forall hClim) S] with ω hω
    by_cases hωG : ω ∈ G n <;> simp [hωG, hω]
  refine ⟨G, hG, ?_, hX, fun n ↦ hXC.indicator_jumpAt_ae_eq_condExp hC hClim hS (hG n)
    ((integrable_indicator_iff (hm _ (hG n))).1 (hX n))⟩
  filter_upwards [hHS] with ω hω hSω
  obtain ⟨k, hk⟩ := exists_nat_ge ‖jumpAt C S ω‖
  filter_upwards [hω hSω, eventually_ge_atTop k] with n hn hkn
  exact ⟨hk.trans (Nat.cast_le.2 hkn), hn⟩

end ProbabilityTheory.IsLocalMartingale
