/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.JumpSum
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.JumpSum
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.Stopping

/-!
# Tail bounds for processes compensated by a local martingale

Let `L` be a real local martingale with `L ⊥ ≥ 0` and let `C ≥ 0`. If `L + C` is at most an
integrable random variable `g` up to a time `T` and a stopping time `ρ`, then
`P(C_T ≥ b) ≤ P(ρ ≤ T) + E[g] / b`
(`ProbabilityTheory.Locally.measure_le_add_div_of_martingale_of_add_le`). Indeed, once `L` is
stopped along a localizing sequence its expectation is nonnegative, so that the expectation of the
stopped `C` is at most `E[g]`.

The theorem is applied at the first time `ρ` at which the norm of a process exceeds a level `a`. If
the jumps of the process are bounded by `c`, its norm is at most `a` before `ρ` and at most `a + c`
at `ρ` (`MeasureTheory.StronglyAdapted.exists_isStoppingTime_norm_le_add`). Write `p` for the
probability that the norm reaches `a` by time `T`. This gives the following bounds.

* `MeasureTheory.StronglyAdapted.measure_le_add_div_of_locally_martingale_sub`: if `U - C` is a
  local martingale and the jumps of `U` are bounded by `c`, then
  `P(C_T ≥ b) ≤ p + (a P(Ω) + c p) / b`.
* `MeasureTheory.StronglyAdapted.measure_le_add_div_of_locally_martingale_sq_norm_sub`: if
  `‖W‖ ^ 2 - C` is a local martingale and the jumps of `W` are bounded by `c`, then
  `P(C_T ≥ b) ≤ p + (a ^ 2 P(Ω) + (a + c) ^ 2 p) / b`.
* `MeasureTheory.StronglyAdapted.measure_le_tsum_eNorm_sub_sq_le`: for a local martingale `W` with
  values in a Hilbert space, the same bound holds for the sum of the squared jumps of `W`.
* `MeasureTheory.StronglyAdapted.measure_le_add_tsum_eNorm_sub_sq_le`: the bound, with a factor `2`,
  for the sum of `C_T` and of the squared jumps.

In these bounds the size `c` of the jumps is multiplied by `p`. They therefore tend to `0` for a
sequence of processes with uniformly bounded jumps which tends to `0` uniformly on `[⊥, T]` in
probability, on letting first `p` and then `a` tend to `0`.

The time set is a second countable conditionally complete linear order, which may have gaps and a
greatest element. The filtration is right-continuous but need not be complete. As in
`TauCeti.Probability.Martingale.JumpSum`, the left value of a path at `s` is its limit along `atTop`
on `Iio s`: the left limit, or the value at the predecessor of `s` when there is one.

## References

* E. Lenglart, *Relation de domination entre deux processus*, Annales de l'I.H.P. Probabilités et
  statistiques 13 (1977), 171–179.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Section I.3.
* J. Mémin, *Espaces de semi martingales et changement de probabilité*, Zeitschrift für
  Wahrscheinlichkeitstheorie und verwandte Gebiete 52 (1980), 9–39.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Markov's inequality for a function which is at most `h` outside `R` and an event of
arbitrarily small measure, where `h` depends on that event but has integral at most `B`. -/
private theorem measure_le_add_div_of_forall_exists {S : Ω → ℝ≥0∞} {R : Set Ω} {B b : ℝ≥0∞}
    (hb : b ≠ 0) (hb_top : b ≠ ∞)
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∃ h : Ω → ℝ≥0∞, AEMeasurable h P ∧ ∫⁻ ω, h ω ∂P ≤ B ∧
      P (Rᶜ ∩ {ω | h ω < S ω}) ≤ δ) :
    P {ω | b ≤ S ω} ≤ P R + B / b := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  obtain ⟨h, hm, hB, hP⟩ := h δ (by exact_mod_cast hδ)
  have hsub : {ω | b ≤ S ω} ⊆ R ∪ {ω | b ≤ h ω} ∪ (Rᶜ ∩ {ω | h ω < S ω}) := by
    intro ω hω
    by_cases hR : ω ∈ R
    · exact .inl (.inl hR)
    · rcases lt_or_ge (h ω) (S ω) with hS | hS
      · exact .inr ⟨hR, hS⟩
      · exact .inl (.inr (le_trans hω hS))
  calc P {ω | b ≤ S ω}
    _ ≤ P R + P {ω | b ≤ h ω} + P (Rᶜ ∩ {ω | h ω < S ω}) :=
        (measure_mono hsub).trans
          ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
    _ ≤ P R + B / b + δ := by
        gcongr
        exact (meas_ge_le_lintegral_div hm hb hb_top).trans (ENNReal.div_le_div_right hB b)

section Stage

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- The process `1_{σ > ⊥} X^σ` stopped at `ρ` takes the value `0` or a value of `X` before `ρ`. -/
private theorem stoppedProcess_stopIndicator_eq {E : Type*} [Zero E] (X : ι → Ω → E)
    (σ ρ : Ω → WithTop ι) (T : ι) (ω : Ω) :
    stoppedProcess (stopIndicator σ X) ρ T ω = 0 ∨
      ∃ t ≤ T, (t : WithTop ι) ≤ ρ ω ∧ stoppedProcess (stopIndicator σ X) ρ T ω = X t ω := by
  have key (u : ι) : stopIndicator σ X u ω = 0 ∨ ∃ t ≤ u, stopIndicator σ X u ω = X t ω := by
    rcases eq_bot_or_bot_lt (σ ω) with h | h
    · exact .inl (stopIndicator_apply_of_eq_bot h)
    · refine .inr ?_
      rcases le_total (u : WithTop ι) (σ ω) with hu | hu
      · exact ⟨u, le_rfl, stopIndicator_apply_of_le h hu⟩
      · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hu)
        have hvu : v ≤ u := WithTop.coe_le_coe.1 (hv.trans_le hu)
        exact ⟨v, hvu, by rw [stopIndicator_apply_eq_of_le hv.ge hvu,
          stopIndicator_apply_of_le h hv.le]⟩
  rcases le_total (T : WithTop ι) (ρ ω) with hT | hT
  · rw [stoppedProcess_eq_of_le hT]
    exact (key T).imp_right fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (WithTop.coe_le_coe.2 ht).trans hT, h⟩
  · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hT)
    have hvu : (ρ ω).untopA = v := by simp [← hv]
    rw [stoppedProcess_eq_of_ge hT, hvu, ← hv]
    exact (key v).imp_right fun ⟨t, ht, h⟩ ↦
      ⟨t, ht.trans (WithTop.coe_le_coe.1 (hv.trans_le hT)), WithTop.coe_le_coe.2 ht, h⟩

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- Before both times, the process `1_{σ > ⊥} X^σ` stopped at `ρ` is `X`. -/
private theorem stoppedProcess_stopIndicator_apply_of_le {E : Type*} [Zero E] (X : ι → Ω → E)
    {σ ρ : Ω → WithTop ι} {s T : ι} {ω : Ω} (hs : s ≤ T) (hσ : T < σ ω) (hρ : T < ρ ω) :
    stoppedProcess (stopIndicator σ X) ρ s ω = X s ω := by
  have hs' : (s : WithTop ι) ≤ T := WithTop.coe_le_coe.2 hs
  rw [stoppedProcess_eq_of_le (hs'.trans hρ.le), stopIndicator_apply_of_lt (hs'.trans_lt hσ)]

variable [IsFiniteMeasure P] {ρ : Ω → WithTop ι} {g : Ω → ℝ} {T : ι}

/-- If `L + C ≤ g` up to `ρ`, for a local martingale `L`, then outside `{ρ ≤ T}` and an event of
small measure `C T` has an upper bound whose integral is at most that of `g`. -/
private theorem exists_compensated_bound {L C : ι → Ω → ℝ}
    (hL : ProbabilityTheory.Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 L P)
    (hLc : ∀ᵐ ω ∂P, IsRightContinuous (L · ω)) (hL0 : 0 ≤ᵐ[P] L ⊥) (hρ : IsStoppingTime 𝓕 ρ)
    (hg : Integrable g P) (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ C t ω)
    (hle : ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ι) ≤ ρ ω → L t ω + C t ω ≤ g ω) {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    ∃ h : Ω → ℝ≥0∞, AEMeasurable h P ∧ ∫⁻ ω, h ω ∂P ≤ ENNReal.ofReal (∫ ω, g ω ∂P) ∧
      P ({ω | ρ ω ≤ T}ᶜ ∩ {ω | h ω < ENNReal.ofReal (C T ω)}) ≤ δ := by
  have hσ := hL.isLocalizingSequence_localSeq
  obtain ⟨k, hk⟩ := ((hσ.tendsto_measure_le T).eventually_le_const hδ).exists
  have hZ := hL.stopIndicator_localSeq k
  set σ := hL.localSeq k
  have hZc : ∀ᵐ ω ∂P, IsRightContinuous (stopIndicator σ L · ω) :=
    ProbabilityTheory.isStable_iff_stopIndicator.1 (𝓕.isStable_ae_isRightContinuous P) L hLc _
      (hσ.isStoppingTime k)
  set N := stoppedProcess (stopIndicator σ L) ρ T
  have hNint : Integrable N P := by
    simp only [N, stoppedProcess_eq_stoppedValue]
    exact hZ.integrable_stoppedValue hZc ((isStoppingTime_const 𝓕 T).min hρ)
      fun _ ↦ min_le_left _ _
  have hN0 : 0 ≤ ∫ ω, N ω ∂P := by
    rw [hZ.integral_stoppedProcess_eq hZc hρ T, stopIndicator_bot]
    exact integral_nonneg_of_ae (hL0.mono fun ω h ↦ indicator_nonneg (fun _ _ ↦ h) ω)
  have hNg : 0 ≤ᵐ[P] fun ω ↦ g ω - N ω := by
    filter_upwards [hC, hle, hL0] with ω hC hle hL0
    refine sub_nonneg.2 ?_
    rcases stoppedProcess_stopIndicator_eq L σ ρ T ω with h | ⟨t, htT, htρ, h⟩
    · have := hle ⊥ bot_le bot_le
      have := hC ⊥ bot_le
      have : 0 ≤ L ⊥ ω := hL0
      simp only [N, h]
      linarith
    · have := hle t htT htρ
      have := hC t htT
      simp only [N, h]
      linarith
  refine ⟨fun ω ↦ ENNReal.ofReal (g ω - N ω), (hg.sub hNint).aemeasurable.ennreal_ofReal, ?_, ?_⟩
  · refine (ofReal_integral_eq_lintegral_ofReal (hg.sub hNint) hNg).symm.trans_le ?_
    rw [integral_sub' hg hNint]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ hN0)
  · refine (measure_mono_ae ?_).trans hk
    filter_upwards [hle] with ω hle hω
    by_contra hσT
    obtain ⟨hρT, hlt⟩ := hω
    have hρT : (T : WithTop ι) < ρ ω := not_le.1 hρT
    refine hlt.not_ge (ENNReal.ofReal_le_ofReal ?_)
    simp only [N, stoppedProcess_stopIndicator_apply_of_le L le_rfl (not_le.1 hσT) hρT]
    linarith [hle T le_rfl hρT.le]

/-- If `‖W‖ ^ 2 ≤ g` up to `ρ`, for a local martingale `W` vanishing at `⊥`, then outside `{ρ ≤ T}`
and an event of small measure the sum of the squared jumps of `W` up to `T` has an upper bound whose
integral is at most that of `g`. -/
private theorem exists_tsum_jump_bound (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [CompleteSpace H] {W W' : ι → Ω → H}
    (hWc : ∀ ω, IsCadlag (W · ω))
    (hWl : ProbabilityTheory.Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 W P)
    (hW0 : ∀ᵐ ω ∂P, W ⊥ ω = 0)
    (hW' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, Tendsto (fun x : Iio s ↦ W x ω) atTop (𝓝 (W' s ω)))
    (hρ : IsStoppingTime 𝓕 ρ) (hg : Integrable g P)
    (hle : ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ι) ≤ ρ ω → ‖W t ω‖ ^ 2 ≤ g ω) {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    ∃ h : Ω → ℝ≥0∞, AEMeasurable h P ∧ ∫⁻ ω, h ω ∂P ≤ ENNReal.ofReal (∫ ω, g ω ∂P) ∧
      P ({ω | ρ ω ≤ T}ᶜ ∩ {ω | h ω < ∑' s : Ioc ⊥ T, ‖W s ω - W' s ω‖ₑ ^ 2}) ≤ δ := by
  borelize ι
  have hσ := hWl.isLocalizingSequence_localSeq
  obtain ⟨k, hk⟩ := ((hσ.tendsto_measure_le T).eventually_le_const hδ).exists
  have hZ := hWl.stopIndicator_localSeq k
  set σ := hWl.localSeq k
  have hZc : ∀ ω, IsCadlag (stopIndicator σ W · ω) :=
    ProbabilityTheory.isStable_iff_stopIndicator.1 𝓕.isStable_isCadlag W hWc _ (hσ.isStoppingTime k)
  set N := stoppedProcess (stopIndicator σ W) ρ with hNdef
  have hN : Martingale N 𝓕 P := hZ.stoppedProcess
    (hZ.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hZc ω).isRightContinuous) (.of_forall fun ω ↦ (hZc ω).isRightContinuous) hρ
  have hNc (ω : Ω) : IsCadlag (N · ω) := (hZc ω).stoppedProcess
  obtain ⟨N', hN'⟩ := exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag (P := P)
    (.of_forall hNc)
  obtain ⟨h, hm, hSh, hhN⟩ := hN.exists_aemeasurable_tsum_eNorm_sub_sq_le 𝕜 (r := ⊥) (t := T)
    (.of_forall fun ω ↦ (hNc ω).isRightContinuous.isRightContinuousOn)
    (hN'.mono fun ω h s _ ↦ h.1 s)
  have hg0 : 0 ≤ᵐ[P] g := hle.mono fun ω h ↦ (sq_nonneg _).trans (h ⊥ bot_le bot_le)
  refine ⟨h, hm, hhN.trans ?_, ?_⟩
  · rw [ofReal_integral_eq_lintegral_ofReal hg hg0]
    refine lintegral_mono_ae ?_
    filter_upwards [hle, hW0, hg0] with ω hle hW0 hg0
    have hbot : N ⊥ ω = 0 := by
      rcases stoppedProcess_stopIndicator_eq W σ ρ ⊥ ω with h | ⟨t, ht, -, h⟩
      · exact h
      · rw [hNdef, h, le_bot_iff.1 ht, hW0]
    rw [hbot, sub_zero, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases stoppedProcess_stopIndicator_eq W σ ρ T ω with h | ⟨t, htT, htρ, h⟩
    · simpa [hNdef, h] using hg0
    · simpa only [hNdef, h] using hle t htT htρ
  · refine (measure_mono_ae ?_).trans hk
    filter_upwards [hSh, hW', hN'] with ω hSh hW' hN' hω
    by_contra hσT
    obtain ⟨hρT, hlt⟩ := hω
    have heq (s : ι) (hs : s ≤ T) : N s ω = W s ω :=
      stoppedProcess_stopIndicator_apply_of_le W hs (not_le.1 hσT) (not_le.1 hρT)
    refine hlt.not_ge ((tsum_congr fun s ↦ ?_).trans_le hSh)
    have : Nonempty (Iio (s : ι)) := ⟨⟨⊥, s.property.1⟩⟩
    have hlim : N' s ω = W' s ω := tendsto_nhds_unique (hN'.1 s)
      ((hW' s s.property).congr fun x ↦ (heq x (x.property.le.trans s.property.2)).symm)
    rw [heq s s.property.2, hlim]

end Stage

end TauCeti

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Tail bound for a nonnegative process compensated by a local martingale.** Let `L` be a real
local martingale with almost surely right-continuous paths and `L ⊥ ≥ 0`, and let `C` be a process
which is nonnegative up to time `T`. If `L + C` is at most an integrable random variable `g` up to
`T` and up to a stopping time `ρ`, then `P(C_T ≥ b) ≤ P(ρ ≤ T) + E[g] / b` for every `b > 0`.
Nothing is assumed on the measurability or the paths of `C`, and the filtration is arbitrary. -/
theorem ProbabilityTheory.Locally.measure_le_add_div_of_martingale_of_add_le [LinearOrder ι]
    [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    {𝓕 : Filtration ι mΩ} [IsFiniteMeasure P] {L C : ι → Ω → ℝ}
    (hL : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 L P)
    (hLc : ∀ᵐ ω ∂P, IsRightContinuous (L · ω)) (hL0 : 0 ≤ᵐ[P] L ⊥) {ρ : Ω → WithTop ι}
    (hρ : IsStoppingTime 𝓕 ρ) {g : Ω → ℝ} (hg : Integrable g P) {T : ι}
    (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ C t ω)
    (hle : ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ι) ≤ ρ ω → L t ω + C t ω ≤ g ω) {b : ℝ} (hb : 0 < b) :
    P {ω | b ≤ C T ω} ≤
      P {ω | ρ ω ≤ T} + ENNReal.ofReal (∫ ω, g ω ∂P) / ENNReal.ofReal b :=
  (measure_mono fun _ hω ↦ ENNReal.ofReal_le_ofReal hω).trans <|
    TauCeti.measure_le_add_div_of_forall_exists (ENNReal.ofReal_pos.2 hb).ne' ENNReal.ofReal_ne_top
      fun _ hδ ↦ TauCeti.exists_compensated_bound hL hLc hL0 hρ hg hC hle hδ

namespace MeasureTheory.StronglyAdapted

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]

/-- **The first passage above a level of a process with bounded jumps.** Let `V` be an adapted
process with right-continuous paths, for a right-continuous filtration. Suppose that almost surely
`‖V ⊥‖ ≤ a + c` and, at every time `s` of `(⊥, T]`, the path has a left value `V' s ω` and a jump of
norm at most `c`. Then there is a stopping time `ρ` before which `‖V‖ ≤ a`, up to which (and up to
time `T`) `‖V‖ ≤ a + c` almost surely, and which can only occur by time `T` if `‖V‖` reaches `a` by
time `T`. -/
theorem exists_isStoppingTime_norm_le_add {E : Type*} [NormedAddCommGroup E] {V V' : ι → Ω → E}
    (hV : StronglyAdapted 𝓕 V) (hVc : ∀ ω, IsRightContinuous (V · ω)) {a c : ℝ} {T : ι}
    (hbot : ∀ᵐ ω ∂P, ‖V ⊥ ω‖ ≤ a + c)
    (hV' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, Tendsto (fun x : Iio s ↦ V x ω) atTop (𝓝 (V' s ω)))
    (hjump : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, ‖V s ω - V' s ω‖ ≤ c) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ (∀ ω, ρ ω ≤ T → ∃ t ≤ T, a ≤ ‖V t ω‖) ∧
      (∀ ω (t : ι), t < ρ ω → ‖V t ω‖ ≤ a) ∧
        ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ι) ≤ ρ ω → ‖V t ω‖ ≤ a + c := by
  have hVnc (ω : Ω) : IsRightContinuous fun t ↦ ‖V t ω‖ := fun t ↦ (hVc ω t).norm
  have hlt (ω : Ω) (t : ι) (ht : t < Function.hittingAfter (fun t ↦ ‖V t ω‖) (Ioi a) ⊥) :
      ‖V t ω‖ ≤ a := not_lt.1 (Function.notMem_of_lt_hittingAfter bot_le ht)
  refine ⟨fun ω ↦ Function.hittingAfter (fun t ↦ ‖V t ω‖) (Ioi a) ⊥,
    Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
      (fun t ↦ (hV t).norm.measurable) hVnc isOpen_Ioi ⊥, fun ω hω ↦ ?_, hlt, ?_⟩
  · obtain ⟨u, hu, -, hmem⟩ := (hVnc ω).exists_hittingAfter_eq_and_mem_closure
      (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
    rw [closure_Ioi] at hmem
    exact ⟨u, WithTop.coe_le_coe.1 (hu.symm.trans_le hω), hmem⟩
  · filter_upwards [hbot, hV', hjump] with ω hbot hV' hjump t htT ht
    rcases eq_bot_or_bot_lt t with rfl | hpos
    · exact hbot
    have : Nonempty (Iio t) := ⟨⟨⊥, hpos⟩⟩
    have hleft : ‖V' t ω‖ ≤ a := le_of_tendsto' (hV' t ⟨hpos, htT⟩).norm fun x ↦
      hlt ω x ((WithTop.coe_lt_coe.2 x.property).trans_le ht)
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hleft (hjump t ⟨hpos, htT⟩))

/-- The integral of `x + y 1_R` is at most `x P(Ω) + y p` when `P(R) ≤ p`. -/
private theorem ofReal_integral_const_add_indicator_le [IsFiniteMeasure P] {R : Set Ω}
    (hR : MeasurableSet R) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {p : ℝ≥0∞} (hp : P R ≤ p) :
    ENNReal.ofReal (∫ ω, x + R.indicator (fun _ ↦ y) ω ∂P) ≤
      ENNReal.ofReal x * P univ + ENNReal.ofReal y * p := by
  calc ENNReal.ofReal (∫ ω, x + R.indicator (fun _ ↦ y) ω ∂P)
    _ = ∫⁻ ω, ENNReal.ofReal (x + R.indicator (fun _ ↦ y) ω) ∂P :=
        ofReal_integral_eq_lintegral_ofReal
          ((integrable_const x).add ((integrable_const y).indicator hR))
          (.of_forall fun ω ↦ add_nonneg hx (indicator_nonneg (fun _ _ ↦ hy) ω))
    _ = ∫⁻ ω, ENNReal.ofReal x + R.indicator (fun _ ↦ ENNReal.ofReal y) ω ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ R <;> simp [hω, ENNReal.ofReal_add hx hy]
    _ = ENNReal.ofReal x * P univ + ENNReal.ofReal y * P R := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hR]
    _ ≤ _ := by gcongr

variable [IsFiniteMeasure P] {a c : ℝ} {T : ι}

/-- **Tail bound in terms of a compensated process with bounded jumps.** Let `U` be a real adapted
process with right-continuous paths, whose jumps in `(⊥, T]` are at most `c` in absolute value, and
let `C` be a nonnegative process such that `U - C` is a local martingale with almost surely
right-continuous paths, and `C ⊥ ≤ U ⊥ ≤ a + c`. If `p` is the probability that `|U|` reaches `a` by
time `T`, then `P(C_T ≥ b) ≤ p + (a P(Ω) + c p) / b`. The jumps of `U` only enter the bound through
the event of probability `p`. -/
theorem measure_le_add_div_of_locally_martingale_sub {U U' C : ι → Ω → ℝ}
    (hU : StronglyAdapted 𝓕 U) (hUc : ∀ ω, IsRightContinuous (U · ω))
    (hUC : ProbabilityTheory.Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (U - C) P)
    (hCc : ∀ᵐ ω ∂P, IsRightContinuous (C · ω)) (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ C t ω)
    (hCU : C ⊥ ≤ᵐ[P] U ⊥) (hbot : ∀ᵐ ω ∂P, |U ⊥ ω| ≤ a + c)
    (hU' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, Tendsto (fun x : Iio s ↦ U x ω) atTop (𝓝 (U' s ω)))
    (hjump : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, |U s ω - U' s ω| ≤ c) (ha : 0 ≤ a) (hc : 0 ≤ c) {b : ℝ}
    (hb : 0 < b) :
    P {ω | b ≤ C T ω} ≤ P {ω | ∃ t ≤ T, a ≤ |U t ω|} +
      (ENNReal.ofReal a * P univ + ENNReal.ofReal c * P {ω | ∃ t ≤ T, a ≤ |U t ω|}) /
        ENNReal.ofReal b := by
  obtain ⟨ρ, hρ, hreach, hlt, hle⟩ := hU.exists_isStoppingTime_norm_le_add hUc hbot hU' hjump
  have hR : MeasurableSet {ω | ρ ω ≤ T} := 𝓕.le T _ (hρ T)
  refine (hUC.measure_le_add_div_of_martingale_of_add_le ?_ ?_ hρ
    (g := fun ω ↦ a + {ω | ρ ω ≤ T}.indicator (fun _ ↦ c) ω)
    ((integrable_const a).add ((integrable_const c).indicator hR)) hC ?_ hb).trans ?_
  · filter_upwards [hCc] with ω hCc t using (hUc ω t).sub (hCc t)
  · filter_upwards [hCU] with ω h using sub_nonneg.2 h
  · filter_upwards [hle] with ω hle t htT ht
    simp only [Pi.sub_apply, sub_add_cancel]
    refine (le_abs_self _).trans ?_
    by_cases h : ρ ω ≤ T
    · simpa [h] using hle t htT ht
    · simpa [h] using hlt ω t ((WithTop.coe_le_coe.2 htT).trans_lt (not_le.1 h))
  · gcongr
    · exact hreach _
    · exact ofReal_integral_const_add_indicator_le hR ha hc (measure_mono hreach)

section SquaredNorm

variable {E : Type*} [NormedAddCommGroup E] {W W' : ι → Ω → E}

/-- An adapted process `W` vanishing at `⊥` with jumps of norm at most `c` has `‖W‖ ^ 2` bounded, up
to a stopping time which only occurs by time `T` if `‖W‖` reaches `a`, by a random variable of
integral at most `a ^ 2 P(Ω) + (a + c) ^ 2 p`. -/
private theorem exists_isStoppingTime_sq_norm_le (hW : StronglyAdapted 𝓕 W)
    (hWc : ∀ ω, IsRightContinuous (W · ω)) (hW0 : ∀ᵐ ω ∂P, W ⊥ ω = 0)
    (hW' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, Tendsto (fun x : Iio s ↦ W x ω) atTop (𝓝 (W' s ω)))
    (hjump : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, ‖W s ω - W' s ω‖ ≤ c) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∃ (ρ : Ω → WithTop ι) (g : Ω → ℝ), IsStoppingTime 𝓕 ρ ∧ Integrable g P ∧
      P {ω | ρ ω ≤ T} ≤ P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖} ∧
      ENNReal.ofReal (∫ ω, g ω ∂P) ≤ ENNReal.ofReal (a ^ 2) * P univ +
        ENNReal.ofReal ((a + c) ^ 2) * P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖} ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ι) ≤ ρ ω → ‖W t ω‖ ^ 2 ≤ g ω := by
  obtain ⟨ρ, hρ, hreach, hlt, hle⟩ := hW.exists_isStoppingTime_norm_le_add hWc
    (hW0.mono fun ω h ↦ by simpa [h] using add_nonneg ha hc) hW' hjump
  have hR : MeasurableSet {ω | ρ ω ≤ T} := 𝓕.le T _ (hρ T)
  have hp : P {ω | ρ ω ≤ T} ≤ P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖} := measure_mono hreach
  refine ⟨ρ, fun ω ↦ a ^ 2 + {ω | ρ ω ≤ T}.indicator (fun _ ↦ (a + c) ^ 2) ω, hρ,
    (integrable_const _).add ((integrable_const _).indicator hR), hp,
    ofReal_integral_const_add_indicator_le hR (sq_nonneg _) (sq_nonneg _) hp, ?_⟩
  filter_upwards [hle] with ω hle t htT ht
  by_cases h : ρ ω ≤ T
  · have := pow_le_pow_left₀ (norm_nonneg _) (hle t htT ht) 2
    simpa [h] using this.trans (le_add_of_nonneg_left (sq_nonneg a))
  · have := hlt ω t ((WithTop.coe_le_coe.2 htT).trans_lt (not_le.1 h))
    simpa [h] using pow_le_pow_left₀ (norm_nonneg _) this 2

/-- **Tail bound for the compensator of a squared norm.** Let `W` be an adapted process with values
in a normed space, with right-continuous paths vanishing at `⊥` whose jumps in `(⊥, T]` have norm at
most `c`, and let `C` be a nonnegative process with `C ⊥ = 0` such that `‖W‖ ^ 2 - C` is a local
martingale with almost surely right-continuous paths. If `p` is the probability that `‖W‖` reaches
`a` by time `T`, then `P(C_T ≥ b) ≤ p + (a ^ 2 P(Ω) + (a + c) ^ 2 p) / b`. For a locally
square-integrable martingale `W`, this applies to its predictable quadratic variation. -/
theorem measure_le_add_div_of_locally_martingale_sq_norm_sub {C : ι → Ω → ℝ}
    (hW : StronglyAdapted 𝓕 W) (hWc : ∀ ω, IsRightContinuous (W · ω))
    (hW0 : ∀ᵐ ω ∂P, W ⊥ ω = 0)
    (hWC : ProbabilityTheory.Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
      (fun t ω ↦ ‖W t ω‖ ^ 2 - C t ω) P)
    (hCc : ∀ᵐ ω ∂P, IsRightContinuous (C · ω)) (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ C t ω)
    (hC0 : ∀ᵐ ω ∂P, C ⊥ ω = 0)
    (hW' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, Tendsto (fun x : Iio s ↦ W x ω) atTop (𝓝 (W' s ω)))
    (hjump : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, ‖W s ω - W' s ω‖ ≤ c) (ha : 0 ≤ a) (hc : 0 ≤ c) {b : ℝ}
    (hb : 0 < b) :
    P {ω | b ≤ C T ω} ≤ P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖} +
      (ENNReal.ofReal (a ^ 2) * P univ +
        ENNReal.ofReal ((a + c) ^ 2) * P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖}) / ENNReal.ofReal b := by
  obtain ⟨ρ, g, hρ, hg, hp, hgp, hle⟩ :=
    hW.exists_isStoppingTime_sq_norm_le hWc hW0 hW' hjump ha hc
  refine (hWC.measure_le_add_div_of_martingale_of_add_le ?_ ?_ hρ hg hC
    (hle.mono fun ω h t htT ht ↦ by simpa using h t htT ht) hb).trans (by gcongr)
  · filter_upwards [hCc] with ω hCc t using ((hWc ω t).norm.pow 2).sub (hCc t)
  · filter_upwards [hW0, hC0] with ω hW0 hC0
    simp [hW0, hC0]

variable (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]

include 𝕜

/-- **Tail bound for the squared jumps of a local martingale.** Let `W` be an adapted local
martingale with values in a Hilbert space, with càdlàg paths vanishing at `⊥`, whose jumps in
`(⊥, T]` have norm at most `c`. If `p` is the probability that `‖W‖` reaches `a` by time `T`, then
`P(∑ s ∈ (⊥, T], ‖ΔW s‖ ^ 2 ≥ b) ≤ p + (a ^ 2 P(Ω) + (a + c) ^ 2 p) / b`. The left value `W' s ω` is
the limit of the path along `atTop` on `Iio s`, so that on `ℕ` the jumps are the increments. The sum
of the squared jumps is not assumed to be measurable. -/
theorem measure_le_tsum_eNorm_sub_sq_le (hW : StronglyAdapted 𝓕 W) (hWc : ∀ ω, IsCadlag (W · ω))
    (hW0 : ∀ᵐ ω ∂P, W ⊥ ω = 0)
    (hWl : ProbabilityTheory.Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 W P)
    (hW' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, Tendsto (fun x : Iio s ↦ W x ω) atTop (𝓝 (W' s ω)))
    (hjump : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, ‖W s ω - W' s ω‖ ≤ c) (ha : 0 ≤ a) (hc : 0 ≤ c) {b : ℝ≥0∞}
    (hb : b ≠ 0) (hb_top : b ≠ ∞) :
    P {ω | b ≤ ∑' s : Ioc ⊥ T, ‖W s ω - W' s ω‖ₑ ^ 2} ≤ P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖} +
      (ENNReal.ofReal (a ^ 2) * P univ +
        ENNReal.ofReal ((a + c) ^ 2) * P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖}) / b := by
  obtain ⟨ρ, g, hρ, hg, hp, hgp, hle⟩ := hW.exists_isStoppingTime_sq_norm_le
    (fun ω ↦ (hWc ω).isRightContinuous) hW0 hW' hjump ha hc
  exact (TauCeti.measure_le_add_div_of_forall_exists hb hb_top fun _ hδ ↦
    TauCeti.exists_tsum_jump_bound 𝕜 hWc hWl hW0 hW' hρ hg hle hδ).trans (by gcongr)

/-- **Tail bound for the compensator and the squared jumps of a local martingale.** Let `W` be as in
`MeasureTheory.StronglyAdapted.measure_le_tsum_eNorm_sub_sq_le`, and let `C` be a nonnegative
process with `C ⊥ = 0` such that `‖W‖ ^ 2 - C` is a local martingale with almost surely
right-continuous paths, for instance the predictable quadratic variation of `W`. If `p` is the
probability that `‖W‖` reaches `a` by time `T`, then
`P(C_T + ∑ s ∈ (⊥, T], ‖ΔW s‖ ^ 2 ≥ b) ≤ p + 2 (a ^ 2 P(Ω) + (a + c) ^ 2 p) / b`. -/
theorem measure_le_add_tsum_eNorm_sub_sq_le {C : ι → Ω → ℝ} (hW : StronglyAdapted 𝓕 W)
    (hWc : ∀ ω, IsCadlag (W · ω)) (hW0 : ∀ᵐ ω ∂P, W ⊥ ω = 0)
    (hWl : ProbabilityTheory.Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 W P)
    (hWC : ProbabilityTheory.Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
      (fun t ω ↦ ‖W t ω‖ ^ 2 - C t ω) P)
    (hCc : ∀ᵐ ω ∂P, IsRightContinuous (C · ω)) (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ C t ω)
    (hC0 : ∀ᵐ ω ∂P, C ⊥ ω = 0)
    (hW' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, Tendsto (fun x : Iio s ↦ W x ω) atTop (𝓝 (W' s ω)))
    (hjump : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, ‖W s ω - W' s ω‖ ≤ c) (ha : 0 ≤ a) (hc : 0 ≤ c) {b : ℝ≥0∞}
    (hb : b ≠ 0) (hb_top : b ≠ ∞) :
    P {ω | b ≤ ENNReal.ofReal (C T ω) + ∑' s : Ioc ⊥ T, ‖W s ω - W' s ω‖ₑ ^ 2} ≤
      P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖} +
        2 * (ENNReal.ofReal (a ^ 2) * P univ +
          ENNReal.ofReal ((a + c) ^ 2) * P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖}) / b := by
  obtain ⟨ρ, g, hρ, hg, hp, hgp, hle⟩ := hW.exists_isStoppingTime_sq_norm_le
    (fun ω ↦ (hWc ω).isRightContinuous) hW0 hW' hjump ha hc
  have hLc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ‖W t ω‖ ^ 2 - C t ω := by
    filter_upwards [hCc] with ω hCc t
      using (((hWc ω).isRightContinuous t).norm.pow 2).sub (hCc t)
  have hL0 : 0 ≤ᵐ[P] fun ω ↦ ‖W ⊥ ω‖ ^ 2 - C ⊥ ω := by
    filter_upwards [hW0, hC0] with ω hW0 hC0
    simp [hW0, hC0]
  refine (TauCeti.measure_le_add_div_of_forall_exists (R := {ω | ρ ω ≤ T})
    (B := 2 * ENNReal.ofReal (∫ ω, g ω ∂P)) hb hb_top fun δ hδ ↦ ?_).trans (by gcongr)
  obtain ⟨h₁, hm₁, hB₁, hP₁⟩ := TauCeti.exists_compensated_bound hWC hLc hL0 hρ hg hC
    (hle.mono fun ω h t htT ht ↦ by simpa using h t htT ht) (ENNReal.half_pos hδ.ne')
  obtain ⟨h₂, hm₂, hB₂, hP₂⟩ :=
    TauCeti.exists_tsum_jump_bound 𝕜 hWc hWl hW0 hW' hρ hg hle (ENNReal.half_pos hδ.ne')
  refine ⟨h₁ + h₂, hm₁.add hm₂, ?_, ?_⟩
  · simp only [Pi.add_apply]
    rw [lintegral_add_left' hm₁, two_mul]
    exact add_le_add hB₁ hB₂
  · refine (measure_mono ?_).trans <| (measure_union_le _ _).trans <|
      (add_le_add hP₁ hP₂).trans_eq (ENNReal.add_halves δ)
    rintro ω ⟨hR, hω⟩
    by_contra hnot
    simp only [mem_union, mem_inter_iff, not_or, not_and, mem_ofPred_eq, not_lt] at hnot
    exact (add_le_add (hnot.1 hR) (hnot.2 hR)).not_gt hω

end SquaredNorm

end MeasureTheory.StronglyAdapted
