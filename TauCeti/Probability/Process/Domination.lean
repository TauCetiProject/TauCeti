/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.Debut
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.HittingTime.Monotone
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppedValue

/-!
# Lenglart's inequality and domination of increasing processes

A process `X` with values in `ℝ≥0∞` is dominated up to time `T` by an increasing process `A` when
`E[X_τ] ≤ E[A_τ]` for every stopping time `τ ≤ T`. For real processes, domination is a condition on
the positive parts: `E[X_τ⁺] ≤ E[A_τ⁺]`. Lenglart's inequality controls the running supremum of `X`
in probability by the size of `A` in probability, without any integrability of `A_T`. The price is a
term involving the jumps of `A`: if `R` is the first time at which `A ≥ η`, then `A` is at most `η`
strictly before `R`, but the jump of `A` at `R` can be large.

The time index is a conditionally complete linear order with a bottom element, Polish for its order
topology. It may have gaps, as `ℕ` does, and a greatest element. The left value of a nondecreasing
path `a` at `t` is written `⨆ s < t, a s`. It is the left limit of `a` at a time which is a limit of
earlier times, the value of `a` at the predecessor of `t` if `t` has one, and `0` at the bottom
time. The jump `Δa_t` of `a` at `t` is `a t - ⨆ s < t, a s`; at the bottom time it is `a ⊥`, which
can be negative for a real path.

## Main statements

* `TauCeti.measure_le_iSup_le_add_div_of_dominated`: **Lenglart's inequality** for processes with
  values in `ℝ≥0∞`,
  `P(ε ≤ sup_{t ≤ T} X_t) ≤ (η P(Ω) + E[sup_{t ≤ T} ΔA_t]) / ε + P(A_T ≥ η)`.
* `TauCeti.measure_exists_le_le_add_div_of_dominated`: for real processes, with domination of the
  positive parts, the event that `X` reaches the level `ε` and the positive parts of the jumps,
  `P(∃ t ≤ T, X_t ≥ ε) ≤ (η P(Ω) + E[sup_{t ≤ T} (ΔA_t)⁺]) / ε + P(A_T ≥ η)`.
* `TauCeti.measure_le_iSup_le_add_mul_div_of_dominated_of_jump_le`: for processes with values in
  `ℝ≥0∞`, if the jumps of `A` are at most `c`, then
  `P(ε ≤ sup_{t ≤ T} X_t) ≤ (η + c) P(Ω) / ε + P(A_T ≥ η)`.
* `TauCeti.measure_exists_le_le_add_div_of_dominated_of_continuous`: for real processes, with
  domination of the positive parts, there is no jump term when `A` is continuous, vanishes at the
  bottom time, and time is densely ordered:
  `P(∃ t ≤ T, X_t ≥ ε) ≤ η P(Ω) / ε + P(A_T ≥ η)`.
* `TauCeti.measure_le_add_div_of_lintegral_stopIndicator_le`: if the expectations of `C_T` stopped
  at `ρ ⊓ σ k` are at most `B` along stopping times `σ k` tending to infinity, then
  `P(C_T ≥ b) ≤ P(ρ ≤ T) + B / b`.
* `TauCeti.ae_iSup_lt_top_of_forall_measure_le`: the supremum of a nondecreasing sequence of random
  variables which is bounded in probability is almost surely finite.

## References

* E. Lenglart, *Relation de domination entre deux processus*, Ann. Inst. H. Poincaré Sect. B 13
  (1977), 171–179.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Springer, 2003, Lemma I.3.30.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/SemimartingaleIntegral/Domination.lean` by Rémy Degenne, declarations
`measure_eq_top_eq_zero_of_forall_measure_le`, `measure_le_add_div_of_lintegral_stopIndicator_le`
and `measure_exists_le_le_add_div_of_dominated`. The statements are generalized to processes with
values in `ℝ≥0∞`, and the second one to processes without adaptedness or path regularity.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

section BoundedInProbability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {G : ℕ → Ω → ℝ≥0∞}

/-- If a nondecreasing sequence of `[0, ∞]`-valued random variables is bounded in probability, in
the sense that for every `δ ≠ 0` there is a finite level `b` with `P(G n ≥ b) ≤ δ` for all `n`,
then its supremum is almost surely finite. No measurability is needed. -/
theorem ae_iSup_lt_top_of_forall_exists_measure_le (hG : ∀ᵐ ω ∂P, Monotone (G · ω))
    (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ n, P {ω | b ≤ G n ω} ≤ δ) :
    ∀ᵐ ω ∂P, ⨆ n, G n ω < ∞ := by
  suffices h0 : P ({ω | ⨆ n, G n ω = ∞} ∩ {ω | Monotone (G · ω)}) = 0 by
    filter_upwards [hG, measure_eq_zero_iff_ae_notMem.1 h0] with ω hω hω'
    exact lt_top_iff_ne_top.2 fun htop ↦ hω' ⟨htop, hω⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_) zero_le
  obtain ⟨b, hb, hbG⟩ := h δ hδ.ne'
  have hmono : Monotone fun n ↦ {ω | b ≤ G n ω} ∩ {ω | Monotone (G · ω)} :=
    fun n m hnm ω hω ↦ ⟨hω.1.trans (hω.2 hnm), hω.2⟩
  calc P ({ω | ⨆ n, G n ω = ∞} ∩ {ω | Monotone (G · ω)})
      ≤ P (⋃ n, {ω | b ≤ G n ω} ∩ {ω | Monotone (G · ω)}) := by
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨n, hn⟩ := lt_iSup_iff.1 ((lt_top_iff_ne_top.2 hb).trans_eq hω.1.symm)
        exact mem_iUnion.2 ⟨n, hn.le, hω.2⟩
    _ = ⨆ n, P ({ω | b ≤ G n ω} ∩ {ω | Monotone (G · ω)}) := hmono.measure_iUnion
    _ ≤ δ := iSup_le fun n ↦ (measure_mono inter_subset_left).trans (hbG n)

/-- If a nondecreasing sequence of `[0, ∞]`-valued random variables satisfies, for every `δ ≠ 0`
and some finite `c`, the bounds `P(G n ≥ b) ≤ δ + c / b` for all `0 < b < ∞` and all `n`, then its
supremum is almost surely finite. This is the form in which domination inequalities such as
`TauCeti.measure_le_add_div_of_lintegral_stopIndicator_le` provide boundedness in probability. -/
theorem ae_iSup_lt_top_of_forall_measure_le (hG : ∀ᵐ ω ∂P, Monotone (G · ω))
    (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      ∀ b : ℝ≥0∞, b ≠ 0 → b ≠ ∞ → ∀ n, P {ω | b ≤ G n ω} ≤ δ + c / b) :
    ∀ᵐ ω ∂P, ⨆ n, G n ω < ∞ := by
  refine ae_iSup_lt_top_of_forall_exists_measure_le hG fun δ hδ ↦ ?_
  rcases eq_or_ne δ ∞ with rfl | hδ_top
  · exact ⟨0, ENNReal.zero_ne_top, fun _ ↦ le_top⟩
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
  have hδ2_top : δ / 2 ≠ ∞ := ENNReal.div_ne_top hδ_top two_ne_zero
  obtain ⟨c, hc, hcG⟩ := h (δ / 2) hδ2
  have hb_top : c / (δ / 2) + 1 ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hc hδ2, ENNReal.one_ne_top⟩
  refine ⟨c / (δ / 2) + 1, hb_top, fun n ↦ (hcG _ (by simp) hb_top n).trans ?_⟩
  refine (add_le_add_right (ENNReal.div_le_of_le_mul ?_) _).trans_eq (ENNReal.add_halves δ)
  calc c = δ / 2 * (c / (δ / 2)) := (ENNReal.mul_div_cancel hδ2 hδ2_top).symm
    _ ≤ δ / 2 * (c / (δ / 2) + 1) := by gcongr; exact le_self_add

end BoundedInProbability

section StoppedExpectations

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

/-- **Domination by stopped expectations.** Let `ρ` be a stopping time and `σ k` stopping times
tending to infinity almost surely. If `E[1_{ρ ⊓ σ k > ⊥} C_{T ∧ ρ ∧ σ k}] ≤ B` for every `k`, then
`P(C_T ≥ b) ≤ P(ρ ≤ T) + B / b`. For a real process `C`, apply this to `ENNReal.ofReal ∘ C`, using
`MeasureTheory.stopIndicator_comp`. The process `C` need not be adapted nor have regular paths. -/
theorem measure_le_add_div_of_lintegral_stopIndicator_le {C : ι → Ω → ℝ≥0∞} {T : ι}
    (hC : AEMeasurable (C T) P) {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ)
    {σ : ℕ → Ω → WithTop ι} (hσ : IsPreLocalizingSequence 𝓕 σ P) {B : ℝ≥0∞}
    (hB : ∀ k, ∫⁻ ω, stopIndicator (ρ ⊓ σ k) C T ω ∂P ≤ B) {b : ℝ≥0∞} (hb : b ≠ 0)
    (hb_top : b ≠ ∞) :
    P {ω | b ≤ C T ω} ≤ P {ω | ρ ω ≤ T} + B / b := by
  -- the part of the event on which neither `ρ` nor any `σ n`, `n ≥ k`, has occurred by time `T`
  let E : ℕ → Set Ω := fun k ↦ {ω | b ≤ C T ω} ∩ ⋂ n ≥ k, {ω | ↑T < (ρ ⊓ σ n) ω}
  have hE_mono : Monotone E := fun k l hkl ↦
    inter_subset_inter_right _ (iInter_mono fun _ ↦ iInter_mono' fun hn ↦ ⟨hkl.trans hn, le_rfl⟩)
  have hE_meas (k : ℕ) : NullMeasurableSet (E k) P := by
    refine (nullMeasurableSet_le aemeasurable_const hC).inter
      (MeasurableSet.iInter fun n ↦ .iInter fun _ ↦ ?_).nullMeasurableSet
    simpa only [compl_ofPred, not_le, Pi.inf_apply] using
      (𝓕.le T _ ((hρ.min (hσ.isStoppingTime n)).measurableSet_le T)).compl
  have hE_le (k : ℕ) : P (E k) ≤ B / b := by
    rw [ENNReal.le_div_iff_mul_le (.inl hb) (.inl hb_top), mul_comm,
      ← lintegral_indicator_const₀ (hE_meas k)]
    refine (lintegral_mono fun ω ↦ indicator_le (fun ω hω ↦ ?_) ω).trans (hB k)
    have hlt : ↑T < (ρ ⊓ σ k) ω := mem_iInter₂.1 hω.2 k le_rfl
    rw [stopIndicator_apply_of_lt hlt]
    exact hω.1
  have hsub : ({ω | b ≤ C T ω} : Set Ω) ≤ᵐ[P] {ω | ρ ω ≤ T} ∪ ⋃ k, E k := by
    filter_upwards [hσ.tendsto_top] with ω hω hbω
    refine or_iff_not_imp_left.2 fun hρT ↦ ?_
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hω.eventually_const_lt (WithTop.coe_lt_top T))
    exact mem_iUnion.2 ⟨k, hbω, mem_iInter₂.2 fun n hn ↦ lt_inf_iff.2 ⟨not_le.1 hρT, hk n hn⟩⟩
  calc P {ω | b ≤ C T ω} ≤ P ({ω | ρ ω ≤ T} ∪ ⋃ k, E k) := measure_mono_ae hsub
    _ ≤ P {ω | ρ ω ≤ T} + P (⋃ k, E k) := measure_union_le _ _
    _ ≤ P {ω | ρ ω ≤ T} + B / b := by
        rw [hE_mono.measure_iUnion]
        gcongr
        exact iSup_le hE_le

end StoppedExpectations

section Path

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]

/-- Up to and including the first time at which a path `a` reaches `[η, ∞]`, the path is at most
`η` plus its largest jump. -/
private theorem le_add_iSup_jump_of_le_hittingAfter {a : ι → ℝ≥0∞} {η : ℝ≥0∞} {u T : ι}
    (huT : u ≤ T) (hu : u ≤ Function.hittingAfter a (Ici η) ⊥) :
    a u ≤ η + ⨆ t ≤ T, (a t - ⨆ s < t, a s) := by
  have hlt (s : ι) (hs : s < Function.hittingAfter a (Ici η) ⊥) : a s ≤ η :=
    (not_le.1 fun h ↦ hs.not_ge (Function.hittingAfter_le_of_mem bot_le h)).le
  calc a u ≤ (⨆ s < u, a s) + (a u - ⨆ s < u, a s) := le_add_tsub
    _ ≤ η + ⨆ t ≤ T, (a t - ⨆ s < t, a s) :=
      add_le_add (iSup₂_le fun s hs ↦ hlt s ((WithTop.coe_lt_coe.2 hs).trans_le hu))
        (le_iSup₂_of_le u huT le_rfl)

/-- The jump of the positive part of a nondecreasing real path is at most the positive part of its
jump. -/
private theorem ofReal_sub_iSup_ofReal_le {a : ι → ℝ} (ha : Monotone a) (t : ι) :
    ENNReal.ofReal (a t) - ⨆ s < t, ENNReal.ofReal (a s) ≤
      ENNReal.ofReal (a t - ⨆ s : Iio t, a s) := by
  rw [tsub_le_iff_left]
  have hsup : ENNReal.ofReal (⨆ s : Iio t, a s) ≤ ⨆ s < t, ENNReal.ofReal (a s) := by
    rcases isEmpty_or_nonempty (Iio t) with h | h
    · simp
    · rw [ENNReal.ofReal_mono.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
        ⟨a t, by rintro _ ⟨s, rfl⟩; exact ha s.property.le⟩]
      exact iSup_le fun s ↦ le_iSup₂_of_le (s : ι) s.property le_rfl
  calc ENNReal.ofReal (a t) = ENNReal.ofReal ((⨆ s : Iio t, a s) + (a t - ⨆ s : Iio t, a s)) := by
        rw [add_sub_cancel]
    _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add_left hsup _)

end Path

section Lenglart

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- Lenglart's inequality for the event that `X` reaches `ε` by time `T`. -/
private theorem measure_exists_le_le_of_dominated_aux {X A : ι → Ω → ℝ≥0∞}
    (hX : StronglyAdapted 𝓕 X) (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) {T : ι}
    (h_dom : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, stoppedValue X τ ω ∂P ≤ ∫⁻ ω, stoppedValue A τ ω ∂P)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ∃ t ≤ T, ε ≤ X t ω} ≤
      (η * P univ + ∫⁻ ω, ⨆ t ≤ T, (A t ω - ⨆ s < t, A s ω) ∂P) / ε + P {ω | η ≤ A T ω} := by
  -- the first times `S` at which `X ≥ ε` and `R` at which `A ≥ η`, and `τ = S ∧ R ∧ T`
  set S : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (X · ω) (Ici ε) ⊥
  set R : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (A · ω) (Ici η) ⊥
  have hS : IsStoppingTime 𝓕 S := by
    have hs : MeasurableSet[𝓕.progressive] {p : ι × Ω | ε ≤ X p.1 p.2} :=
      𝓕.measurableSet_progressive_iff.2 fun t ↦
        (hX.isStronglyProgressive_of_isRightContinuous hX_rc).isProgressive t measurableSet_Ici
    rw [show S = debut {p : ι × Ω | ε ≤ X p.1 p.2} from
      funext fun ω ↦ by simp [S, hittingAfter_eq_iInf, debut_def]]
    exact hs.isStoppingTime_debut P
  have hR : IsStoppingTime 𝓕 R := hA.adapted.isStoppingTime_hittingAfter_of_monotone hA_mono hA_rc
    isClosed_Ici (IsUpperSet.Ici η) ⊥
  set τ : Ω → WithTop ι := fun ω ↦ min (min (S ω) (R ω)) T
  have hτ : IsStoppingTime 𝓕 τ := (hS.min hR).min (isStoppingTime_const 𝓕 T)
  have hτ_le (ω : Ω) : τ ω ≤ T := min_le_right _ _
  have hS_iff (ω : Ω) : S ω ≤ T ↔ ∃ t ≤ T, ε ≤ X t ω := by
    simp [S, isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous (X := X) (hX_rc ω)]
  have hA_bound (ω : Ω) :
      stoppedValue A τ ω ≤ η + ⨆ t ≤ T, (A t ω - ⨆ s < t, A s ω) := by
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le ω))
    rw [stoppedValue_of_eq hu.symm]
    exact le_add_iSup_jump_of_le_hittingAfter (a := (A · ω))
      (WithTop.coe_le_coe.1 (hu ▸ hτ_le ω)) (hu ▸ (min_le_left _ _).trans (min_le_right _ _))
  -- the event `F` that `X` reaches `ε` by time `T` while `A_T < η`; there `τ = S` and `X_τ ≥ ε`
  let F : Set Ω := {ω | S ω ≤ T} ∩ {ω | A T ω < η}
  have hF : MeasurableSet F := (𝓕.le T _ (hS.measurableSet_le T)).inter
    (measurableSet_lt ((hA T).mono (𝓕.le T)).measurable measurable_const)
  have hF_le (ω : Ω) (hω : ω ∈ F) : ε ≤ stoppedValue X τ ω := by
    obtain ⟨hST : S ω ≤ T, hAT : A T ω < η⟩ := hω
    have hTR : ↑T < R ω := by
      refine not_le.1 fun h ↦ hAT.not_ge ?_
      obtain ⟨u, hu, hAu⟩ :=
        (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous (X := A) (hA_rc ω)).1 h
      exact hAu.trans (hA_mono ω hu.2)
    obtain ⟨u, hu, -, hXu⟩ := isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous (X := X)
      (hX_rc ω) (ne_top_of_le_ne_top WithTop.coe_ne_top hST)
    have hτu : τ ω = u := by
      rw [show τ ω = S ω by simp only [τ, min_eq_left (hST.trans hTR.le), min_eq_left hST]]
      exact hu
    rwa [stoppedValue_of_eq hτu]
  have hPF : P F ≤ (η * P univ + ∫⁻ ω, ⨆ t ≤ T, (A t ω - ⨆ s < t, A s ω) ∂P) / ε := by
    rw [ENNReal.le_div_iff_mul_le (.inl hε) (.inl hε_top), mul_comm, ← lintegral_const,
      ← lintegral_indicator_const hF, ← lintegral_add_left measurable_const]
    exact (lintegral_mono (indicator_le hF_le)).trans
      ((h_dom τ hτ hτ_le).trans (lintegral_mono hA_bound))
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le F _).trans (add_le_add_left hPF _))
  exact (lt_or_ge (A T ω) η).imp (fun h ↦ ⟨(hS_iff ω).2 hω, h⟩) id

/-- **Lenglart's inequality.** Let `X` be an adapted process with right-continuous paths, dominated
by an adapted process `A` with nondecreasing right-continuous paths, in the sense that
`E[X_τ] ≤ E[A_τ]` for every stopping time `τ ≤ T`. Then for `0 < ε < ∞` and every `η`,
`P(ε ≤ sup_{t ≤ T} X_t) ≤ (η P(Ω) + E[sup_{t ≤ T} ΔA_t]) / ε + P(A_T ≥ η)`, where
`ΔA_t = A_t - sup_{s < t} A_s` is the jump of `A` at `t`. At the bottom time the jump is `A_⊥`. -/
theorem measure_le_iSup_le_add_div_of_dominated {X A : ι → Ω → ℝ≥0∞}
    (hX : StronglyAdapted 𝓕 X) (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) {T : ι}
    (h_dom : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, stoppedValue X τ ω ∂P ≤ ∫⁻ ω, stoppedValue A τ ω ∂P)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ t ≤ T, X t ω} ≤
      (η * P univ + ∫⁻ ω, ⨆ t ≤ T, (A t ω - ⨆ s < t, A s ω) ∂P) / ε + P {ω | η ≤ A T ω} := by
  set K := η * P univ + ∫⁻ ω, ⨆ t ≤ T, (A t ω - ⨆ s < t, A s ω) ∂P
  have : (𝓝[<] ε).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hε⟩
  -- the supremum need not be attained: use the levels `ε' < ε`, and let `ε'` tend to `ε`
  have hlim : Tendsto (fun ε' ↦ K / ε' + P {ω | η ≤ A T ω}) (𝓝[<] ε)
      (𝓝 (K / ε + P {ω | η ≤ A T ω})) :=
    (ENNReal.Tendsto.const_div (tendsto_id.mono_left nhdsWithin_le_nhds) (.inl hε_top)).add_const _
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (pos_iff_ne_zero.2 hε)] with ε' hε'
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_exists_le_le_of_dominated_aux hX hX_rc hA
    hA_mono hA_rc h_dom hε'.1.ne' (hε'.2.trans_le le_top).ne η)
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 (hε'.2.trans_le hω)
  obtain ⟨htT, ht⟩ := lt_iSup_iff.1 ht
  exact ⟨t, htT, ht.le⟩

/-- **Lenglart's inequality for bounded jumps.** Let `X` be an adapted process with right-continuous
paths, dominated by an adapted process `A` with nondecreasing right-continuous paths, in the sense
that `E[X_τ] ≤ E[A_τ]` for every stopping time `τ ≤ T`. If almost surely the jumps of `A` up to `T`
are at most `c`, including the initial value `A_⊥`, then
`P(ε ≤ sup_{t ≤ T} X_t) ≤ (η + c) P(Ω) / ε + P(A_T ≥ η)`. -/
theorem measure_le_iSup_le_add_mul_div_of_dominated_of_jump_le {X A : ι → Ω → ℝ≥0∞}
    (hX : StronglyAdapted 𝓕 X) (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) {T : ι}
    (h_dom : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, stoppedValue X τ ω ∂P ≤ ∫⁻ ω, stoppedValue A τ ω ∂P)
    {c : ℝ≥0∞} (hc : ∀ᵐ ω ∂P, ∀ t ≤ T, A t ω ≤ (⨆ s < t, A s ω) + c)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ t ≤ T, X t ω} ≤ (η + c) * P univ / ε + P {ω | η ≤ A T ω} := by
  refine (measure_le_iSup_le_add_div_of_dominated hX hX_rc hA hA_mono hA_rc h_dom hε hε_top
    η).trans ?_
  rw [add_mul, ← lintegral_const c]
  gcongr ?_ / _ + _
  refine add_le_add_right (lintegral_mono_ae ?_) _
  filter_upwards [hc] with ω hω
  exact iSup₂_le fun t ht ↦ tsub_le_iff_left.2 (hω t ht)

/-- **Lenglart's inequality for real processes.** Let `X` be an adapted process with
right-continuous paths, dominated by an adapted process `A` with nondecreasing right-continuous
paths, in the sense that `E[X_τ⁺] ≤ E[A_τ⁺]` for every stopping time `τ ≤ T`. Then for `ε, η > 0`,
`P(∃ t ≤ T, X_t ≥ ε) ≤ (η P(Ω) + E[sup_{t ≤ T} (ΔA_t)⁺]) / ε + P(A_T ≥ η)`, where
`ΔA_t = A_t - sup_{s < t} A_s` is the jump of `A` at `t`. At the bottom time the supremum is over
the empty set, hence is `0`, and the jump is `A_⊥`. The positive part matters only there: the later
jumps are nonnegative, but `A_⊥` can be negative. -/
theorem measure_exists_le_le_add_div_of_dominated {X A : ι → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) {T : ι}
    (h_dom : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (stoppedValue X τ ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (stoppedValue A τ ω) ∂P)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    P {ω | ∃ t ≤ T, ε ≤ X t ω} ≤
      (ENNReal.ofReal η * P univ
        + ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (A t ω - ⨆ s : Iio t, A s ω) ∂P) / ENNReal.ofReal ε
        + P {ω | η ≤ A T ω} := by
  have h := measure_le_iSup_le_add_div_of_dominated (P := P)
    (X := fun t ω ↦ ENNReal.ofReal (X t ω)) (A := fun t ω ↦ ENNReal.ofReal (A t ω))
    (fun t ↦ ENNReal.continuous_ofReal.comp_stronglyMeasurable (hX t))
    (fun ω ↦ (hX_rc ω).continuous_comp ENNReal.continuous_ofReal)
    (fun t ↦ ENNReal.continuous_ofReal.comp_stronglyMeasurable (hA t))
    (fun ω ↦ ENNReal.ofReal_mono.comp (hA_mono ω))
    (fun ω ↦ (hA_rc ω).continuous_comp ENNReal.continuous_ofReal) h_dom
    (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top (ENNReal.ofReal η)
  have hA_event : {ω | ENNReal.ofReal η ≤ ENNReal.ofReal (A T ω)} = {ω | η ≤ A T ω} := by
    ext ω
    exact ENNReal.ofReal_le_ofReal_iff' .. |>.trans (or_iff_left hη.not_ge)
  rw [hA_event] at h
  refine (measure_mono ?_).trans (h.trans ?_)
  · rintro ω ⟨t, htT, ht⟩
    exact (ENNReal.ofReal_le_ofReal ht).trans
      (le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ENNReal.ofReal (X t ω)) t htT)
  · gcongr with ω t
    exact ofReal_sub_iSup_ofReal_le (hA_mono ω) t

/-- **Lenglart's inequality for a continuous dominating process.** Suppose that time is densely
ordered. Let `X` be an adapted process with right-continuous paths, dominated by an adapted process
`A` with nondecreasing continuous paths and `A_⊥ = 0`, in the sense that `E[X_τ⁺] ≤ E[A_τ⁺]` for
every stopping time `τ ≤ T`. Then for `ε, η > 0`,
`P(∃ t ≤ T, X_t ≥ ε) ≤ η P(Ω) / ε + P(A_T ≥ η)`. -/
theorem measure_exists_le_le_add_div_of_dominated_of_continuous [DenselyOrdered ι]
    {X A : ι → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_cont : ∀ ω, Continuous (A · ω)) (hA_bot : ∀ᵐ ω ∂P, A ⊥ ω = 0) {T : ι}
    (h_dom : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (stoppedValue X τ ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (stoppedValue A τ ω) ∂P)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    P {ω | ∃ t ≤ T, ε ≤ X t ω} ≤
      ENNReal.ofReal η * P univ / ENNReal.ofReal ε + P {ω | η ≤ A T ω} := by
  have h_jump : ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (A t ω - ⨆ s : Iio t, A s ω) ∂P = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hA_bot] with ω hω
    simp only [Pi.zero_apply, ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero, sub_nonpos]
    intro t _
    rcases eq_bot_or_bot_lt t with rfl | ht
    · simp [hω]
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨⊥, ht⟩
    refine le_of_tendsto ((hA_cont ω).continuousWithinAt (s := Iio t)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact le_ciSup (f := fun s : Iio t ↦ A s ω)
      ⟨A t ω, by rintro _ ⟨r, rfl⟩; exact hA_mono ω r.property.le⟩ ⟨s, hs⟩
  simpa only [h_jump, add_zero] using measure_exists_le_le_add_div_of_dominated hX hX_rc hA hA_mono
    (fun ω ↦ (hA_cont ω).isRightContinuous) h_dom hε hη

end Lenglart

end TauCeti
