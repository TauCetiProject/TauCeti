/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.LocalProperty
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Martingale.Local.Bounded
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Martingale.Local.Version

/-!
# Common stages of a local martingale and of a compensator of its square

Let `M` be a continuous local martingale and let `A` be a continuous process such that `‖M‖² - A`
is a local martingale. For a real or Hilbert-valued `M` and an increasing `A` started at zero, `A`
is the quadratic variation of `M`. Estimates which compare `M` with `A` are proved first for a
bounded martingale `Z` and a process `V` with `‖Z‖² - V` a martingale. This file provides the
reduction: one localizing sequence `κ` for which the processes `stopIndicator (κ n) M` and
`stopIndicator (κ n) A` have these properties simultaneously. The path of `stopIndicator (κ n) M` is
that of `M` stopped at `κ n` if `κ n > ⊥`, and it is identically zero if `κ n = ⊥`. The filtration
need not be complete or right-continuous, and neither `M` nor `A` needs to be adapted; so the stages
are processes `Z n` and `V n` indistinguishable from `stopIndicator (κ n) M` and
`stopIndicator (κ n) A`, and `Z n` and `‖Z n‖² - V n` are martingales. In the same way `M` and `A`
are stopped at a single stopping time.

The time axis is a linear order with a least element. It is assumed to be second-countable, except
for the measurability of `A t`, and conditionally complete for the bounded stages. It may have gaps;
then `M` and `A` are assumed to have the same value at a time as at every time it covers, a
condition which is void on a densely ordered time axis. The measure is assumed to be finite for the
stopping at one stopping time and for the bounded stages.

## Main results

* `ProbabilityTheory.Locally.exists_isStronglyPredictable_norm_sq_sub`: indistinguishable versions
  of `M` and `A` for which `M` and `‖M‖² - A` are predictable local martingales.
* `ProbabilityTheory.Locally.aestronglyMeasurable_of_norm_sq_sub`: `A t` is almost everywhere equal
  to a function which is strongly measurable for the past of `t`.
* `ProbabilityTheory.Locally.exists_stopped_norm_sq_sub`: `M` and `A` stopped at one stopping time,
  as a local martingale `Z` and a process `V` with `‖Z‖² - V` a local martingale.
* `ProbabilityTheory.Locally.exists_bounded_stages_norm_sq_sub`: the common bounded stages.
* `ProbabilityTheory.Locally.exists_bounded_increasing_stages_norm_sq_sub`: for an increasing `A`,
  the path properties of the stages and their eventual agreement with `M` and `A`.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, §1.
-/

public section

open Filter MeasureTheory

namespace ProbabilityTheory.Locally

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- Let `M` and `‖M‖² - A` be local martingales, where `M` and `A` have almost surely
left-continuous paths with the same value at a time as at any time it covers; on a densely ordered
index, this condition `hcov` is void. Then `M` and `A` have indistinguishable versions for which
`M` and `‖M‖² - A` are predictable local martingales. Neither process is assumed to be adapted. -/
theorem exists_isStronglyPredictable_norm_sq_sub {ι : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}
    {M : ι → Ω → E} {A : ι → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hMc : ∀ᵐ ω ∂P, IsLeftContinuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, IsLeftContinuous (A · ω))
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → M t ω = M s ω ∧ A t ω = A s ω) :
    ∃ (M' : ι → Ω → E) (A' : ι → Ω → ℝ),
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M' P ∧ IsStronglyPredictable 𝓕 M' ∧
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M' t ω‖ ^ 2 - A' t ω) P ∧
      IsStronglyPredictable 𝓕 (fun t ω ↦ ‖M' t ω‖ ^ 2 - A' t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, M' t ω = M t ω ∧ A' t ω = A t ω := by
  obtain ⟨M', hM'p, hM'M, hM'⟩ :=
    hM.exists_isStronglyPredictable_indist_locally_martingale_of_ae_isLeftContinuous_of_covBy hMc
      (hcov.mono fun _ h s t hst ↦ (h s t hst).1)
  obtain ⟨N, hNp, hNM, hN⟩ :=
    hMA.exists_isStronglyPredictable_indist_locally_martingale_of_ae_isLeftContinuous_of_covBy
      (by filter_upwards [hMc, hAc] with ω h1 h2 using fun t ↦ ((h1 t).norm.pow 2).sub (h2 t))
      (hcov.mono fun _ h s t hst ↦ by rw [(h s t hst).1, (h s t hst).2])
  -- the version of `A` is determined by those of `M` and of `‖M‖² - A`
  have hN' : (fun t ω ↦ ‖M' t ω‖ ^ 2 - (‖M' t ω‖ ^ 2 - N t ω)) = N := by
    simp only [sub_sub_cancel]
  refine ⟨M', fun t ω ↦ ‖M' t ω‖ ^ 2 - N t ω, hM', hM'p, hN'.symm ▸ hN, hN'.symm ▸ hNp, ?_⟩
  filter_upwards [hM'M, hNM] with ω h1 h2 t
  exact ⟨h1 t, by rw [h1, h2, sub_sub_cancel]⟩

omit [CompleteSpace E] in
/-- If `M` and `‖M‖² - A` are local martingales, then `A t` is almost everywhere equal to an
`𝓕 t`-strongly measurable function. Neither regularity of the paths nor adaptation is assumed. -/
theorem aestronglyMeasurable_of_norm_sq_sub {ι : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] {𝓕 : Filtration ι mΩ} {M : ι → Ω → E} {A : ι → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P) (t : ι) :
    AEStronglyMeasurable[𝓕 t] (A t) P := by
  have h := ((continuous_norm.comp_aestronglyMeasurable
    (hM.aestronglyMeasurable (fun _ h ↦ h.stronglyAdapted) t)).pow 2).sub
      (hMA.aestronglyMeasurable (fun _ h ↦ h.stronglyAdapted) t)
  exact h.congr (.of_forall fun ω ↦ sub_sub_cancel _ _)

section LinearOrder

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {𝓕 : Filtration ι mΩ}
  {M : ι → Ω → E} {A : ι → Ω → ℝ}

/-- Strongly progressive versions with almost surely continuous paths, for `M` and `‖M‖² - A`
continuous local martingales. They agree with `M` and `A` also after stopping. -/
private theorem exists_continuous_versions
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω))
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → M t ω = M s ω ∧ A t ω = A s ω) :
    ∃ (M' : ι → Ω → E) (A' : ι → Ω → ℝ),
      (Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M' P ∧ IsStronglyProgressive 𝓕 M' ∧
        ∀ᵐ ω ∂P, Continuous (M' · ω)) ∧
      (Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M' t ω‖ ^ 2 - A' t ω) P ∧
        IsStronglyProgressive 𝓕 (fun t ω ↦ ‖M' t ω‖ ^ 2 - A' t ω) ∧
        ∀ᵐ ω ∂P, Continuous fun t ↦ ‖M' t ω‖ ^ 2 - A' t ω) ∧
      (∀ᵐ ω ∂P, ∀ t, M' t ω = M t ω ∧ A' t ω = A t ω) ∧
      ∀ᵐ ω ∂P, ∀ (τ : Ω → WithTop ι) t, stopIndicator τ M' t ω = stopIndicator τ M t ω ∧
        stopIndicator τ A' t ω = stopIndicator τ A t ω := by
  obtain ⟨M', A', hM', hM'p, hMA', hMAp', heq⟩ := hM.exists_isStronglyPredictable_norm_sq_sub
    (hMc.mono fun _ h ↦ h.isLeftContinuous) hMA (hAc.mono fun _ h ↦ h.isLeftContinuous) hcov
  refine ⟨M', A', ⟨hM', hM'p.isStronglyProgressive, ?_⟩,
    ⟨hMA', hMAp'.isStronglyProgressive, ?_⟩, heq, ?_⟩
  · filter_upwards [heq, hMc] with ω h1 h2
    simpa only [h1] using h2
  · filter_upwards [heq, hMc, hAc] with ω h1 h2 h3
    simp only [h1]
    exact (h2.norm.pow 2).sub h3
  · filter_upwards [heq] with ω h τ t
    exact ⟨stopIndicator_apply_congr rfl fun s _ ↦ (h s).1,
      stopIndicator_apply_congr rfl fun s _ ↦ (h s).2⟩

/-- **Stopping a continuous local martingale and a compensator of its square.** Let `M` and
`‖M‖² - A` be local martingales, where `M` and `A` have almost surely continuous paths with the same
value at a time as at any time it covers; on a densely ordered index, this condition `hcov` is void.
For every stopping time `τ` there are processes `Z` and `V`, indistinguishable from
`stopIndicator τ M` and `stopIndicator τ A`, such that `Z` and `‖Z‖² - V` are strongly progressive
local martingales, and almost all paths of `Z` and `V` are continuous. Thus `Z` and `V` are `M` and
`A` stopped at `τ` where `τ > ⊥`, and zero where `τ = ⊥`. The filtration need not be complete or
right-continuous, and `M` and `A` need not be adapted. -/
theorem exists_stopped_norm_sq_sub [IsFiniteMeasure P]
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω))
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → M t ω = M s ω ∧ A t ω = A s ω)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    ∃ (Z : ι → Ω → E) (V : ι → Ω → ℝ),
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 Z P ∧ IsStronglyProgressive 𝓕 Z ∧
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) P ∧
      IsStronglyProgressive 𝓕 (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) ∧
      (∀ᵐ ω ∂P, Continuous (Z · ω) ∧ Continuous (V · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = stopIndicator τ M t ω ∧ V t ω = stopIndicator τ A t ω := by
  obtain ⟨M', A', ⟨hM', hM'p, hM'c⟩, ⟨hN, hNp, hNc⟩, -, heq⟩ :=
    exists_continuous_versions hM hMc hMA hAc hcov
  have hN' := hNp.locally_martingale_stopIndicator hN (hNc.mono fun _ h ↦ h.isRightContinuous) hτ
  have hNp' := isStable_iff_stopIndicator.1 𝓕.isStable_isStronglyProgressive _ hNp τ hτ
  rw [stopIndicator_comp₂ _ M' A' (fun x a ↦ ‖x‖ ^ 2 - a) (by simp)] at hN' hNp'
  refine ⟨stopIndicator τ M', stopIndicator τ A',
    hM'p.locally_martingale_stopIndicator hM' (hM'c.mono fun _ h ↦ h.isRightContinuous) hτ,
    isStable_iff_stopIndicator.1 𝓕.isStable_isStronglyProgressive _ hM'p τ hτ, hN', hNp', ?_,
    heq.mono fun _ h ↦ h τ⟩
  filter_upwards [heq, isStable_iff_stopIndicator.1 (𝓕.isStable_ae_continuous P) M hMc _ hτ,
    isStable_iff_stopIndicator.1 (𝓕.isStable_ae_continuous P) A hAc _ hτ] with ω h h1 h2
  simp only [h]
  exact ⟨h1, h2⟩

end LinearOrder

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} {M : ι → Ω → E} {A : ι → Ω → ℝ}

/-- **Common bounded stages of a continuous local martingale and a compensator of its square.** Let
`M` and `‖M‖² - A` be local martingales, where `M` and `A` have almost surely continuous paths with
the same value at a time as at any time it covers; on a densely ordered index, this condition `hcov`
is void. There are a localizing sequence `κ` and processes `Z n` and `V n`, indistinguishable from
`stopIndicator (κ n) M` and `stopIndicator (κ n) A`, such that `Z n` and `‖Z n‖² - V n` are
martingales, and `Z n` is strongly progressive and almost surely bounded by `2 n + 1` at all times.
Thus `Z n` and `V n` are `M` and `A` stopped at `κ n` where `κ n > ⊥`, and zero where `κ n = ⊥`. -/
theorem exists_bounded_stages_norm_sq_sub
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω))
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → M t ω = M s ω ∧ A t ω = A s ω) :
    ∃ (κ : ℕ → Ω → WithTop ι) (Z : ℕ → ι → Ω → E) (V : ℕ → ι → Ω → ℝ),
      IsLocalizingSequence 𝓕 κ P ∧ ∀ n,
      Martingale (Z n) 𝓕 P ∧ IsStronglyProgressive 𝓕 (Z n) ∧
      Martingale (fun t ω ↦ ‖Z n t ω‖ ^ 2 - V n t ω) 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t, ‖Z n t ω‖ ≤ 2 * (n : ℝ) + 1) ∧
      ∀ᵐ ω ∂P, ∀ t, Z n t ω = stopIndicator (κ n) M t ω ∧ V n t ω = stopIndicator (κ n) A t ω := by
  obtain ⟨M', A', ⟨hM', hM'p, hM'c⟩, ⟨hN, hNp, hNc⟩, heq, heq'⟩ :=
    exists_continuous_versions hM hMc hMA hAc hcov
  -- stop at the minimum of localizing sequences for bounded stages of `M'` and for `‖M'‖² - A'`
  obtain ⟨ρ, hρ, hρM, hρb⟩ := hM'.exists_isLocalizingSequence_bounded_martingale hM'c (by
    filter_upwards [heq, hcov] with ω h1 h2 s t hst
    rw [(h1 t).1, (h1 s).1, (h2 s t hst).1])
  replace hN := (hNp.locally_iff_locally_isStronglyProgressive_ae_continuous hNc _).1 hN
  have hκ : IsLocalizingSequence 𝓕 (min hN.localSeq ρ) P :=
    hN.isLocalizingSequence_localSeq.min hρ
  refine ⟨min hN.localSeq ρ, fun n ↦ stopIndicator (min hN.localSeq ρ n) M',
    fun n ↦ stopIndicator (min hN.localSeq ρ n) A', hκ, fun n ↦ ?_⟩
  have hstable := isStable_iff_stopIndicator.1
    (𝓕.isStable_isStronglyProgressive.and (𝓕.isStable_ae_continuous P)) M' ⟨hM'p, hM'c⟩ _
    (hρ.isStoppingTime n)
  have hZ := 𝓕.isStable_martingale_isStronglyProgressive_ae_continuous.stopIndicator_of_le
    (hκ.isStoppingTime n) (fun _ ↦ min_le_right _ _) ⟨hρM n, hstable⟩
  refine ⟨hZ.1, hZ.2.1, ?_, ?_, ?_⟩
  · have := (𝓕.isStable_martingale_isStronglyProgressive_ae_continuous.stopIndicator_of_le
      (hκ.isStoppingTime n) (fun _ ↦ min_le_left _ _) (hN.stopIndicator_localSeq n)).1
    rwa [stopIndicator_comp₂ _ M' A' (fun x a ↦ ‖x‖ ^ 2 - a) (by simp)] at this
  · exact (isStable_ae_path (p := fun f : ι → E ↦ ∀ t, ‖f t‖ ≤ 2 * (n : ℝ) + 1)
      (fun t ↦ by simp only [Pi.zero_apply, norm_zero]; positivity)
      fun f u _ hf t ↦ hf _).stopIndicator_of_le (hκ.isStoppingTime n)
        (fun _ ↦ min_le_right _ _) (hρb.mono fun ω hω t ↦ (hω n t).2)
  · exact heq'.mono fun _ h ↦ h _

/-- **Common bounded stages for an increasing compensator.** In the situation of
`exists_bounded_stages_norm_sq_sub`, let almost every path of `A` be nondecreasing. Then almost
every path of the stage `Z n` is continuous, almost every path of `V n` is nondecreasing and
continuous, and almost surely, for every time `T`, the stages `Z n` and `V n` agree with `M` and `A`
on `[⊥, T]` for all large `n`. The initial values of `M` and `A` are arbitrary. -/
theorem exists_bounded_increasing_stages_norm_sq_sub
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω))
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → M t ω = M s ω ∧ A t ω = A s ω) :
    ∃ (κ : ℕ → Ω → WithTop ι) (Z : ℕ → ι → Ω → E) (V : ℕ → ι → Ω → ℝ),
      IsLocalizingSequence 𝓕 κ P ∧
      (∀ n, Martingale (Z n) 𝓕 P ∧ IsStronglyProgressive 𝓕 (Z n) ∧
        Martingale (fun t ω ↦ ‖Z n t ω‖ ^ 2 - V n t ω) 𝓕 P ∧
        (∀ᵐ ω ∂P, ∀ t, ‖Z n t ω‖ ≤ 2 * (n : ℝ) + 1) ∧
        (∀ᵐ ω ∂P, Continuous (Z n · ω)) ∧
        (∀ᵐ ω ∂P, Monotone (V n · ω) ∧ Continuous (V n · ω)) ∧
        ∀ᵐ ω ∂P, ∀ t,
          Z n t ω = stopIndicator (κ n) M t ω ∧ V n t ω = stopIndicator (κ n) A t ω) ∧
      ∀ᵐ ω ∂P, ∀ T, ∀ᶠ n in atTop, ∀ s ≤ T, Z n s ω = M s ω ∧ V n s ω = A s ω := by
  have hAc : ∀ᵐ ω ∂P, Continuous (A · ω) := hA.mono fun _ h ↦ h.2
  obtain ⟨κ, Z, V, hκ, hZ⟩ := hM.exists_bounded_stages_norm_sq_sub hMc hMA hAc hcov
  have heq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Z n t ω = stopIndicator (κ n) M t ω ∧
      V n t ω = stopIndicator (κ n) A t ω := (hZ n).2.2.2.2
  refine ⟨κ, Z, V, hκ, fun n ↦ ⟨(hZ n).1, (hZ n).2.1, (hZ n).2.2.1, (hZ n).2.2.2.1, ?_, ?_, heq n⟩,
    ?_⟩
  · filter_upwards [heq n, isStable_iff_stopIndicator.1 (𝓕.isStable_ae_continuous P) M hMc _
      (hκ.isStoppingTime n)] with ω h1 h2
    simpa only [fun t ↦ (h1 t).1] using h2
  · filter_upwards [heq n, hA, isStable_iff_stopIndicator.1 (𝓕.isStable_ae_continuous P) A hAc _
      (hκ.isStoppingTime n)] with ω h1 h2 h3
    simp only [fun t ↦ (h1 t).2]
    exact ⟨h2.1.stopIndicator, h3⟩
  · filter_upwards [ae_all_iff.2 heq, hκ.ae_eventually_eqOn_stopIndicator (X := A),
      hκ.ae_eventually_eqOn_stopIndicator (X := M)] with ω h1 h2 h3 T
    filter_upwards [h2 T, h3 T] with n hn2 hn3 s hs
    rw [(h1 n s).1, (h1 n s).2]
    exact ⟨hn3 hs, hn2 hs⟩

end ProbabilityTheory.Locally
