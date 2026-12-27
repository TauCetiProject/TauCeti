/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.IntegrableSup
public import TauCeti.Probability.Process.PasteStop
import TauCeti.Order.Monotone.Basic
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.Variation
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Order.Cadlag

/-!
# Decompositions into a local martingale and a predictable process are local

Let `X` be a process which, stopped along a localizing sequence `τ`, has decompositions
`1_{τ n > ⊥} X^{τ n} = M n + A n` into a martingale and a predictable process, with càdlàg paths.
Nothing relates the decompositions for different `n`. This file shows that, on a complete
filtration, they can nevertheless be glued into one decomposition of `X` into a local martingale and
a predictable process.

The classical argument deduces from the uniqueness of the decomposition that `A n` is `A (n + 1)`
stopped at `τ n`. Here no uniqueness is used: only the increments of `A (n + 1)` between `τ n` and
`τ (n + 1)` are kept, and these are summed (`MeasureTheory.pasteStop`). At a sample point where `τ`
first exceeds `⊥` at the stage `n`, the initial value of `A n` is kept as well; it is zero in the
Doob–Meyer and finite variation decompositions below. The pasted stages are compatible by
construction and glue to a predictable process
(`TauCeti.exists_isStronglyPredictable_patch_stopIndicator`), and the difference is a local
martingale since pasting the martingales `M n` gives martingales, by optional stopping. The
filtration need not be right-continuous.

## Main results

* `ProbabilityTheory.IsLocalizingSequence.exists_isLocalMartingale_sub_of_stopIndicator_eq_add`: the
  gluing theorem for processes with values in a Banach space. Every path of the glued predictable
  process is either zero or agrees on each interval `[⊥, t]` with those of the pasted stages for all
  large `n`. So it inherits the properties of paths which are preserved by pasting, hold for the
  zero path, and hold for a path as soon as, for each `t`, it agrees on `[⊥, t]` with a path having
  the property.
* `TauCeti.exists_doob_meyer_iff_locally`: a real process with càdlàg paths is the sum of a local
  martingale and of a predictable process with càdlàg nondecreasing paths started from `0` iff it is
  locally the sum of a martingale and of such a process.
* `TauCeti.exists_doob_meyer_hasLocallyIntegrableSup_iff_locally`: moreover the nondecreasing part
  can be chosen with locally integrable supremum iff the process is locally a submartingale with
  such a decomposition. So the Doob–Meyer decomposition of local submartingales reduces to that of
  the submartingales which localize them.
* `ProbabilityTheory.IsLocalMartingale.isLocalSubmartingale_add_of_monotone`: conversely, the sum of
  a local martingale and of an adapted, locally integrable process with right-continuous
  nondecreasing paths is a local submartingale. This does not need a complete filtration. The case
  of a process with locally integrable supremum is
  `IsLocalMartingale.isLocalSubmartingale_add_of_monotone_of_hasLocallyIntegrableSup`.
* `TauCeti.exists_isLocalMartingale_add_locallyBoundedVariationOn_iff_locally` and
  `TauCeti.exists_isLocalMartingale_add_lintegral_eVariationOn_lt_top_iff_locally`: the same
  localization for predictable processes with paths of locally bounded variation, with values in a
  Banach space, without and with local integrability of the variation. So the existence of a
  predictable compensator of a process of locally integrable variation reduces to the case of
  integrable variation.

The time index is a linear order with a least element and a second-countable order topology, such as
`ℕ`, `ℝ≥0` or a compact interval. The corresponding localization in time, from the intervals
`[⊥, b]` to the whole time set, is `TauCeti.exists_doob_meyer_iff_forall_restrictIcc`.

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Chapter I, §3b.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapters V and VII.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ι mΩ} [TopologicalSpace ι] [OrderTopology ι]

namespace ProbabilityTheory

open TauCeti

/-- The strongly predictable processes with càdlàg paths form a stable class. -/
private theorem isStable_isStronglyPredictable_isCadlag [TopologicalSpace E] [Zero E]
    (ℱ : Filtration ι mΩ) :
    IsStable ℱ fun Y : ι → Ω → E ↦ IsStronglyPredictable ℱ Y ∧ ∀ ω, IsCadlag (Y · ω) :=
  IsStable.and (isStable_iff_stopIndicator.2 fun Y hY τ hτ ↦ by
    rw [stopIndicator_eq_indicator']
    exact (hY.stoppedProcess hτ).indicator_of_bot (hτ.measurableSet_gt ⊥)) ℱ.isStable_isCadlag

variable [SecondCountableTopology ι] [IsFiniteMeasure P]

/-- The sum of a local martingale and of an adapted process with right-continuous nondecreasing
paths which is locally integrable at every time is a local submartingale. The filtration need not be
complete. -/
theorem IsLocalMartingale.isLocalSubmartingale_add_of_monotone
    {M A : ι → Ω → ℝ} (hM : IsLocalMartingale M ℱ P) (hA : StronglyAdapted ℱ A)
    (hAr : ∀ ω, IsRightContinuous (A · ω)) (hAm : ∀ ω, Monotone (A · ω))
    (hAi : Locally (fun B ↦ ∀ t, Integrable (B t) P) ℱ A P) :
    IsLocalSubmartingale (M + A) ℱ P := by
  obtain ⟨τ, hτ, hτA⟩ := locally_iff_stopIndicator.1 hAi
  have hAloc : Locally (fun B ↦ StronglyAdapted ℱ B ∧ (∀ ω, Monotone (B · ω)) ∧
      (∀ ω, IsRightContinuous (B · ω)) ∧ ∀ t, Integrable (B t) P) ℱ A P :=
    locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ⟨hA.stopIndicator hAr (hτ.isStoppingTime n),
      fun ω ↦ (hAm ω).stopIndicator, fun ω ↦ (hAr ω).stopIndicator, hτA n⟩⟩
  refine isLocalSubmartingale_iff.2 (Locally.map₂ ℱ.isStable_martingale_isCadlag
    (ℱ.isStable_stronglyAdapted_monotone_isRightContinuous_integrable P)
    (isLocalMartingale_iff.1 hM) hAloc (· + ·) (add_zero 0) ?_)
  rintro M' B ⟨hM', hMc⟩ ⟨hB, hBm, hBr, hBi⟩
  exact ⟨hM'.submartingale.add
    (hB.submartingale_of_ae_le hBi fun s t hst ↦ ae_of_all _ fun ω ↦ hBm ω hst),
    fun ω ↦ (hMc ω).add ((hBm ω).isCadlag (hBr ω))⟩

/-- The sum of a local martingale and of an adapted process with right-continuous nondecreasing
paths and locally integrable supremum is a local submartingale. -/
theorem IsLocalMartingale.isLocalSubmartingale_add_of_monotone_of_hasLocallyIntegrableSup
    [MeasurableSpace ι] {M A : ι → Ω → ℝ} (hM : IsLocalMartingale M ℱ P)
    (hA : StronglyAdapted ℱ A) (hAr : ∀ ω, IsRightContinuous (A · ω))
    (hAm : ∀ ω, Monotone (A · ω)) (hAi : HasLocallyIntegrableSup A ℱ P) :
    IsLocalSubmartingale (M + A) ℱ P := by
  obtain ⟨τ, hτ, hτA⟩ := locally_iff_stopIndicator.1 (hasLocallyIntegrableSup_iff.1 hAi)
  exact hM.isLocalSubmartingale_add_of_monotone hA hAr hAm (locally_iff_stopIndicator.2
    ⟨τ, hτ, fun n t ↦ (hτA n).integrable
      ((hA.stopIndicator hAr (hτ.isStoppingTime n) t).mono (ℱ.le t)).aestronglyMeasurable⟩)

variable [ℱ.IsComplete P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E}

/-- **Gluing decompositions into a martingale and a predictable process.** Let `X` be a process
on a complete filtration, `τ` a localizing sequence, and suppose that
`1_{τ n > ⊥} X^{τ n} = M n + A n` for all `n`, with `M n` a martingale and `A n` a strongly
predictable process, both with càdlàg paths. The decompositions need not be compatible. Then there
is a strongly predictable process `B` with càdlàg paths such that `X - B` is a local martingale. The
paths of `X` are not assumed to be càdlàg: the decompositions imply it only outside a null event.

Its stopped stages `1_{τ n > ⊥} B^{τ n}` are the processes `A n` pasted along `τ`, up to
indistinguishability, and every path of `B` is either zero or agrees on each `[⊥, t]` with that of
`pasteStop τ A n` for all large `n`. -/
theorem IsLocalizingSequence.exists_isLocalMartingale_sub_of_stopIndicator_eq_add
    {τ : ℕ → Ω → WithTop ι} (hτ : IsLocalizingSequence ℱ τ P) {M A : ℕ → ι → Ω → E}
    (hM : ∀ n, Martingale (M n) ℱ P) (hMc : ∀ n ω, IsCadlag (M n · ω))
    (hA : ∀ n, IsStronglyPredictable ℱ (A n)) (hAc : ∀ n ω, IsCadlag (A n · ω))
    (h : ∀ n, stopIndicator (τ n) X = M n + A n) :
    ∃ B : ι → Ω → E, IsStronglyPredictable ℱ B ∧ (∀ ω, IsCadlag (B · ω)) ∧
      IsLocalMartingale (X - B) ℱ P ∧
      (∀ ω, (∀ t, B t ω = 0) ∨
        ∀ t, ∀ᶠ n in atTop, EqOn (B · ω) (pasteStop τ A n · ω) (Iic t)) ∧
      ∀ n, stopIndicator (τ n) B ≡ᵐ[P] pasteStop τ A n := by
  have hM' := (ℱ.isStable_martingale_isCadlag (P := P) (E := E)).pasteStop
    (fun Y Z hY hZ ↦ ⟨hY.1.sub hZ.1, fun ω ↦ (hY.2 ω).sub (hZ.2 ω)⟩) hτ.isStoppingTime
    fun n ↦ ⟨hM n, hMc n⟩
  have hA' := (isStable_isStronglyPredictable_isCadlag (E := E) ℱ).pasteStop
    (fun Y Z hY hZ ↦ ⟨hY.1.sub hZ.1, fun ω ↦ (hY.2 ω).sub (hZ.2 ω)⟩) hτ.isStoppingTime
    fun n ↦ ⟨hA n, hAc n⟩
  -- The pasted predictable processes are compatible, so they glue to a process `B`.
  obtain ⟨B, hB, hBpath, hBstop⟩ := exists_isStronglyPredictable_patch_stopIndicator
    hτ.tendsto_top (fun n ↦ (hA' n).1) fun n m hnm ↦ stopIndicator_pasteStop_indist hτ.mono A hnm
  have hBc (ω : Ω) : IsCadlag (B · ω) := by
    rcases hBpath ω with h0 | hω
    · simpa only [h0] using IsCadlag.const
    · refine isCadlag_of_forall_exists_eqOn_Iic fun t ↦ ?_
      obtain ⟨n, hn⟩ := (hω t).exists
      exact ⟨_, (hA' n).2 ω, hn⟩
  refine ⟨B, hB, hBc, isLocalMartingale_iff.2 (locally_iff_stopIndicator.2
    ⟨τ, hτ, fun n ↦ ⟨?_, fun ω ↦ ?_⟩⟩), hBpath, hBstop⟩
  swap
  · rw [stopIndicator_sub, h n]
    exact ((hMc n ω).add (hAc n ω)).sub
      (isStable_iff_stopIndicator.1 ℱ.isStable_isCadlag B hBc _ (hτ.isStoppingTime n) ω)
  borelize ι
  -- The stopped difference is adapted, and indistinguishable from the pasted martingale.
  have hind : stopIndicator (τ n) (X - B) ≡ᵐ[P] pasteStop τ M n := by
    filter_upwards [hτ.mono, hBstop n] with ω hω hBω t
    rw [stopIndicator_sub, Pi.sub_apply, Pi.sub_apply, hBω t, sub_eq_iff_eq_add]
    exact (pasteStop_add_pasteStop_apply hω (fun k s ↦ by rw [h k]; rfl) n t).symm
  refine (hM' n).1.congr ?_ hind.symm.ae_eq_eval
  rw [stopIndicator_sub, h n]
  exact ((hM n).stronglyAdapted.add (hA n).stronglyAdapted).sub
    (hB.stronglyAdapted.stopIndicator (fun ω ↦ (hBc ω).isRightContinuous) (hτ.isStoppingTime n))

end ProbabilityTheory

namespace TauCeti

variable [SecondCountableTopology ι] [IsFiniteMeasure P] [ℱ.IsComplete P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E}

/-- Localization of decompositions into a local martingale and a predictable process `A` whose paths
satisfy `r` and which satisfies `q`. The property `r` of paths is assumed to be preserved by
stopping and pasting, and to hold for a path as soon as it holds for paths agreeing with it on each
`[⊥, t]`. The property `q` of processes stands for an integrability condition: it holds only locally
for the global process `A`, and it is assumed to be preserved by stopping, by differences and by
indistinguishability. -/
private theorem exists_decomposition_iff_locally {r : (ι → E) → Prop} {q : (ι → Ω → E) → Prop}
    (hX : ∀ ω, IsCadlag (X · ω))
    (hr0 : r 0) (hr_stop : ∀ (f : ι → E) (u : ι), ⊥ < u → r f → r fun t ↦ f (min t u))
    (hr_paste : ∀ (σ : ℕ → Ω → WithTop ι) (C : ℕ → ι → Ω → E) (ω : Ω), Monotone (σ · ω) →
      (∀ k, r (C k · ω)) → ∀ n, r (pasteStop σ C n · ω))
    (hr_glue : ∀ f, (∀ t, ∃ g, r g ∧ EqOn f g (Iic t)) → r f)
    (hq_stop : ∀ C, IsStronglyPredictable ℱ C → (∀ ω, IsCadlag (C · ω)) → (∀ ω, r (C · ω)) →
      q C → ∀ σ, IsStoppingTime ℱ σ → q (stopIndicator σ C))
    (hq_sub : ∀ C D, StronglyAdapted ℱ C → StronglyAdapted ℱ D →
      (∀ ω, IsRightContinuous (C · ω)) → (∀ ω, IsRightContinuous (D · ω)) →
      q C → q D → q (C - D))
    (hq_congr : ∀ C D, C ≡ᵐ[P] D → q C → q D) :
    (∃ M A : ι → Ω → E, X = M + A ∧ IsLocalMartingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
        IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (∀ ω, r (A · ω)) ∧
        Locally q ℱ A P) ↔
      Locally (fun Y ↦ ∃ M A : ι → Ω → E, Y = M + A ∧ Martingale M ℱ P ∧
        (∀ ω, IsCadlag (M · ω)) ∧ IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, r (A · ω)) ∧ q A) ℱ X P := by
  have hstab := ((isStable_isStronglyPredictable_isCadlag (E := E) ℱ).and
    (isStable_forall_path (𝓕 := ℱ) (Ω := Ω) hr0 hr_stop))
  have hstabq : IsStable ℱ fun Y : ι → Ω → E ↦ q Y ∧
      (IsStronglyPredictable ℱ Y ∧ ∀ ω, IsCadlag (Y · ω)) ∧ ∀ ω, r (Y · ω) :=
    isStable_iff_stopIndicator.2 fun Y ⟨hqY, hY⟩ σ hσ ↦
      ⟨hq_stop Y hY.1.1 hY.1.2 hY.2 hqY σ hσ, isStable_iff_stopIndicator.1 hstab Y hY σ hσ⟩
  constructor
  · rintro ⟨M, A, rfl, hM, -, hA, hAc, hAr, hAq⟩
    refine Locally.map₂ ℱ.isStable_martingale_isCadlag hstabq
      (isLocalMartingale_iff.1 hM)
      ((hstab.locally_and_iff_of_prop ⟨⟨hA, hAc⟩, hAr⟩).2 hAq) (· + ·) (add_zero 0) ?_
    rintro M' A' ⟨hM', hMc'⟩ ⟨hq', ⟨hA', hAc'⟩, hr'⟩
    exact ⟨M', A', rfl, hM', hMc', hA', hAc', hr', hq'⟩
  · intro hloc
    borelize ι
    -- The localizing sequence can be chosen everywhere nondecreasing, as pasting paths requires.
    have hstage : IsStable ℱ fun Y : ι → Ω → E ↦ ∃ M A : ι → Ω → E, Y = M + A ∧
        (Martingale M ℱ P ∧ ∀ ω, IsCadlag (M · ω)) ∧
        q A ∧ (IsStronglyPredictable ℱ A ∧ ∀ ω, IsCadlag (A · ω)) ∧ ∀ ω, r (A · ω) := by
      refine isStable_iff_stopIndicator.2 ?_
      rintro _ ⟨M, A, rfl, hM, hA⟩ σ hσ
      exact ⟨_, _, stopIndicator_add σ M A,
        isStable_iff_stopIndicator.1 ℱ.isStable_martingale_isCadlag M hM σ hσ,
        isStable_iff_stopIndicator.1 hstabq A hA σ hσ⟩
    obtain ⟨τ, hτ, hτmono, h⟩ := hstage.exists_monotone_localSeq_of_isComplete <| by
      refine Locally.mono ?_ hloc
      rintro Y ⟨M, A, hY, hM, hMc, hA, hAc, hr, hq⟩
      exact ⟨M, A, hY, ⟨hM, hMc⟩, hq, ⟨hA, hAc⟩, hr⟩
    choose M A hXMA hM hqA hA hAr using h
    obtain ⟨B, hB, hBc, hXB, hBpath, hBstop⟩ :=
      hτ.exists_isLocalMartingale_sub_of_stopIndicator_eq_add (fun n ↦ (hM n).1)
        (fun n ↦ (hM n).2) (fun n ↦ (hA n).1) (fun n ↦ (hA n).2) hXMA
    refine ⟨X - B, B, (sub_add_cancel X B).symm, hXB, fun ω ↦ (hX ω).sub (hBc ω), hB, hBc,
      fun ω ↦ ?_, locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ hq_congr _ _ (hBstop n).symm ?_⟩⟩
    · rcases hBpath ω with h0 | hω
      · rwa [show (B · ω) = 0 from funext h0]
      · refine hr_glue _ fun t ↦ ?_
        obtain ⟨n, hn⟩ := (hω t).exists
        exact ⟨_, hr_paste τ A ω (hτmono ω) (fun k ↦ hAr k ω) n, hn⟩
    · refine (pasteStop_induction (τ := τ) (A := A) (p := fun C ↦ StronglyAdapted ℱ C ∧
        (∀ ω, IsRightContinuous (C · ω)) ∧ q C) (fun C D hC hD ↦ ⟨hC.1.sub hD.1,
          fun ω ↦ (hC.2.1 ω).sub (hD.2.1 ω), hq_sub C D hC.1 hD.1 hC.2.1 hD.2.1 hC.2.2 hD.2.2⟩)
        (fun k j ↦ ?_) n).2.2
      have hkj := isStable_iff_stopIndicator.1 hstabq (A j) ⟨hqA j, hA j, hAr j⟩ _
        (hτ.isStoppingTime k)
      exact ⟨hkj.2.1.1.stronglyAdapted, fun ω ↦ (hkj.2.1.2 ω).isRightContinuous, hkj.1⟩

/-- The case of `exists_decomposition_iff_locally` of predictable processes with nondecreasing paths
started from `0`. -/
private theorem exists_monotone_decomposition_iff_locally {X : ι → Ω → ℝ}
    {q : (ι → Ω → ℝ) → Prop} (hX : ∀ ω, IsCadlag (X · ω))
    (hq_stop : ∀ C, IsStronglyPredictable ℱ C → (∀ ω, IsCadlag (C · ω)) →
      (∀ ω, Monotone (C · ω)) → q C → ∀ σ, IsStoppingTime ℱ σ → q (stopIndicator σ C))
    (hq_sub : ∀ C D, StronglyAdapted ℱ C → StronglyAdapted ℱ D →
      (∀ ω, IsRightContinuous (C · ω)) → (∀ ω, IsRightContinuous (D · ω)) →
      q C → q D → q (C - D))
    (hq_congr : ∀ C D, C ≡ᵐ[P] D → q C → q D) :
    (∃ M A : ι → Ω → ℝ, X = M + A ∧ IsLocalMartingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
        IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧
        A ⊥ = 0 ∧ Locally q ℱ A P) ↔
      Locally (fun Y ↦ ∃ M A : ι → Ω → ℝ, Y = M + A ∧ Martingale M ℱ P ∧
        (∀ ω, IsCadlag (M · ω)) ∧ IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0 ∧ q A) ℱ X P := by
  have h := exists_decomposition_iff_locally (P := P) (ℱ := ℱ) (q := q)
    (r := fun f : ι → ℝ ↦ Monotone f ∧ f ⊥ = 0) hX ⟨monotone_const, rfl⟩
    (fun f u _ hf ↦ ⟨hf.1.comp (monotone_id.min monotone_const), by simpa using hf.2⟩)
    (fun _ _ _ hσ hC n ↦
      ⟨Monotone.pasteStop (fun k ↦ (hC k).1) hσ n, pasteStop_apply_bot (fun k ↦ (hC k).2) n⟩)
    (fun f hf ↦ ⟨monotone_of_forall_exists_eqOn_Iic fun t ↦ (hf t).imp fun _ hg ↦ ⟨hg.1.1, hg.2⟩,
      let ⟨_, hg, hfg⟩ := hf ⊥; (hfg self_mem_Iic).trans hg.2⟩)
    (fun C hC hCc hr ↦ hq_stop C hC hCc fun ω ↦ (hr ω).1) hq_sub hq_congr
  simpa only [forall_and, and_assoc, funext_iff, Pi.zero_apply] using h

/-- The case of `exists_decomposition_iff_locally` of predictable processes with paths of locally
bounded variation started from `0`. -/
private theorem exists_finiteVariation_decomposition_iff_locally
    {q : (ι → Ω → E) → Prop} (hX : ∀ ω, IsCadlag (X · ω))
    (hq_stop : ∀ C, q C → ∀ σ, IsStoppingTime ℱ σ → q (stopIndicator σ C))
    (hq_sub : ∀ C D, StronglyAdapted ℱ C → StronglyAdapted ℱ D →
      (∀ ω, IsRightContinuous (C · ω)) → (∀ ω, IsRightContinuous (D · ω)) →
      q C → q D → q (C - D))
    (hq_congr : ∀ C D, C ≡ᵐ[P] D → q C → q D) :
    (∃ M A : ι → Ω → E, X = M + A ∧ IsLocalMartingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
        IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, LocallyBoundedVariationOn (A · ω) univ) ∧ A ⊥ = 0 ∧ Locally q ℱ A P) ↔
      Locally (fun Y ↦ ∃ M A : ι → Ω → E, Y = M + A ∧ Martingale M ℱ P ∧
        (∀ ω, IsCadlag (M · ω)) ∧ IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, LocallyBoundedVariationOn (A · ω) univ) ∧ A ⊥ = 0 ∧ q A) ℱ X P := by
  have h := exists_decomposition_iff_locally (P := P) (ℱ := ℱ) (q := q)
    (r := fun f : ι → E ↦ LocallyBoundedVariationOn f univ ∧ f ⊥ = 0) hX
    ⟨fun _ _ _ _ ↦ (eVariationOn.constant_on (subsingleton_of_forall_eq 0 (by simp))).trans_ne
      ENNReal.zero_ne_top, rfl⟩
    (fun f u _ hf ↦ ⟨hf.1.comp_min_const u, by simpa using hf.2⟩)
    (fun σ C ω _ hC n ↦ ⟨pasteStop_induction (p := fun D ↦
      LocallyBoundedVariationOn (D · ω) univ) (fun _ _ hD hD' ↦ hD.sub hD')
      (fun _ j ↦ (hC j).1.stopIndicator) n, pasteStop_apply_bot (fun k ↦ (hC k).2) n⟩)
    (fun f hf ↦ ⟨fun a b ha hb ↦ ?_, ?_⟩)
    (fun C _ _ _ ↦ hq_stop C) hq_sub hq_congr
  · simpa only [forall_and, and_assoc, funext_iff, Pi.zero_apply] using h
  · obtain ⟨g, hg, hfg⟩ := hf b
    have hsub : univ ∩ Icc a b ⊆ Iic b := inter_subset_right.trans Icc_subset_Iic_self
    exact (eVariationOn.congr (hfg.mono hsub)).trans_ne (hg.1 a b ha hb)
  · obtain ⟨g, hg, hfg⟩ := hf ⊥
    rw [hfg self_mem_Iic, hg.2]

section DoobMeyer

variable {X : ι → Ω → ℝ}

/-- **Doob–Meyer decompositions are local.** On a complete filtration, a real process `X` with
càdlàg paths is the sum of a local martingale with càdlàg paths and of a strongly predictable
process with càdlàg nondecreasing paths started from `0` if and only if it is locally the sum of a
martingale with càdlàg paths and of such a process. The decompositions of the stopped processes are
not assumed to be compatible. -/
theorem exists_doob_meyer_iff_locally (hX : ∀ ω, IsCadlag (X · ω)) :
    (∃ M A : ι → Ω → ℝ, X = M + A ∧ IsLocalMartingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
        IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0) ↔
      Locally (fun Y ↦ ∃ M A : ι → Ω → ℝ, Y = M + A ∧ Martingale M ℱ P ∧
        (∀ ω, IsCadlag (M · ω)) ∧ IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0) ℱ X P := by
  have h := exists_monotone_decomposition_iff_locally (P := P) (ℱ := ℱ) (q := fun _ ↦ True) hX
    (fun _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ _ _ ↦ trivial
  have htrue (A : ι → Ω → ℝ) : Locally (fun _ ↦ True) ℱ A P := .of_prop trivial
  simpa only [htrue, and_true] using h

/-- **Doob–Meyer decompositions of local submartingales are local.** On a complete filtration, a
real process `X` with càdlàg paths is the sum of a local martingale with càdlàg paths and of a
strongly predictable process with càdlàg nondecreasing paths started from `0` and with locally
integrable supremum if and only if it is locally a submartingale which is the sum of a martingale
with càdlàg paths and of a strongly predictable process with càdlàg nondecreasing paths started from
`0`. The decompositions of the stopped processes are not assumed to be compatible. -/
theorem exists_doob_meyer_hasLocallyIntegrableSup_iff_locally [MeasurableSpace ι] [BorelSpace ι]
    (hX : ∀ ω, IsCadlag (X · ω)) :
    (∃ M A : ι → Ω → ℝ, X = M + A ∧ IsLocalMartingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
        IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0 ∧
        HasLocallyIntegrableSup A ℱ P) ↔
      Locally (fun Y ↦ Submartingale Y ℱ P ∧ ∃ M A : ι → Ω → ℝ, Y = M + A ∧ Martingale M ℱ P ∧
        (∀ ω, IsCadlag (M · ω)) ∧ IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0) ℱ X P := by
  have h := exists_monotone_decomposition_iff_locally (P := P) (ℱ := ℱ)
    (q := fun C ↦ ∀ t, Integrable (C t) P) hX
    (fun C hC hCc hCm hq σ hσ ↦ hC.stronglyAdapted.integrable_stopIndicator_of_monotone hCm
      (fun ω ↦ (hCc ω).isRightContinuous) hq hσ)
    (fun _ _ _ _ _ _ hC hD t ↦ (hC t).sub (hD t))
    (fun _ _ hCD hC t ↦ (hC t).congr (hCD.ae_eq_eval t))
  refine Iff.trans ?_ (h.trans ⟨Locally.mono ?_, Locally.mono ?_⟩)
  · refine exists₂_congr fun M A ↦ ?_
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun hA ↦ and_congr_right fun _ ↦ and_congr_right fun hAm ↦
      and_congr_right fun hA0 ↦ (hA.stronglyMeasurable_uncurry.mono
        ℱ.predictable_le_prod).hasLocallyIntegrableSup_iff_locally_integrable_of_monotone hAm
          fun t ω ↦ ?_
    have h0 : A ⊥ ω = 0 := congrFun hA0 ω
    rw [Pi.zero_apply, Pi.zero_apply, ← h0]
    exact hAm ω bot_le
  · rintro Y ⟨M, A, hY, hM, hMc, hA, hAc, hAm, hA0, hAi⟩
    have hAs : Submartingale A ℱ P := hA.stronglyAdapted.submartingale_of_ae_le hAi
      fun s t hst ↦ ae_of_all _ fun ω ↦ hAm ω hst
    exact ⟨hY ▸ hM.submartingale.add hAs, M, A, hY, hM, hMc, hA, hAc, hAm, hA0⟩
  · rintro Y ⟨hYs, M, A, rfl, hM, hMc, hA, hAc, hAm, hA0⟩
    refine ⟨M, A, rfl, hM, hMc, hA, hAc, hAm, hA0, fun t ↦ ?_⟩
    simpa using (hYs.integrable t).sub (hM.integrable t)

end DoobMeyer

section FiniteVariation

/-- **Decompositions with a predictable part of finite variation are local.** On a complete
filtration, a process `X` with càdlàg paths in a Banach space is the sum of a local martingale with
càdlàg paths and of a strongly predictable process with càdlàg paths of locally bounded variation
started from `0` if and only if it is locally the sum of a martingale with càdlàg paths and of such
a process. The decompositions of the stopped processes are not assumed to be compatible. -/
theorem exists_isLocalMartingale_add_locallyBoundedVariationOn_iff_locally
    (hX : ∀ ω, IsCadlag (X · ω)) :
    (∃ M A : ι → Ω → E, X = M + A ∧ IsLocalMartingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
        IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, LocallyBoundedVariationOn (A · ω) univ) ∧ A ⊥ = 0) ↔
      Locally (fun Y ↦ ∃ M A : ι → Ω → E, Y = M + A ∧ Martingale M ℱ P ∧
        (∀ ω, IsCadlag (M · ω)) ∧ IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, LocallyBoundedVariationOn (A · ω) univ) ∧ A ⊥ = 0) ℱ X P := by
  have h := exists_finiteVariation_decomposition_iff_locally (P := P) (ℱ := ℱ)
    (q := fun _ ↦ True) hX (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ _ _ ↦ trivial
  have htrue (A : ι → Ω → E) : Locally (fun _ ↦ True) ℱ A P := .of_prop trivial
  simpa only [htrue, and_true] using h

/-- **Decompositions with a predictable part of integrable variation are local.** As in
`TauCeti.exists_isLocalMartingale_add_locallyBoundedVariationOn_iff_locally`, where the variation of
the predictable part on each `[⊥, t]` is moreover integrable for the stopped processes, and locally
integrable for the process `X`. -/
theorem exists_isLocalMartingale_add_lintegral_eVariationOn_lt_top_iff_locally
    (hX : ∀ ω, IsCadlag (X · ω)) :
    (∃ M A : ι → Ω → E, X = M + A ∧ IsLocalMartingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧
        IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, LocallyBoundedVariationOn (A · ω) univ) ∧ A ⊥ = 0 ∧
        Locally (fun B ↦ ∀ t, ∫⁻ ω, eVariationOn (B · ω) (Iic t) ∂P < ∞) ℱ A P) ↔
      Locally (fun Y ↦ ∃ M A : ι → Ω → E, Y = M + A ∧ Martingale M ℱ P ∧
        (∀ ω, IsCadlag (M · ω)) ∧ IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, LocallyBoundedVariationOn (A · ω) univ) ∧ A ⊥ = 0 ∧
        ∀ t, ∫⁻ ω, eVariationOn (A · ω) (Iic t) ∂P < ∞) ℱ X P := by
  refine exists_finiteVariation_decomposition_iff_locally
    (q := fun C ↦ ∀ t, ∫⁻ ω, eVariationOn (C · ω) (Iic t) ∂P < ∞) hX
    (fun C hq σ _ t ↦ (lintegral_mono fun ω ↦
      eVariationOn_stopIndicator_le σ C ω (IsLowerSet.Iic t)).trans_lt (hq t))
    (fun C D hC _ hCc _ hqC hqD t ↦ ?_)
    (fun _ _ hCD hC t ↦ (lintegral_congr_ae
      (hCD.symm.ae_eq.fun_comp (eVariationOn · (Iic t)))).trans_lt (hC t))
  have hm : Measurable fun ω ↦ eVariationOn (C · ω) (Iic t) := by
    simpa only [Icc_bot] using ((hC.eVariationOn_Icc (a := ⊥)
      fun ω ↦ (hCc ω).isRightContinuousOn) t).measurable.mono (ℱ.le t) le_rfl
  calc ∫⁻ ω, eVariationOn ((C - D) · ω) (Iic t) ∂P
      ≤ ∫⁻ ω, eVariationOn (C · ω) (Iic t) + eVariationOn (D · ω) (Iic t) ∂P :=
        lintegral_mono fun ω ↦ eVariationOn.sub_le (f := (C · ω)) (g := (D · ω))
    _ = ∫⁻ ω, eVariationOn (C · ω) (Iic t) ∂P + ∫⁻ ω, eVariationOn (D · ω) (Iic t) ∂P :=
        lintegral_add_left hm _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hqC t, hqD t⟩

end FiniteVariation

end TauCeti
