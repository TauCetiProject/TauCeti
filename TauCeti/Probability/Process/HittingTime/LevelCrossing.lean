/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.HittingTime.Progressive
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.MeasureTheory.Integral.Bochner.ExceptionalSet
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.InverseClock
import TauCeti.Probability.Process.HittingTime.Monotone
import TauCeti.Probability.Process.LevelLocalizer
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.SupremumProcess

/-!
# Localization of càdlàg processes at level crossings

For a right-continuous filtration with complete trims of an s-finite measure, the first times at
which a real strongly progressive process with almost surely càdlàg paths reaches the levels of a
nondecreasing sequence tending to infinity form a localizing sequence. They tend to `⊤` because a
càdlàg path is bounded on every compact interval of time (`IsCadlag.tendsto_hittingAfter_Ici`), and
they are stopping times by the debut theorem. When time has a last element, whole paths are bounded,
and the crossing times are eventually equal to `⊤`. An adapted process all of whose paths are càdlàg
is strongly progressive when time is second countable, so the result applies to it.

Applied to the norm of a process, this localizes a strongly progressive process with almost surely
càdlàg paths in a seminormed group so that every stage is bounded strictly before the time at which
it is stopped. For an arbitrary process, let `ρ` be the infimum of the times at which its norm is at
least `K`. Up to time `t`, the process stopped at `ρ` is bounded in norm by `max K 0`, plus the norm
of its value at `ρ` if `ρ ≤ t` (`MeasureTheory.biSup_eNorm_stoppedProcess_leastGE_le`). No bound on
the jumps is assumed: the value at `ρ` may exceed `K`.

The first times at which the running supremum of the norm of a strongly adapted process with càdlàg
paths reaches the levels `n` form a localizing sequence for every filtration
(`MeasureTheory.StronglyAdapted.isLocalizingSequence_leastGE_biSup_eNorm`), and strictly before them
the norm is less than `n` (`MeasureTheory.norm_lt_of_lt_leastGE_biSup_eNorm`). When only the
processes stopped along a localizing sequence are adapted and càdlàg, stopping also at these times
gives again a localizing sequence
(`ProbabilityTheory.IsLocalizingSequence.inf_leastGE_biSup_eNorm`).

When the jumps of an adapted right-continuous process are bounded by `c`, its norm is at most
`a + c` up to and including the first time at which it exceeds `a`
(`MeasureTheory.StronglyAdapted.exists_isStoppingTime_norm_le_add`). That time is a stopping time
for every right-continuous filtration, which need not be complete.

Likewise, take a nondecreasing sequence of levels tending to infinity and, for each level, the
infimum of the times, from a given date on, at which a real adapted process with càdlàg paths is
strictly above it. These infima form a localizing sequence as soon as the filtration is
right-continuous, whether or not it is complete
(`MeasureTheory.Adapted.isLocalizingSequence_hittingAfter_Ioi`). This applies to the norm of a
process (`MeasureTheory.StronglyAdapted.isLocalizingSequence_hittingAfter_norm_Ioi`), and time need
not have a least element. An infimum need not be attained: the process may equal the level there.

## Main statements

* `MeasureTheory.IsStronglyProgressive.isLocalizingSequence_leastGE`: level crossings of a real
  strongly progressive process with almost surely càdlàg paths form a localizing sequence.
* `MeasureTheory.IsStronglyProgressive.isLocalizingSequence_leastGE_norm`: the same for the norm of
  a process.
* `MeasureTheory.Adapted.isLocalizingSequence_hittingAfter_Ioi`: the first passages of a real
  adapted process strictly above the levels, for a right-continuous filtration.
* `MeasureTheory.StronglyAdapted.isLocalizingSequence_hittingAfter_norm_Ioi`: the same for the norm
  of a process.
* `MeasureTheory.StronglyAdapted.isLocalizingSequence_leastGE_biSup_eNorm`: the levels of the
  running supremum of the norm form a localizing sequence, for every filtration.
* `ProbabilityTheory.IsLocalizingSequence.inf_leastGE_biSup_eNorm`: the same along a localizing
  sequence on whose stages the process is adapted and càdlàg.
* `MeasureTheory.biSup_eNorm_stoppedProcess_leastGE_le`: the bound on the supremum of the process
  stopped when its norm reaches a level.
* `MeasureTheory.StronglyAdapted.exists_isStoppingTime_norm_le_add`: the first passage above a level
  of an adapted right-continuous process with bounded jumps.
* `MeasureTheory.StronglyAdapted.exists_isStoppingTime_sq_norm_le`: an integrable bound on the
  squared norm of such a process, vanishing at `⊥`, up to a stopping time, in terms of the
  probability of reaching the level.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapters III
  and VII.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §23.

## Provenance

That level crossings form a localizing sequence is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/StochasticIntegral/LocalizingLeastGE.lean` by Rémy Degenne and Yongxi Lin. No code
was copied; the statements and proofs here are written from the mathematics.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

section OpenLevels

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  {P : Measure Ω} [ℱ.IsRightContinuous] {c : ℕ → ℝ}

/-- Let the levels `c n` be nondecreasing and tend to infinity, and let `ρ n` be the infimum of the
times `t ≥ a` at which a real adapted process with càdlàg paths is strictly above `c n` (`⊤` if
there are none). For a right-continuous filtration, which need not be complete, the times `ρ n` form
a localizing sequence, for any measure and any starting time `a`. From `a` on and strictly before
`ρ n` the process is at most `c n` (`Function.notMem_of_lt_hittingAfter`). The infimum need not be
attained: the process may equal `c n` at the time `ρ n`. -/
theorem Adapted.isLocalizingSequence_hittingAfter_Ioi {X : ι → Ω → ℝ} (hX : Adapted ℱ X)
    (hc : ∀ ω, IsCadlag (X · ω)) (hcm : Monotone c) (hct : Tendsto c atTop atTop) (a : ι) :
    ProbabilityTheory.IsLocalizingSequence ℱ
      (fun n ω ↦ Function.hittingAfter (X · ω) (Ioi (c n)) a) P where
  isStoppingTime _ := hX.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
    (fun ω ↦ (hc ω).isRightContinuous) isOpen_Ioi a
  -- The process exceeds `c n` strictly no sooner than it reaches `c n`.
  tendsto_top := ae_of_all _ fun ω ↦ tendsto_nhds_top_mono'
    ((hc ω).tendsto_hittingAfter_Ici hct a) fun _ ↦
      Function.hittingAfter_set_antitone _ a Ioi_subset_Ici_self
  mono := ae_of_all _ fun ω ↦ (Function.monotone_hittingAfter_Ioi (X · ω) a).comp hcm

/-- The infima of the times `t ≥ a` at which the norm of a strongly adapted process with càdlàg
paths is strictly above levels `c n`, nondecreasing and tending to infinity, form a localizing
sequence. The filtration is right-continuous but need not be complete. This is
`MeasureTheory.Adapted.isLocalizingSequence_hittingAfter_Ioi` for the norm of the process. -/
theorem StronglyAdapted.isLocalizingSequence_hittingAfter_norm_Ioi [SeminormedAddGroup E]
    {X : ι → Ω → E} (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω)) (hcm : Monotone c)
    (hct : Tendsto c atTop atTop) (a : ι) :
    ProbabilityTheory.IsLocalizingSequence ℱ
      (fun n ω ↦ Function.hittingAfter (fun t ↦ ‖X t ω‖) (Ioi (c n)) a) P :=
  Adapted.isLocalizingSequence_hittingAfter_Ioi (X := fun t ω ↦ ‖X t ω‖)
    (fun t ↦ (continuous_norm.comp_stronglyMeasurable (hX t)).measurable)
    (fun ω ↦ (hc ω).continuous_comp continuous_norm) hcm hct a

end OpenLevels

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι]

/-- Let `ρ` be the infimum of the times at which the norm of a process is at least `K` (`⊤` if there
are none). Up to time `t`, the process stopped at `ρ` is bounded in norm by `max K 0`, plus the norm
of its value at `ρ` if `ρ ≤ t`. The infimum need not be attained, and `K` may be negative. -/
theorem biSup_eNorm_stoppedProcess_leastGE_le [SeminormedAddGroup E] (X : ι → Ω → E) (K : ℝ)
    (t : ι) (ω : Ω) :
    ⨆ s ≤ t, ‖stoppedProcess X (leastGE (fun u ω ↦ ‖X u ω‖) K) s ω‖ₑ ≤
      ENNReal.ofReal K + {ω | leastGE (fun u ω ↦ ‖X u ω‖) K ω ≤ t}.indicator
        (fun ω ↦ ‖stoppedValue X (leastGE (fun u ω ↦ ‖X u ω‖) K) ω‖ₑ) ω := by
  refine iSup₂_le fun s hst ↦ ?_
  rcases lt_or_ge (s : WithTop ι) (leastGE (fun u ω ↦ ‖X u ω‖) K ω) with hs | hs
  · rw [stoppedProcess_eq_of_le hs.le]
    have hlt : ‖X s ω‖ < K := not_le.1 (Function.notMem_of_lt_hittingAfter bot_le hs)
    rw [← ofReal_norm]
    exact le_add_right (ENNReal.ofReal_le_ofReal hlt.le)
  · have hle : leastGE (fun u ω ↦ ‖X u ω‖) K ω ≤ t := hs.trans (WithTop.coe_le_coe.2 hst)
    rw [stoppedProcess_eq_of_ge hs, indicator_of_mem (by simpa using hle), stoppedValue]
    exact le_add_self

variable [TopologicalSpace ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  {P : Measure Ω} [ℱ.IsRightContinuous]

/-- **The first passage above a level of a process with bounded jumps.** Let `V` be an adapted
process with right-continuous paths, for a right-continuous filtration. Suppose that almost surely
`‖V ⊥‖ ≤ a + c` and, at every time `s` of `(⊥, T]`, the path has a left value `V' s ω` and a jump of
norm at most `c`. Then there is a stopping time `ρ` before which `‖V‖ ≤ a`, up to which (and up to
time `T`) `‖V‖ ≤ a + c` almost surely, and which can only occur by time `T` if `‖V‖` reaches `a` by
time `T`. -/
theorem StronglyAdapted.exists_isStoppingTime_norm_le_add [SecondCountableTopology ι]
    [SeminormedAddGroup E] {V V' : ι → Ω → E} (hV : StronglyAdapted ℱ V)
    (hVc : ∀ ω, IsRightContinuous (V · ω)) {a c : ℝ} {T : ι}
    (hbot : ∀ᵐ ω ∂P, ‖V ⊥ ω‖ ≤ a + c)
    (hV' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, Tendsto (fun x : Iio s ↦ V x ω) atTop (𝓝 (V' s ω)))
    (hjump : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, ‖V s ω - V' s ω‖ ≤ c) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime ℱ ρ ∧ (∀ ω, ρ ω ≤ T → ∃ t ≤ T, a ≤ ‖V t ω‖) ∧
      (∀ ω (t : ι), t < ρ ω → ‖V t ω‖ ≤ a) ∧
        ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ι) ≤ ρ ω → ‖V t ω‖ ≤ a + c := by
  have hVnc (ω : Ω) : IsRightContinuous fun t ↦ ‖V t ω‖ := fun t ↦ (hVc ω t).norm
  have hlt (ω : Ω) (t : ι) (ht : t < Function.hittingAfter (fun t ↦ ‖V t ω‖) (Ioi a) ⊥) :
      ‖V t ω‖ ≤ a := not_lt.1 (Function.notMem_of_lt_hittingAfter bot_le ht)
  refine ⟨fun ω ↦ Function.hittingAfter (fun t ↦ ‖V t ω‖) (Ioi a) ⊥,
    Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
      (fun t ↦ (continuous_norm.comp_stronglyMeasurable (hV t)).measurable) hVnc isOpen_Ioi ⊥,
    fun ω hω ↦ ?_, hlt, ?_⟩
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

/-- **An integrable bound on the squared norm of a process with bounded jumps.**
Let `W` be an adapted process with right-continuous paths vanishing at `⊥`, for a right-continuous
filtration, whose jumps in `(⊥, T]` have norm at most `c`, and let `p` be the probability that `‖W‖`
reaches `a` by time `T`. Then there are a stopping time `ρ`, which occurs by time `T` with
probability at most `p`, and an integrable random variable `g` of integral at most
`a ^ 2 P(Ω) + (a + c) ^ 2 p`, such that almost surely `‖W‖ ^ 2 ≤ g` up to `ρ` and up to time `T`.
The reals `a` and `c` may be negative. -/
theorem StronglyAdapted.exists_isStoppingTime_sq_norm_le [SecondCountableTopology ι]
    [IsFiniteMeasure P] [SeminormedAddGroup E] {W W' : ι → Ω → E} (hW : StronglyAdapted ℱ W)
    (hWc : ∀ ω, IsRightContinuous (W · ω)) {a c : ℝ} {T : ι} (hW0 : ∀ᵐ ω ∂P, W ⊥ ω = 0)
    (hW' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, Tendsto (fun x : Iio s ↦ W x ω) atTop (𝓝 (W' s ω)))
    (hjump : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, ‖W s ω - W' s ω‖ ≤ c) :
    ∃ (ρ : Ω → WithTop ι) (g : Ω → ℝ), IsStoppingTime ℱ ρ ∧ Integrable g P ∧
      P {ω | ρ ω ≤ T} ≤ P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖} ∧
      ENNReal.ofReal (∫ ω, g ω ∂P) ≤ ENNReal.ofReal (a ^ 2) * P univ +
        ENNReal.ofReal ((a + c) ^ 2) * P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖} ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ι) ≤ ρ ω → ‖W t ω‖ ^ 2 ≤ g ω := by
  -- If `a < 0`, take `ρ = ⊥`: the norm reaches `a` at time `⊥`, where `W` vanishes.
  rcases lt_or_ge a 0 with ha | ha
  · refine ⟨fun _ ↦ ⊥, 0, isStoppingTime_const ℱ ⊥, integrable_zero _ _ _,
      measure_mono fun ω _ ↦ ⟨⊥, bot_le, ha.le.trans (norm_nonneg _)⟩, by simp, ?_⟩
    filter_upwards [hW0] with ω hW0 t _ ht
    obtain rfl : t = ⊥ := le_bot_iff.1 (WithTop.coe_le_coe.1 ht)
    simp [hW0]
  -- If `c < 0`, there is almost surely no time in `(⊥, T]`, and `ρ = ⊤` is suitable.
  rcases lt_or_ge c 0 with hc | hc
  · refine ⟨fun _ ↦ ⊤, 0, isStoppingTime_top ℱ, integrable_zero _ _ _, by simp, by simp, ?_⟩
    filter_upwards [hW0, hjump] with ω hW0 hjump t htT _
    rcases eq_bot_or_bot_lt t with rfl | hpos
    · simp [hW0]
    · exact absurd ((norm_nonneg _).trans (hjump t ⟨hpos, htT⟩)) hc.not_ge
  obtain ⟨ρ, hρ, hreach, hlt, hle⟩ := hW.exists_isStoppingTime_norm_le_add hWc
    (hW0.mono fun ω h ↦ by simpa [h] using add_nonneg ha hc) hW' hjump
  have hR : MeasurableSet {ω | ρ ω ≤ T} := ℱ.le T _ (hρ T)
  have hp : P {ω | ρ ω ≤ T} ≤ P {ω | ∃ t ≤ T, a ≤ ‖W t ω‖} := measure_mono hreach
  refine ⟨ρ, fun ω ↦ a ^ 2 + {ω | ρ ω ≤ T}.indicator (fun _ ↦ (a + c) ^ 2) ω, hρ,
    (integrable_const _).add ((integrable_const _).indicator hR), hp,
    (TauCeti.ofReal_integral_const_add_indicator_le P _ _ _).trans (by gcongr), ?_⟩
  filter_upwards [hle] with ω hle t htT ht
  by_cases h : ρ ω ≤ T
  · have := pow_le_pow_left₀ (norm_nonneg _) (hle t htT ht) 2
    simpa [h] using this.trans (le_add_of_nonneg_left (sq_nonneg a))
  · have := hlt ω t ((WithTop.coe_le_coe.2 htT).trans_lt (not_le.1 h))
    simpa [h] using pow_le_pow_left₀ (norm_nonneg _) this 2

/-! ### Levels of the running supremum of the norm -/

section RunningSup

omit [TopologicalSpace ι] [OrderTopology ι] [ℱ.IsRightContinuous] in
/-- Strictly before the first time at which the running supremum of the norm of a process reaches
the level `n`, the norm of the process is less than `n`. -/
theorem norm_lt_of_lt_leastGE_biSup_eNorm [SeminormedAddGroup E] {X : ι → Ω → E} {ω : Ω} {n : ℕ}
    {s : ι} (h : (s : WithTop ι) < leastGE (fun t ω ↦ ⨆ r ≤ t, ‖X r ω‖ₑ) n ω) : ‖X s ω‖ < n := by
  have hs : ¬ (n : ℝ≥0∞) ≤ ⨆ r ≤ s, ‖X r ω‖ₑ := Function.notMem_of_lt_hittingAfter bot_le h
  have hsup : ‖X s ω‖ₑ ≤ ⨆ r ≤ s, ‖X r ω‖ₑ := le_iSup₂_of_le s le_rfl le_rfl
  have hlt : ‖X s ω‖ₑ < n := hsup.trans_lt (not_le.1 hs)
  rwa [← ofReal_norm, ENNReal.ofReal_lt_natCast] at hlt
  rintro rfl
  simp at hlt

variable [SecondCountableTopology ι]

omit [ℱ.IsRightContinuous] in
/-- For a strongly adapted process with càdlàg paths, the first times at which the running supremum
of its norm reaches the levels `n` form a localizing sequence. No condition on the filtration is
needed. -/
theorem StronglyAdapted.isLocalizingSequence_leastGE_biSup_eNorm [SeminormedAddGroup E]
    {X : ι → Ω → E} (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω)) (P : Measure Ω) :
    ProbabilityTheory.IsLocalizingSequence ℱ
      (fun n : ℕ ↦ leastGE (fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) n) P := by
  borelize ι
  have hrc (ω : Ω) : IsRightContinuous fun t ↦ ‖X t ω‖ₑ :=
    (hc ω).isRightContinuous.continuous_comp continuous_eNorm
  refine Adapted.isLocalizingSequence_hittingAfter_Ici
    (A := fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ)
    (Adapted.isProgressive_biSup_le_of_isRightContinuous (fun t ↦ (hX t).eNorm) hrc).adapted
    (fun ω ↦ isRightContinuous_iff_continuousWithinAt_Ici.1 (hrc ω).biSup_le)
    (fun ω s t hst ↦ biSup_mono fun r hr ↦ le_trans hr hst) P
    (.of_forall fun ω t ↦ ?_) ENNReal.tendsto_nat_nhds_top Nat.mono_cast ⊥
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_image_of_isCadlag_of_isCompact (hc ω) (isCompact_Icc (a := ⊥) (b := t)))
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup₂_le fun s hs ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC _ (mem_image_of_mem _ ⟨bot_le, hs⟩))

omit [ℱ.IsRightContinuous] in
/-- Let `σ` be a localizing sequence along which the stopped processes `X^{σ k}` are strongly
adapted with càdlàg paths. Stopping also when the running supremum of the norm of `X^{σ k}` reaches
`k` gives again a localizing sequence, although the paths of `X` itself need not be càdlàg. -/
theorem _root_.ProbabilityTheory.IsLocalizingSequence.inf_leastGE_biSup_eNorm
    [SeminormedAddGroup E] {X : ι → Ω → E} {σ : ℕ → Ω → WithTop ι}
    (hσ : ProbabilityTheory.IsLocalizingSequence ℱ σ P)
    (hYa : ∀ k, StronglyAdapted ℱ (stopIndicator (σ k) X))
    (hYc : ∀ k ω, IsCadlag (stopIndicator (σ k) X · ω)) :
    ProbabilityTheory.IsLocalizingSequence ℱ (fun k : ℕ ↦
      σ k ⊓ leastGE (fun t ω ↦ ⨆ s ≤ t, ‖stopIndicator (σ k) X s ω‖ₑ) k) P := by
  have hloc (k : ℕ) := (hYa k).isLocalizingSequence_leastGE_biSup_eNorm (hYc k) P
  have hhit (k n : ℕ) (ω : Ω) (t : ι) :
      leastGE (fun t ω ↦ ⨆ s ≤ t, ‖stopIndicator (σ k) X s ω‖ₑ) n ω ≤ t ↔
        (n : ℝ≥0∞) ≤ ⨆ s ≤ t, ‖stopIndicator (σ k) X s ω‖ₑ :=
    (Monotone.hittingAfter_le_iff (fun _ _ h ↦ biSup_mono fun _ hr ↦ le_trans hr h)
      (((hYc k ω).isRightContinuous.continuous_comp continuous_eNorm).biSup_le)
      isClosed_Ici (IsUpperSet.Ici _)).trans (and_iff_right bot_le)
  -- Before `σ k`, the stopped processes have the same running supremum.
  have hsup (ω : Ω) (k l : ℕ) (hkl : σ k ω ≤ σ l ω) (t : ι) (ht : (t : WithTop ι) < σ k ω) :
      ⨆ s ≤ t, ‖stopIndicator (σ k) X s ω‖ₑ =
        ⨆ s ≤ t, ‖stopIndicator (σ l) X s ω‖ₑ :=
    iSup_congr fun s ↦ iSup_congr fun hs ↦ by
      have h := (WithTop.coe_le_coe.2 hs).trans_lt ht
      rw [stopIndicator_apply_of_lt h,
        stopIndicator_apply_of_lt (h.trans_le hkl)]
  refine
    { isStoppingTime := fun k ↦ (hσ.isStoppingTime k).min ((hloc k).isStoppingTime k)
      mono := ?mono
      tendsto_top := ?tendsto }
  case mono =>
    filter_upwards [hσ.mono] with ω hmono k l hkl
    refine le_inf (inf_le_left.trans (hmono hkl)) (not_lt.1 fun h ↦ ?_)
    simp only [Pi.inf_apply] at h
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (h.trans_le le_top).ne
    rw [← ht, lt_inf_iff] at h
    have hl := (hhit l l ω t).1 ht.ge
    rw [← hsup ω k l (hmono hkl) t h.1] at hl
    exact h.2.not_ge ((hhit k k ω t).2 ((Nat.cast_le.2 hkl).trans hl))
  filter_upwards [hσ.tendsto_top, hσ.mono, ae_all_iff.2 fun k ↦ (hloc k).tendsto_top]
    with ω htop hmono hY
  refine (WithTop.tendsto_nhds_top_iff _).2 fun T ↦ ?_
  have hσT := (WithTop.tendsto_nhds_top_iff _).1 htop T
  obtain ⟨K, hK⟩ := hσT.exists
  obtain ⟨n, hn⟩ := ((WithTop.tendsto_nhds_top_iff _).1 (hY K) T).exists
  filter_upwards [hσT, eventually_ge_atTop K, eventually_ge_atTop n] with k hk hkK hkn
  refine lt_inf_iff.2 ⟨hk, not_le.1 fun h ↦ hn.not_ge ((hhit K n ω T).2 ?_)⟩
  rw [hsup ω K k (hmono hkK) T hK]
  exact (Nat.cast_le.2 hkn).trans ((hhit k k ω T).1 h)

end RunningSup

variable [MeasurableSpace ι] [SFinite P] [∀ t, (P.trim (ℱ.le t)).IsComplete] {c : ℕ → ℝ}

namespace IsStronglyProgressive

variable [FirstCountableTopology ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι]

/-- For a right-continuous filtration with complete trims of an s-finite measure `P`, the first
times at which a real strongly progressive process with almost surely càdlàg paths reaches the
levels `c n`, nondecreasing and tending to infinity, form a localizing sequence. -/
theorem isLocalizingSequence_leastGE {X : ι → Ω → ℝ} (hX : IsStronglyProgressive ℱ X)
    (hcad : ∀ᵐ ω ∂P, IsCadlag (X · ω)) (hcm : Monotone c) (hc : Tendsto c atTop atTop) :
    ProbabilityTheory.IsLocalizingSequence ℱ (fun n ↦ leastGE X (c n)) P where
  isStoppingTime n := hX.isStoppingTime_leastGE P (c n)
  tendsto_top := hcad.mono fun _ hω ↦ hω.tendsto_hittingAfter_Ici hc ⊥
  mono := ae_of_all _ fun ω _ _ hij ↦
    Function.hittingAfter_set_antitone (X · ω) ⊥ (Ici_subset_Ici.2 (hcm hij))

/-- For a right-continuous filtration with complete trims of an s-finite measure `P`, the first
times at which the norm of a strongly progressive process with almost surely càdlàg paths reaches
the levels `c n`, nondecreasing and tending to infinity, form a localizing sequence. -/
theorem isLocalizingSequence_leastGE_norm [SeminormedAddGroup E] {X : ι → Ω → E}
    (hX : IsStronglyProgressive ℱ X) (hcad : ∀ᵐ ω ∂P, IsCadlag (X · ω)) (hcm : Monotone c)
    (hc : Tendsto c atTop atTop) :
    ProbabilityTheory.IsLocalizingSequence ℱ (fun n ↦ leastGE (fun t ω ↦ ‖X t ω‖) (c n)) P :=
  isLocalizingSequence_leastGE (fun t ↦ continuous_norm.comp_stronglyMeasurable (hX t))
    (hcad.mono fun _ hω ↦ hω.continuous_comp continuous_norm) hcm hc

end IsStronglyProgressive

/-- For a right-continuous filtration with complete trims of an s-finite measure `P`, the first
times at which a real adapted process with càdlàg paths reaches the levels `c n`, nondecreasing
and tending to infinity, form a localizing sequence. -/
theorem StronglyAdapted.isLocalizingSequence_leastGE [SecondCountableTopology ι]
    [OpensMeasurableSpace ι] [StandardBorelSpace ι]
    {X : ι → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hcad : ∀ ω, IsCadlag (X · ω)) (hcm : Monotone c)
    (hc : Tendsto c atTop atTop) :
    ProbabilityTheory.IsLocalizingSequence ℱ (fun n ↦ leastGE X (c n)) P :=
  (hX.isStronglyProgressive_of_isRightContinuous fun ω ↦
    (hcad ω).isRightContinuous).isLocalizingSequence_leastGE (ae_of_all _ hcad) hcm hc

end MeasureTheory
