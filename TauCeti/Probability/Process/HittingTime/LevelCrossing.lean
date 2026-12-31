/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.HittingTime.Progressive
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.Bochner.ExceptionalSet
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.InverseClock
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.Cadlag

/-!
# Localization of càdlàg processes at level crossings

In this file, time is a conditionally complete linear order with a least element `⊥` and, except in
the bound for an arbitrary process, its order topology. Completeness is needed: a càdlàg path
indexed by the nonnegative rationals may be unbounded on a bounded interval. The bound in
probability for the running supremum uses it only through the compactness of closed intervals, and
is stated for a linear order with that property.

Let time be first countable and standard Borel. For a right-continuous filtration with complete
trims of an s-finite measure, the first times at which a real strongly progressive process with
almost surely càdlàg paths reaches the levels of a nondecreasing sequence tending to infinity form a
localizing sequence. They tend to `⊤` because a càdlàg path is bounded on every compact interval of
time (`IsCadlag.tendsto_hittingAfter_Ici`), and they are stopping times by the debut theorem. When
time has a last element, whole paths are bounded, and the crossing times are eventually equal to
`⊤`. A strongly adapted process all of whose paths are càdlàg is strongly progressive when time is
second countable, so the result applies to it.

Applied to the norm of a process, this localizes a strongly progressive process with almost surely
càdlàg paths in a seminormed group so that every stage is bounded strictly before the time at which
it is stopped. For an arbitrary process, let `ρ` be the infimum of the times at which its norm is at
least `K`. Up to time `t`, the process stopped at `ρ` is bounded in norm by `max K 0`, plus the norm
of its value at `ρ` if `ρ ≤ t` (`MeasureTheory.biSup_eNorm_stoppedProcess_leastGE_le`). No bound on
the jumps is assumed: the value at `ρ` may exceed `K`.

Let time be a second countable, conditionally complete linear order with a least element and its
order topology. Take a strongly adapted right-continuous process, a level `a`, and a
right-continuous filtration, which need not be complete. There is a stopping time `ρ` before which
the norm of the process is at most `a`, and which can only occur by a time `t` if the norm reaches
`a` by time `t` (`MeasureTheory.StronglyAdapted.exists_isStoppingTime_norm_le_of_lt`). Suppose that
almost surely the norm at time `⊥` is at most `a + c` and the paths have left values and jumps of
norm at most `c` on `(⊥, T]`. Then there is a stopping time `ρ` before which the norm is at most
`a`, which can only occur by time `T` if the norm reaches `a` by time `T`, and such that almost
surely the norm is at most `a + c` up to and including `ρ`, and up to time `T`
(`MeasureTheory.StronglyAdapted.exists_isStoppingTime_norm_le_add`). These statements only assert
that `ρ` exists. The proof takes the infimum of the times at which the norm exceeds `a`; that this
specific hitting time is a stopping time is
`MeasureTheory.Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous`.

Likewise, take a nondecreasing sequence of levels tending to infinity and, for each level, the
infimum of the times, from a given date on, at which a real adapted process with càdlàg paths is
strictly above it. These infima form a localizing sequence as soon as the filtration is
right-continuous, whether or not it is complete
(`MeasureTheory.Adapted.isLocalizingSequence_hittingAfter_Ioi`). This applies to the norm of a
process (`MeasureTheory.StronglyAdapted.isLocalizingSequence_hittingAfter_norm_Ioi`), and time need
not have a least element. An infimum need not be attained: the process may equal the level there.

## Main statements

Time is a conditionally complete linear order with a least element and, except in
`MeasureTheory.biSup_eNorm_stoppedProcess_leastGE_le`, its order topology. In
`MeasureTheory.exists_measure_exists_lt_norm_le`, compactness of closed intervals replaces
conditional completeness. The two statements about first passages strictly above the levels,
`MeasureTheory.Adapted.isLocalizingSequence_hittingAfter_Ioi` and its version for the norm, need no
least element, but time is second countable there.

* `MeasureTheory.IsStronglyProgressive.isLocalizingSequence_leastGE`: level crossings of a real
  strongly progressive process with almost surely càdlàg paths form a localizing sequence.
* `MeasureTheory.IsStronglyProgressive.isLocalizingSequence_leastGE_norm`: the same for the norm of
  a process.
* `MeasureTheory.Adapted.isLocalizingSequence_hittingAfter_Ioi`: the first passages of a real
  adapted process strictly above the levels, for a right-continuous filtration.
* `MeasureTheory.StronglyAdapted.isLocalizingSequence_hittingAfter_norm_Ioi`: the same for the norm
  of a process.
* `MeasureTheory.biSup_eNorm_stoppedProcess_leastGE_le`: the bound on the supremum of the process
  stopped when its norm reaches a level.
* `MeasureTheory.exists_measure_exists_lt_norm_le`: for a finite measure and second countable time,
  the running supremum of the norm of a process with almost surely càdlàg paths and almost
  everywhere measurable norms is bounded in probability.
* `MeasureTheory.StronglyAdapted.exists_isStoppingTime_norm_le_of_lt`: for second countable time and
  a right-continuous filtration, existence of a stopping time before which the norm of a strongly
  adapted right-continuous process is at most a given level, and which can only occur once the norm
  has reached that level.
* `MeasureTheory.StronglyAdapted.exists_isStoppingTime_norm_le_add`: under the same assumptions,
  existence of such a stopping time up to and including which the norm is almost surely bounded,
  when, almost surely, the initial value is bounded and the path has left values on `(⊥, T]` and
  jumps from them of bounded norm.
* `MeasureTheory.StronglyAdapted.exists_isStoppingTime_sq_norm_le`: if moreover the measure is
  finite and the process almost surely vanishes at `⊥`, an integrable bound on its squared norm up
  to a stopping time, in terms of the probability of reaching the level.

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

variable {ι Ω E : Type*}

/-- **The running supremum of a càdlàg process is bounded in probability.** Let time be a second
countable linear order with a least element and its order topology, whose closed intervals are
compact, and let the measure be finite. For a process with almost surely càdlàg paths, whose norms
up to time `T` are almost everywhere measurable, the probability that the norm exceeds a level `K`
by time `T` is as small as wanted for `K` large. -/
theorem exists_measure_exists_lt_norm_le [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] [CompactIccSpace ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [SeminormedAddGroup E] {X : ι → Ω → E} (T : ι)
    (hX : ∀ t ≤ T, AEMeasurable (‖X t ·‖ₑ) P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag (X · ω)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ P {ω | ∃ t ≤ T, K < ‖X t ω‖} ≤ ε := by
  have hmeas : AEMeasurable (fun ω ↦ ⨆ t ≤ T, ‖X t ω‖ₑ) P :=
    aemeasurable_iSup_le hX <| hcad.mono fun ω hω t _ ↦ (hω.isRightContinuous t).eNorm
  -- almost surely, the supremum is eventually at most `r`
  have hlim : Tendsto (fun r : ℝ ↦ P {ω | ⨆ t ≤ T, ‖X t ω‖ₑ ≤ ENNReal.ofReal r}ᶜ) atTop (𝓝 0) := by
    refine tendsto_measure_compl_of_ae_eventually_mem
      (.of_forall fun r ↦ nullMeasurableSet_le hmeas aemeasurable_const) (hcad.mono fun ω hω ↦ ?_)
    obtain ⟨M, hM⟩ := hω.exists_norm_le_of_isCompact (isCompact_Icc (a := ⊥) (b := T))
    filter_upwards [eventually_ge_atTop M] with r hr
    refine iSup₂_le fun t ht ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hM t ⟨bot_le, ht⟩).trans hr)
  obtain ⟨K, hK, hK₀⟩ := ((hlim.eventually_le_const hε).and (eventually_ge_atTop 0)).exists
  refine ⟨K, hK₀, (measure_mono ?_).trans hK⟩
  rintro ω ⟨t, ht, hKt⟩ hle
  have := (le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖X t ω‖ₑ) t ht).trans hle
  rw [← ofReal_norm] at this
  exact hKt.not_ge ((ENNReal.ofReal_le_ofReal_iff hK₀).1 this)

variable [ConditionallyCompleteLinearOrderBot ι]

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

/-- **A stopping time before which a process is bounded by a level.** Let time be a second
countable, conditionally complete linear order with a least element and its order topology. For a
right-continuous filtration and a strongly adapted process `V` with right-continuous paths, there is
a stopping time `ρ` before which `‖V‖ ≤ a`, and which can only occur by a time `t` if `‖V‖` reaches
`a` by time `t`. The proof takes for `ρ` the infimum of the times at which `‖V‖` exceeds `a`, but
the statement does not identify `ρ`. -/
theorem StronglyAdapted.exists_isStoppingTime_norm_le_of_lt [SecondCountableTopology ι]
    [SeminormedAddGroup E] {V : ι → Ω → E} (hV : StronglyAdapted ℱ V)
    (hVc : ∀ ω, IsRightContinuous (V · ω)) (a : ℝ) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime ℱ ρ ∧
      (∀ ω (t : ι), ρ ω ≤ t → ∃ s ≤ t, a ≤ ‖V s ω‖) ∧ ∀ ω (t : ι), t < ρ ω → ‖V t ω‖ ≤ a := by
  have hVnc (ω : Ω) : IsRightContinuous fun t ↦ ‖V t ω‖ := fun t ↦ (hVc ω t).norm
  refine ⟨fun ω ↦ Function.hittingAfter (fun t ↦ ‖V t ω‖) (Ioi a) ⊥,
    Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
      (fun t ↦ (continuous_norm.comp_stronglyMeasurable (hV t)).measurable) hVnc isOpen_Ioi ⊥,
    fun ω t hω ↦ ?_, fun ω t ht ↦ not_lt.1 (Function.notMem_of_lt_hittingAfter bot_le ht)⟩
  obtain ⟨u, hu, -, hmem⟩ := (hVnc ω).exists_hittingAfter_eq_and_mem_closure
    (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
  rw [closure_Ioi] at hmem
  exact ⟨u, WithTop.coe_le_coe.1 (hu.symm.trans_le hω), hmem⟩

/-- **A stopping time up to which a process with bounded jumps is bounded.** Let `V` be a strongly
adapted process with right-continuous paths, for a right-continuous filtration indexed by a second
countable, conditionally complete linear order with a least element and its order topology. Suppose
that almost surely `‖V ⊥‖ ≤ a + c` and, at every time `s` of `(⊥, T]`, the path has a left value
`V' s ω` and a jump of norm at most `c`. Then there is a stopping time `ρ` before which `‖V‖ ≤ a`,
up to which (and up to time `T`) `‖V‖ ≤ a + c` almost surely, and which can only occur by time `T`
if `‖V‖` reaches `a` by time `T`. -/
theorem StronglyAdapted.exists_isStoppingTime_norm_le_add [SecondCountableTopology ι]
    [SeminormedAddGroup E] {V V' : ι → Ω → E} (hV : StronglyAdapted ℱ V)
    (hVc : ∀ ω, IsRightContinuous (V · ω)) {a c : ℝ} {T : ι}
    (hbot : ∀ᵐ ω ∂P, ‖V ⊥ ω‖ ≤ a + c)
    (hV' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, Tendsto (fun x : Iio s ↦ V x ω) atTop (𝓝 (V' s ω)))
    (hjump : ∀ᵐ ω ∂P, ∀ s ∈ Ioc ⊥ T, ‖V s ω - V' s ω‖ ≤ c) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime ℱ ρ ∧ (∀ ω, ρ ω ≤ T → ∃ t ≤ T, a ≤ ‖V t ω‖) ∧
      (∀ ω (t : ι), t < ρ ω → ‖V t ω‖ ≤ a) ∧
        ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ι) ≤ ρ ω → ‖V t ω‖ ≤ a + c := by
  obtain ⟨ρ, hρ, hreach, hlt⟩ := hV.exists_isStoppingTime_norm_le_of_lt hVc a
  refine ⟨ρ, hρ, fun ω hω ↦ hreach ω T hω, hlt, ?_⟩
  filter_upwards [hbot, hV', hjump] with ω hbot hV' hjump t htT ht
  rcases eq_bot_or_bot_lt t with rfl | hpos
  · exact hbot
  have : Nonempty (Iio t) := ⟨⟨⊥, hpos⟩⟩
  have hleft : ‖V' t ω‖ ≤ a := le_of_tendsto' (hV' t ⟨hpos, htT⟩).norm fun x ↦
    hlt ω x ((WithTop.coe_lt_coe.2 x.property).trans_le ht)
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hleft (hjump t ⟨hpos, htT⟩))

/-- **An integrable bound on the squared norm of a process with bounded jumps.** Let `W` be a
strongly adapted process with right-continuous paths, almost surely vanishing at `⊥`, for a finite
measure and a right-continuous filtration indexed by a second countable, conditionally complete
linear order with a least element and its order topology. Suppose that almost surely, at every time
`s` of `(⊥, T]`, the path has a left value `W' s ω` and the jump `W s ω - W' s ω` has norm at most
`c`. Let `p` be the measure of the event that `‖W‖` reaches `a` by time `T`. Then there are a
stopping time `ρ`, which occurs by time `T` on an event of measure at most `p`, and an integrable
random variable `g` of integral at most `a ^ 2 P(Ω) + (a + c) ^ 2 p`, such that almost surely
`‖W‖ ^ 2 ≤ g` up to `ρ` and up to time `T`. The reals `a` and `c` may be negative. -/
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

variable [MeasurableSpace ι] [SFinite P] [∀ t, (P.trim (ℱ.le t)).IsComplete] {c : ℕ → ℝ}

namespace IsStronglyProgressive

variable [FirstCountableTopology ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι]

/-- Let time be a first countable, conditionally complete linear order with a least element and its
order topology, standard Borel for a σ-algebra containing the open sets. For a right-continuous
filtration with complete trims of an s-finite measure `P`, the first times at which a real strongly
progressive process with almost surely càdlàg paths reaches the levels `c n`, nondecreasing and
tending to infinity, form a localizing sequence. -/
theorem isLocalizingSequence_leastGE {X : ι → Ω → ℝ} (hX : IsStronglyProgressive ℱ X)
    (hcad : ∀ᵐ ω ∂P, IsCadlag (X · ω)) (hcm : Monotone c) (hc : Tendsto c atTop atTop) :
    ProbabilityTheory.IsLocalizingSequence ℱ (fun n ↦ leastGE X (c n)) P where
  isStoppingTime n := hX.isStoppingTime_leastGE P (c n)
  tendsto_top := hcad.mono fun _ hω ↦ hω.tendsto_hittingAfter_Ici hc ⊥
  mono := ae_of_all _ fun ω _ _ hij ↦
    Function.hittingAfter_set_antitone (X · ω) ⊥ (Ici_subset_Ici.2 (hcm hij))

/-- Let time be a first countable, conditionally complete linear order with a least element and its
order topology, standard Borel for a σ-algebra containing the open sets. For a right-continuous
filtration with complete trims of an s-finite measure `P`, the first times at which the norm of a
strongly progressive process with almost surely càdlàg paths reaches the levels `c n`, nondecreasing
and tending to infinity, form a localizing sequence. -/
theorem isLocalizingSequence_leastGE_norm [SeminormedAddGroup E] {X : ι → Ω → E}
    (hX : IsStronglyProgressive ℱ X) (hcad : ∀ᵐ ω ∂P, IsCadlag (X · ω)) (hcm : Monotone c)
    (hc : Tendsto c atTop atTop) :
    ProbabilityTheory.IsLocalizingSequence ℱ (fun n ↦ leastGE (fun t ω ↦ ‖X t ω‖) (c n)) P :=
  isLocalizingSequence_leastGE (fun t ↦ continuous_norm.comp_stronglyMeasurable (hX t))
    (hcad.mono fun _ hω ↦ hω.continuous_comp continuous_norm) hcm hc

end IsStronglyProgressive

/-- Let time be a second countable, conditionally complete linear order with a least element and its
order topology, standard Borel for a σ-algebra containing the open sets. For a right-continuous
filtration with complete trims of an s-finite measure `P`, the first times at which a real strongly
adapted process with càdlàg paths reaches the levels `c n`, nondecreasing and tending to infinity,
form a localizing sequence. -/
theorem StronglyAdapted.isLocalizingSequence_leastGE [SecondCountableTopology ι]
    [OpensMeasurableSpace ι] [StandardBorelSpace ι]
    {X : ι → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hcad : ∀ ω, IsCadlag (X · ω)) (hcm : Monotone c)
    (hc : Tendsto c atTop atTop) :
    ProbabilityTheory.IsLocalizingSequence ℱ (fun n ↦ leastGE X (c n)) P :=
  (hX.isStronglyProgressive_of_isRightContinuous fun ω ↦
    (hcad ω).isRightContinuous).isLocalizingSequence_leastGE (ae_of_all _ hcad) hcm hc

end MeasureTheory
