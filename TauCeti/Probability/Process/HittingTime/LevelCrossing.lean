/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.HittingTime.Progressive
import TauCeti.MeasureTheory.Integral.Bochner.ExceptionalSet
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.Stopping

/-!
# Localization of locally bounded processes at level crossings

Let `(c n)` be a nondecreasing sequence of levels tending to infinity, and let `ρ n` be the infimum
of the times at which a process is at least `c n` (`⊤` if there are none). The infimum need not be
attained. For a right-continuous filtration with complete trims of an s-finite measure, the `ρ n`
form a localizing sequence if the process is strongly progressive and almost every path is bounded
above on every interval `[⊥, t]`. They tend to `⊤` because of this bound
(`Function.tendsto_hittingAfter_Ici`), and they are stopping times by the debut theorem. When time
has a last element, whole paths are bounded above, and the `ρ n` are eventually equal to `⊤`. The
values may be in any preorder without top elements, with a pseudometrizable topology for which the
rays `[a, ∞)` are closed, for instance `ℝ` or `ℕ`. A real càdlàg path is bounded on every compact
interval of time, and an adapted process all of whose paths are càdlàg is strongly progressive when
time is second countable, so the result applies to it.

Applied to the norm of a process, this localizes a strongly progressive process with almost surely
locally bounded paths in a seminormed group so that every stage is bounded strictly before the time
at which it is stopped. For an arbitrary process, let `ρ` be the infimum of the times at which its
norm is at least `K`. Up to time `t`, the process stopped at `ρ` is bounded in norm by `max K 0`,
plus the norm of its value at `ρ` if `ρ ≤ t`
(`MeasureTheory.biSup_eNorm_stoppedProcess_leastGE_le`). No bound on the jumps is assumed: the value
at `ρ` may exceed `K`.

When the jumps of an adapted right-continuous process are bounded by `c`, its norm is at most
`a + c` up to and including the first time at which it exceeds `a`
(`MeasureTheory.StronglyAdapted.exists_isStoppingTime_norm_le_add`). That time is a stopping time
for every right-continuous filtration, which need not be complete.

## Main statements

* `MeasureTheory.IsStronglyProgressive.isLocalizingSequence_leastGE`: level crossings of a strongly
  progressive process whose paths are almost surely bounded above on every interval `[⊥, t]` form a
  localizing sequence.
* `MeasureTheory.IsStronglyProgressive.isLocalizingSequence_leastGE_norm`: the same for the norm of
  a process.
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

variable [MeasurableSpace ι] [SFinite P] [∀ t, (P.trim (ℱ.le t)).IsComplete]

namespace IsStronglyProgressive

variable [FirstCountableTopology ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι]

/-- For a right-continuous filtration with complete trims of an s-finite measure `P`, let `X` be a
strongly progressive process whose paths are almost surely bounded above on every interval `[⊥, t]`,
for instance a real process with almost surely càdlàg paths. For levels `c n`, nondecreasing and
tending to infinity, the infima of the times at which `X` is at least `c n` (`⊤` if there are none)
form a localizing sequence. The infima need not be attained. -/
theorem isLocalizingSequence_leastGE {β : Type*} [Preorder β] [NoTopOrder β] [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [ClosedIciTopology β] {X : ι → Ω → β} {c : ℕ → β}
    (hX : IsStronglyProgressive ℱ X) (hb : ∀ᵐ ω ∂P, ∀ t, BddAbove ((X · ω) '' Icc ⊥ t))
    (hcm : Monotone c) (hc : Tendsto c atTop atTop) :
    ProbabilityTheory.IsLocalizingSequence ℱ (fun n ↦ leastGE X (c n)) P where
  isStoppingTime n := hX.isStoppingTime_leastGE P (c n)
  tendsto_top := hb.mono fun _ hω ↦ Function.tendsto_hittingAfter_Ici hω hc
  mono := ae_of_all _ fun ω _ _ hij ↦
    Function.hittingAfter_set_antitone (X · ω) ⊥ (Ici_subset_Ici.2 (hcm hij))

/-- For a right-continuous filtration with complete trims of an s-finite measure `P`, let `X` be a
strongly progressive process whose paths are almost surely bounded on every interval `[⊥, t]`, for
instance almost surely càdlàg. For levels `c n`, nondecreasing and tending to infinity, the infima
of the times at which the norm of `X` is at least `c n` (`⊤` if there are none) form a localizing
sequence. The infima need not be attained. -/
theorem isLocalizingSequence_leastGE_norm [SeminormedAddGroup E] {X : ι → Ω → E} {c : ℕ → ℝ}
    (hX : IsStronglyProgressive ℱ X) (hb : ∀ᵐ ω ∂P, ∀ t, BddAbove ((fun s ↦ ‖X s ω‖) '' Icc ⊥ t))
    (hcm : Monotone c) (hc : Tendsto c atTop atTop) :
    ProbabilityTheory.IsLocalizingSequence ℱ (fun n ↦ leastGE (fun t ω ↦ ‖X t ω‖) (c n)) P :=
  isLocalizingSequence_leastGE (fun t ↦ continuous_norm.comp_stronglyMeasurable (hX t)) hb hcm hc

end IsStronglyProgressive

/-- For a right-continuous filtration with complete trims of an s-finite measure `P`, the first
times at which a real adapted process with càdlàg paths reaches the levels `c n`, nondecreasing
and tending to infinity, form a localizing sequence. -/
theorem StronglyAdapted.isLocalizingSequence_leastGE [SecondCountableTopology ι]
    [OpensMeasurableSpace ι] [StandardBorelSpace ι]
    {X : ι → Ω → ℝ} {c : ℕ → ℝ} (hX : StronglyAdapted ℱ X) (hcad : ∀ ω, IsCadlag (X · ω))
    (hcm : Monotone c) (hc : Tendsto c atTop atTop) :
    ProbabilityTheory.IsLocalizingSequence ℱ (fun n ↦ leastGE X (c n)) P :=
  (hX.isStronglyProgressive_of_isRightContinuous fun ω ↦
    (hcad ω).isRightContinuous).isLocalizingSequence_leastGE (ae_of_all _ fun ω _ ↦
    (isBounded_image_of_isCadlag_of_isCompact (hcad ω) isCompact_Icc).bddAbove) hcm hc

end MeasureTheory
