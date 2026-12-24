/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.Probability.Process.HittingTime.Progressive
public import TauCeti.Probability.Process.StopIndicator
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.Progressive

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
the jumps is assumed: the value at `ρ` may exceed `K`. For a càdlàg path whose jumps are at most `c`
in norm, that value is at most `K + c`, and so the process `1_{σ > ⊥} X^σ` is bounded by `K + c` at
all times for every random time `σ ≤ ρ`
(`MeasureTheory.norm_stopIndicator_le_add_of_le_leastGE`). Here the jump at a time `t` with an
immediate predecessor `s` is the increment from `s` to `t`, and at the other times it is the
difference with the left limit.

## Main statements

* `MeasureTheory.IsStronglyProgressive.isLocalizingSequence_leastGE`: level crossings of a real
  strongly progressive process with almost surely càdlàg paths form a localizing sequence.
* `MeasureTheory.IsStronglyProgressive.isLocalizingSequence_leastGE_norm`: the same for the norm of
  a process.
* `MeasureTheory.biSup_eNorm_stoppedProcess_leastGE_le`: the bound on the supremum of the process
  stopped when its norm reaches a level.
* `MeasureTheory.norm_stopIndicator_le_add_of_le_leastGE`: the bound on a càdlàg process with
  bounded jumps, stopped before or when its norm reaches a level.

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

/-- If a càdlàg function is bounded in norm by `K` strictly before `t`, and its jump at `t` is at
most `c` in norm, then its value at `t` is bounded by `K + c`. The jump at `t` is the increment from
the immediate predecessor of `t` if there is one, and the difference with the left limit
otherwise. -/
theorem IsCadlag.norm_le_add_of_forall_lt {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SeminormedAddCommGroup E] {f : ι → E} (hf : IsCadlag f) {t : ι} {K c : ℝ}
    (ht : ¬IsBot t) (hK : ∀ s < t, ‖f s‖ ≤ K) (hcov : ∀ s, s ⋖ t → ‖f t - f s‖ ≤ c)
    (hlim : ‖f t - Function.leftLim f t‖ ≤ c) : ‖f t‖ ≤ K + c := by
  by_cases h : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h
    exact norm_le_norm_add_norm_sub' (f t) (f s) |>.trans (add_le_add (hK s hs.lt) (hcov s hs))
  · have : (𝓝[<] t).NeBot := ⟨fun h' ↦ (nhdsLT_eq_bot_iff.1 h').elim ht h⟩
    have hle : ‖Function.leftLim f t‖ ≤ K :=
      le_of_tendsto (hf.tendsto_nhdsLT_leftLim t).norm (eventually_mem_nhdsWithin.mono hK)
    exact norm_le_norm_add_norm_sub' (f t) _ |>.trans (add_le_add hle hlim)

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

/-- Up to a random time `τ`, the norm of a process stopped at `τ` reaches a level when the norm of
the process does: the infima of the times at which they are at least `K` agree when cut at `τ`. -/
theorem min_leastGE_norm_stopIndicator [SeminormedAddGroup E] (τ : Ω → WithTop ι) (X : ι → Ω → E)
    (K : ℝ) (ω : Ω) :
    min (τ ω) (leastGE (fun t ω ↦ ‖stopIndicator τ X t ω‖) K ω) =
      min (τ ω) (leastGE (fun t ω ↦ ‖X t ω‖) K ω) :=
  Function.min_hittingAfter_congr fun t _ ht ↦ by simp only [stopIndicator_apply_of_lt ht]

/-- Let `X` have a càdlàg path at `ω` whose jumps are at most `c` in norm, and let `σ` be a random
time not after the infimum of the times at which the norm of `X` is at least `K ≥ 0`. Then
`1_{σ > ⊥} X^σ` is bounded in norm by `K + c` at all times. -/
theorem norm_stopIndicator_le_add_of_le_leastGE [TopologicalSpace ι] [OrderTopology ι]
    [SeminormedAddCommGroup E] {X : ι → Ω → E} {σ : Ω → WithTop ι} {K c : ℝ} {ω : Ω} (hK : 0 ≤ K)
    (hX : IsCadlag (X · ω)) (hcov : ∀ s t, s ⋖ t → ‖X t ω - X s ω‖ ≤ c)
    (hlim : ∀ t, ‖X t ω - Function.leftLim (X · ω) t‖ ≤ c)
    (hσ : σ ω ≤ leastGE (fun t ω ↦ ‖X t ω‖) K ω) (t : ι) :
    ‖stopIndicator σ X t ω‖ ≤ K + c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hlim ⊥)
  have hlt (s : ι) (hs : (s : WithTop ι) < σ ω) : ‖X s ω‖ ≤ K :=
    (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le (hs.trans_le hσ))).le
  rcases eq_bot_or_bot_lt (σ ω) with h | h
  · simpa [stopIndicator_apply_of_eq_bot h] using add_nonneg hK hc
  rcases lt_or_ge (t : WithTop ι) (σ ω) with ht | ht
  · rw [stopIndicator_apply_of_lt ht]
    exact (hlt t ht).trans (le_add_of_nonneg_right hc)
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ht.trans_lt (WithTop.coe_lt_top t)).ne
    rw [← hu] at h
    rw [stopIndicator_apply_eq_of_le hu.ge (WithTop.coe_le_coe.1 (hu.trans_le ht)),
      stopIndicator_apply_of_le (hu ▸ h) hu.le]
    exact hX.norm_le_add_of_forall_lt (fun hb ↦ (WithTop.coe_lt_coe.1 h).not_ge (hb ⊥))
      (fun s hs ↦ hlt s (hu ▸ WithTop.coe_lt_coe.2 hs)) (fun s ↦ hcov s u) (hlim u)

variable [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ι mΩ} {P : Measure Ω} [SFinite P] [ℱ.IsRightContinuous]
  [∀ t, (P.trim (ℱ.le t)).IsComplete] {c : ℕ → ℝ}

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
