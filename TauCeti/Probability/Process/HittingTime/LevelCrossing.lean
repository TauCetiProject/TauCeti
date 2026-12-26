/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.HittingTime.Progressive
import TauCeti.Probability.Process.HittingTime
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
the jumps is assumed: the value at `ρ` may exceed `K`.

## Main statements

* `MeasureTheory.IsStronglyProgressive.isLocalizingSequence_leastGE`: level crossings of a real
  strongly progressive process with almost surely càdlàg paths form a localizing sequence.
* `MeasureTheory.IsStronglyProgressive.isLocalizingSequence_leastGE_norm`: the same for the norm of
  a process.
* `MeasureTheory.biSup_eNorm_stoppedProcess_leastGE_le`: the bound on the supremum of the process
  stopped when its norm reaches a level.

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
open scoped ENNReal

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
