/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.HeightProcess.Approximation
public import TauCeti.Probability.LevyProcesses.Reversal
public import TauCeti.Probability.LevyProcesses.SupremumLocalTime.Approximation
public import TauCeti.Probability.Process.SkorokhodSpace.ReversedSupremum
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Height occupation under time reversal

The occupation approximation of the height process at `t`, `TauCeti.heightApprox ε x t`, is the
occupation approximation of the local time at the supremum, `TauCeti.supApprox ε (reverseAt t x) t`,
of the path reversed at `t` (`TauCeti.heightApprox_eq_supApprox_reverseAt`): the times `s ≤ t` at
which `x` is within `ε` of its future infimum `inf_{[s,t]} x` are, read backwards from `t`, the
times at which the reversed path is within `ε` of its running supremum. This pathwise identity
connects the occupation definition of the height to the local time at the supremum. The only
jump restriction is at `t` itself; interior jumps affect a countable set of times.

For a random càdlàg path which is a Lévy process in law, there is almost surely no jump at the
fixed time `t`, so the identity holds almost surely, for every `ε` at once
(`TauCeti.IsLevyProcessInLaw.ae_heightApprox_eq_supApprox_reverseAt`). Since the reversed path has
the law of the path stopped at `t` (`TauCeti.IsLevyProcessInLaw.map_reverseAt`), and
`supApprox ε · t` reads the path on `[0, t]` only, the height approximation at `t` has the law of
the approximation of the local time at the supremum at `t`
(`TauCeti.IsLevyProcessInLaw.identDistrib_heightApprox_supApprox`): for each `ε`, the two
occupation approximations at `t` have the same law.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281 (2002), Definition 1.2.1 and (1.8), pp. 25–26.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti

open Cadlag

/-- If there is no downward jump at `t`, the height approximation at `t` is the occupation
approximation of the local time at the supremum of the path reversed at `t`. -/
theorem heightApprox_eq_supApprox_reverseAt {x : Cadlag ℝ} {t : ℝ≥0}
    (ht : leftLim x t ≤ x t) (ε : ℝ) :
    heightApprox ε x t = supApprox ε (reverseAt t x) t := by
  rw [heightApprox_def, supApprox_def, occupationApprox_def, occupationApprox_def]
  congr 2
  have hreflect := (volume.measurePreserving_sub_left (t : ℝ)).measure_preimage_emb
    (Homeomorph.subLeft (t : ℝ)).measurableEmbedding
  conv_rhs => rw [← hreflect]
  apply measure_congr
  filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (t : ℝ),
    x.ae_continuousAt_toNNReal] with s hs ht' hc
  simp only [mem_preimage, mem_ofPred_eq]
  rw [Set.sub_mem_Icc_zero_iff_right, and_congr_right_iff]
  rintro ⟨hs₀, hst⟩
  have hp : 0 < s.toNNReal := Real.toNNReal_pos.2 (hs₀.lt_of_ne hs.symm)
  have hlt : s.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hs₀).2 (hst.lt_of_ne ht')
  have he : ((t : ℝ) - s).toNNReal = t - s.toNNReal := by
    rw [NNReal.sub_def, Real.coe_toNNReal _ hs₀]
  rw [he, runningSup_reverseAt_sub_reverseAt ht hp hlt,
    hc.continuousWithinAt.leftLim_eq,
    max_eq_left (sub_nonneg.2 (x.pathInf_le le_rfl hlt.le))]

namespace IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Cadlag ℝ}

/-- For a random càdlàg path which is a Lévy process in law, almost surely the height
approximation at a fixed time `t` is, for every `ε`, the occupation approximation of the local
time at the supremum of the path reversed at `t`. -/
theorem ae_heightApprox_eq_supApprox_reverseAt (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P)
    (t : ℝ≥0) : ∀ᵐ ω ∂P, ∀ ε, heightApprox ε (X ω) t = supApprox ε (reverseAt t (X ω)) t := by
  filter_upwards [hX.ae_leftLim_eq t] with ω hω ε
  exact heightApprox_eq_supApprox_reverseAt hω.le ε

/-- For a random càdlàg path which is a Lévy process in law, the height approximation at a fixed
time `t` has the law of the occupation approximation of the local time at the supremum at `t`. -/
theorem identDistrib_heightApprox_supApprox (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P)
    (ε : ℝ) (t : ℝ≥0) :
    IdentDistrib (fun ω ↦ heightApprox ε (X ω) t) (fun ω ↦ supApprox ε (X ω) t) P P := by
  have hXm : Measurable X := measurable_iff_eval.2 hX.measurable
  -- The reversed path has the law of the stopped path, which `supApprox ε · t` cannot tell
  -- from the path itself.
  have hpath : IdentDistrib (fun ω ↦ reverseAt t (X ω)) (fun ω ↦ stop t (X ω)) P P :=
    ⟨((measurable_reverseAt t).comp hXm).aemeasurable,
      ((measurable_stop t).comp hXm).aemeasurable, hX.map_reverseAt t⟩
  have hsup := hpath.comp (measurable_supApprox ε t)
  simp only [comp_def, supApprox_stop] at hsup
  refine (IdentDistrib.of_ae_eq ((measurable_heightApprox ε t).comp hXm).aemeasurable ?_).trans
    hsup
  filter_upwards [hX.ae_heightApprox_eq_supApprox_reverseAt t] with ω hω using hω ε

end IsLevyProcessInLaw

end TauCeti
