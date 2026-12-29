/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.BrownianMotion.Vector.HausdorffDimension
import TauCeti.Topology.Order.IntermediateValue

/-!
# Record times of Brownian motion have Hausdorff dimension at least one half

A time `t ≤ T` is a record time of a path `f` if `f s ≤ f t` for every `s ≤ t`: the path is at
its running maximum at time `t`. For a real Brownian motion `B`, almost surely, simultaneously
for every horizon `T > 0`, the record times up to `T` form a set of Hausdorff dimension at least
`1 / 2`.

The record times carry the whole range of the running maximum. If a continuous path starts at
`0` and reaches a value `m > 0` before `T`, then every level `y ∈ [0, m]` is attained for the
first time at a record time, so the image of the record times contains `[0, m]`, a set of
Hausdorff dimension `1`. Almost every Brownian path is positive somewhere in every interval
`[0, T)` (`ProbabilityTheory.IsBrownianReal.hittingAfter_Ioi_zero_ae_eq_zero`), and it at most
doubles the Hausdorff dimension of every set of times
(`TauCeti.Probability.IsBrownian.ae_forall_dimH_image_le`, applied through
`TauCeti.Probability.isBrownian_real_iff`). Hence the record times have dimension at least
`1 / 2`.

The record times are the zero set of `M - B`, where `M` is the running maximum. Lévy's theorem,
which identifies `M - B` with `|B|` in law as processes, transfers this lower bound to the zero
set of Brownian motion (Bishop–Peres, Theorem 6.10.6). That transfer is not carried out here; the
dimension of the zero set is computed by another route in
`ProbabilityTheory.IsBrownianReal.ae_dimH_levelSet_zero_eq`.

## Main results

* `ProbabilityTheory.IsBrownianReal.ae_le_dimH_recordTimes`: almost surely, for every `T > 0`,
  `2⁻¹ ≤ dimH {t | t ≤ T ∧ ∀ s ≤ t, B s ω ≤ B t ω}`.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Lemma 6.10.3 (p. 184).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory.IsBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Record times of Brownian motion.** Almost surely, simultaneously for every horizon `T > 0`,
the record times `{t | t ≤ T ∧ ∀ s ≤ t, B s ω ≤ B t ω}` of a real Brownian motion have Hausdorff
dimension at least `1 / 2`. -/
theorem ae_le_dimH_recordTimes (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, 0 < T → 2⁻¹ ≤ dimH {t | t ≤ T ∧ ∀ s ≤ t, B s ω ≤ B t ω} := by
  filter_upwards [(TauCeti.Probability.isBrownian_real_iff.2 hB).ae_forall_dimH_image_le, hB.cont,
    hB.hittingAfter_Ioi_zero_ae_eq_zero, hB.eval_zero_ae_eq_zero] with ω hdim hc hhit h0 T hT
  set R := {t | t ≤ T ∧ ∀ s ≤ t, B s ω ≤ B t ω}
  -- The path is positive at some time `s < T`.
  obtain ⟨s, hs, hpos⟩ : ∃ s ∈ Ico 0 T, B s ω ∈ Ioi 0 :=
    Function.hittingAfter_lt_iff.1 (hhit.trans_lt (WithTop.coe_lt_coe.2 hT))
  -- Every level `y ∈ [0, B s]` is first attained at a record time.
  have hsub : Icc 0 (B s ω) ⊆ (B · ω) '' R := by
    intro y hy
    obtain ⟨t, ht, hty, hle⟩ := hc.continuousOn.neg.exists_first_eq_of_le_of_le (c := -y) hs.1
      (neg_le_neg (h0.le.trans hy.1)) (neg_le_neg hy.2)
    have hty : B t ω = y := by simpa using hty
    exact ⟨t, ⟨ht.2.trans hs.2.le, fun u hu ↦ by simpa [hty] using hle u ⟨bot_le, hu⟩⟩, hty⟩
  have hone : dimH (Icc 0 (B s ω)) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rwa [interior_Icc, nonempty_Ioo]),
      Module.finrank_self, Nat.cast_one]
  -- The image of `R` has dimension at least `1` and at most `2 * dimH R`.
  rw [ENNReal.inv_le_iff_le_mul (fun _ ↦ two_ne_zero) fun h ↦ absurd h ENNReal.ofNat_ne_top]
  exact (hone ▸ dimH_mono hsub).trans (hdim R)

end ProbabilityTheory.IsBrownianReal
