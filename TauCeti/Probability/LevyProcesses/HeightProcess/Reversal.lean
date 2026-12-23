/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.HeightProcess.Approximation
public import TauCeti.Probability.Process.SkorokhodSpace.ReversedSupremum
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Height occupation under time reversal

The height approximation at `t` is exactly the normalized occupation of the strip of
width `ε` below the running supremum of the path reversed at `t`. This pathwise identity
connects the occupation definition of height to local time at the supremum. The only
jump restriction is at `t` itself. Interior jumps affect a countable set of times.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281 (2002), Definition 1.2.1 and (1.8), pp. 25–26.
-/

public section

open Function MeasureTheory Set
open scoped NNReal

namespace TauCeti

open Cadlag

/-- If there is no downward jump at `t`, the height approximation is the normalized time
spent within `ε` of the running supremum by the path reversed at `t`. -/
theorem heightApprox_eq_volume_reverseAt {x : Cadlag ℝ} {t : ℝ≥0}
    (ht : leftLim x t ≤ x t) (ε : ℝ) :
    heightApprox ε x t = (volume {u : ℝ | u ∈ Icc 0 (t : ℝ) ∧
      (reverseAt t x).runningSup u.toNNReal - reverseAt t x u.toNNReal < ε}).toReal / ε := by
  rw [heightApprox_def]
  congr 2
  have hreflect := (volume.measurePreserving_sub_left (t : ℝ)).measure_preimage_emb
    (Homeomorph.subLeft (t : ℝ)).measurableEmbedding
  conv_rhs => rw [← hreflect]
  apply measure_congr
  have hnull := (x.countable_setOf_not_continuousAt.image (fun r : ℝ≥0 ↦ (r : ℝ))).ae_notMem
    (μ := volume)
  filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (t : ℝ), hnull] with s hs ht' hx
  simp only [mem_preimage, mem_ofPred_eq, mem_Icc]
  have hi : (0 ≤ (t : ℝ) - s ∧ (t : ℝ) - s ≤ t) ↔ 0 ≤ s ∧ s ≤ t := by
    rw [sub_nonneg, sub_le_self_iff, and_comm]
  rw [hi, and_congr_right_iff]
  rintro ⟨hs₀, hst⟩
  have hc : ContinuousAt x s.toNNReal := by
    by_contra hn
    exact hx ⟨s.toNNReal, hn, Real.coe_toNNReal _ hs₀⟩
  have hp : 0 < s.toNNReal := Real.toNNReal_pos.2 (hs₀.lt_of_ne hs.symm)
  have hlt : s.toNNReal < t := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs₀]
    exact hst.lt_of_ne ht'
  have he : ((t : ℝ) - s).toNNReal = t - s.toNNReal := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (sub_nonneg.2 hst), NNReal.coe_sub hlt.le,
      Real.coe_toNNReal _ hs₀]
  rw [he, runningSup_reverseAt_sub_reverseAt ht hp hlt,
    hc.continuousWithinAt.leftLim_eq,
    max_eq_left (sub_nonneg.2 (x.pathInf_le le_rfl hlt.le)), sub_lt_iff_lt_add']

end TauCeti
