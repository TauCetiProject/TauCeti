/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Comparing radial integrals through the measures of balls

Let `μ` and `ν` be measures on a pseudometric space, `x` a point and `s` a real number with
`ν (B_t(x)) ≤ μ (B_t(x))` for every radius `0 < t < s`. Then the comparison passes to every
radial profile `y ↦ ψ (dist y x)` that is non-increasing, lower semicontinuous and vanishes from
`s` on: `∫ ψ (dist y x) dν ≤ ∫ ψ (dist y x) dμ`
(`TauCeti.lintegral_ofReal_comp_dist_le_of_measure_ball_le`).

The proof is the layer-cake formula: every superlevel set `{y | c < ψ (dist y x)}`, `c > 0`, is an
open ball `B_a(x)` with `a ≤ s`, and the comparison extends from the balls of radius `t < s` to
those of radius `a ≤ s` by continuity from below.

This is how a bound `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` on the first variation of a varifold, assumed
only for balls about `x`, controls the first variation of the smooth radial cut-off fields of the
monotonicity formula.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §17 and §40.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace TauCeti

/-- **Comparison of radial integrals through balls.** If `ν (B_t(x)) ≤ μ (B_t(x))` for every
`0 < t < s`, then `∫ ψ (dist y x) dν ≤ ∫ ψ (dist y x) dμ` for every non-increasing lower
semicontinuous profile `ψ` vanishing on `[s, ∞)`. -/
theorem lintegral_ofReal_comp_dist_le_of_measure_ball_le {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ ν : Measure α} {x : α} {s : ℝ} {ψ : ℝ → ℝ}
    (hψ : LowerSemicontinuous ψ) (hψa : Antitone ψ) (hψs : ∀ t, s ≤ t → ψ t = 0)
    (h : ∀ t ∈ Ioo 0 s, ν (ball x t) ≤ μ (ball x t)) :
    ∫⁻ y, ENNReal.ofReal (ψ (dist y x)) ∂ν ≤ ∫⁻ y, ENNReal.ofReal (ψ (dist y x)) ∂μ := by
  have hψ0 (t : ℝ) : 0 ≤ ψ t := (hψs _ (le_max_right t s)).symm.le.trans (hψa (le_max_left t s))
  -- The comparison extends to the balls of radius `a ≤ s` by continuity from below.
  have hball {a : ℝ} (ha : a ≤ s) : ν (ball x a) ≤ μ (ball x a) := by
    have hpos (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    have hU : ball x a = ⋃ n : ℕ, ball x (a - 1 / (n + 1)) := by
      ext y
      simp only [mem_iUnion, mem_ball]
      refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ by linarith [hpos n]⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      exact ⟨n, by linarith⟩
    have hmono : Monotone fun n : ℕ ↦ ball x (a - 1 / (n + 1)) := fun m n hmn ↦
      ball_subset_ball (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
    rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
    refine iSup_mono fun n ↦ ?_
    rcases le_or_gt (a - 1 / (n + 1)) 0 with hn | hn
    · rw [ball_eq_empty.2 hn, measure_empty, measure_empty]
    · exact h _ ⟨hn, by linarith [hpos n]⟩
  -- Every superlevel set `{y | c < ψ (dist y x)}`, `c > 0`, is a ball of radius at most `s`.
  have hlevel {c : ℝ} (hc : 0 < c) : ∃ a ≤ s, {y | c < ψ (dist y x)} = ball x a := by
    have hTs (t : ℝ) (ht : c < ψ t) : t < s := by
      by_contra h'
      rw [hψs t (not_lt.1 h')] at ht
      exact hc.not_gt ht
    rcases {t | c < ψ t}.eq_empty_or_nonempty with hT | hT
    · refine ⟨min 0 s, min_le_right _ _, ?_⟩
      rw [ball_eq_empty.2 (min_le_left _ _)]
      exact eq_empty_iff_forall_notMem.2 fun y hy ↦ hT.subset hy
    have hbdd : BddAbove {t | c < ψ t} := ⟨s, fun t ht ↦ (hTs t ht).le⟩
    refine ⟨sSup {t | c < ψ t}, csSup_le hT fun t ht ↦ (hTs t ht).le, ?_⟩
    ext y
    simp only [mem_ofPred_eq, mem_ball]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨u, hu, hIco⟩ := exists_Ico_subset_of_mem_nhds
        ((hψ.isOpen_preimage c).mem_nhds hy) ⟨_, lt_add_one (dist y x)⟩
      have hm : (dist y x + u) / 2 ∈ {t | c < ψ t} := hIco ⟨by linarith, by linarith⟩
      exact (by linarith : dist y x < (dist y x + u) / 2).trans_le (le_csSup hbdd hm)
    · obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hT hy
      exact ht.trans_le (hψa hlt.le)
  have hmeas : Measurable fun y ↦ ψ (dist y x) :=
    hψ.measurable.comp (continuous_id.dist continuous_const).measurable
  rw [lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun y ↦ hψ0 _) hmeas.aemeasurable,
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun y ↦ hψ0 _) hmeas.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun c hc ↦ ?_
  obtain ⟨a, has, ha⟩ := hlevel hc
  rw [ha]
  exact hball has

end TauCeti
