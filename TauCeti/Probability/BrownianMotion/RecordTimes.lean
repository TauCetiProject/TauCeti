/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import TauCeti.Probability.BrownianMotion.Drawdown
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.BrownianMotion.Vector.HausdorffDimension
import TauCeti.Probability.Distributions.Gaussian.Cauchy
import TauCeti.Topology.Order.IntermediateValue

/-!
# Record times of Brownian motion

A time `t` is a record time of a path `f` if `f s ≤ f t` for every `s ≤ t`: the path is at its
running maximum at time `t`. This file bounds the Hausdorff dimension of the record times of a real
Brownian motion `B` from below, and computes the probability of a record time in a window.

*Dimension.* Almost surely, simultaneously for every horizon `T > 0`, the record times up to `T`
form a set of Hausdorff dimension at least `1 / 2`. The record times carry the whole range of the
running maximum. If a continuous path starts at `0` and reaches a value `m > 0` before `T`, then
every level `y ∈ [0, m]` is attained for the first time at a record time, so the image of the record
times contains `[0, m]`, a set of Hausdorff dimension `1`. Almost every Brownian path is positive
somewhere in every interval `[0, T)`
(`ProbabilityTheory.IsBrownianReal.hittingAfter_Ioi_zero_ae_eq_zero`), and it at most doubles the
Hausdorff dimension of every set of times
(`TauCeti.Probability.IsBrownian.ae_forall_dimH_image_le`, applied through
`TauCeti.Probability.isBrownian_real_iff`). Hence the record times have dimension at least
`1 / 2`.

*Windows.* The window `[0, T]` cannot be replaced by a window `[a, a + ε]` with `a > 0`, which
contains no record time with positive probability. There is a record time in `[a, a + ε]` exactly
when the drawdown `sup_{[0,a]} B - B a` is at most the maximal increase of the path over the window.
These two variables are independent, with the laws of `|B a|`
(`ProbabilityTheory.IsBrownianReal.hasLaw_iSup_Iic_sub_eval_map_abs`) and `|B ε|`, so the
probability is `(2 / π) arctan √(ε / a)`.

The record times are the zero set of `M - B`, where `M` is the running maximum. Lévy's theorem,
which identifies `M - B` with `|B|` in law as processes, explains why the last probability is also
that of a zero of `B` in the window. It also transfers the lower bound on the dimension to the zero
set of Brownian motion (Bishop–Peres, Theorem 6.10.6); that transfer is not carried out here.

## Main results

* `ProbabilityTheory.IsBrownianReal.ae_le_dimH_recordTimes`: almost surely, for every `T > 0`,
  `2⁻¹ ≤ dimH {t | t ≤ T ∧ ∀ s ≤ t, B s ω ≤ B t ω}`.
* `ProbabilityTheory.IsBrownianReal.measure_exists_mem_Icc_recordTime_eq`: for `a ≠ 0`, the
  probability of a record time in `[a, a + ε]` is `(2 / π) arctan √(ε / a)`.
* `ProbabilityTheory.IsBrownianReal.measure_forall_mem_Icc_exists_lt_pos`: for `a ≠ 0`, the window
  `[a, a + ε]` contains no record time with positive probability.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Lemma 6.10.3 (p. 184).
-/

public section

open MeasureTheory Real Set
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

/-- The drawdown at time `a` is independent of the maximal increase of the path over the window
`[a, a + ε]`: the first is a function of the path up to time `a`, the second of the increments after
it. -/
private theorem indepFun_iSup_Iic_sub_eval (hB : IsBrownianReal B P) (a ε : ℝ≥0) :
    IndepFun (fun ω ↦ (⨆ s : Iic a, B s ω) - B a ω)
      (fun ω ↦ ⨆ u : Iic ε, (B (a + u) ω - B a ω)) P := by
  -- For continuous paths, both suprema may be taken over countable dense sets of times.
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense (Iic a)
  obtain ⟨S', hS', hSd'⟩ := TopologicalSpace.exists_countable_dense (Iic ε)
  have := hS.to_subtype
  have := hS'.to_subtype
  have h := (hB.indepFun_shift a).symm.comp
    (φ := fun x : Iic a → ℝ ↦ (⨆ s : S, x s) - x ⟨a, le_rfl⟩)
    (ψ := fun y : ℝ≥0 → ℝ ↦ ⨆ u : S', y u)
    (.sub (.iSup fun s ↦ measurable_pi_apply (s : Iic a)) (measurable_pi_apply _))
    (.iSup fun u ↦ measurable_pi_apply ((u : Iic ε) : ℝ≥0))
  refine h.congr ?_ ?_
  · filter_upwards [hB.cont] with ω hc
    exact congrArg (· - B a ω) (hSd.ciSup' (hc.comp continuous_subtypeVal))
  · filter_upwards [hB.cont] with ω hc
    exact hSd'.ciSup' (f := fun u : Iic ε ↦ B (a + u) ω - B a ω) (by fun_prop)

/-- A continuous path has a record time in `[a, a + ε]` if and only if its drawdown at time `a` is
at most its maximal increase over that window. -/
private theorem exists_mem_Icc_recordTime_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (a ε : ℝ≥0) :
    (∃ t ∈ Icc a (a + ε), ∀ s ≤ t, f s ≤ f t) ↔
      (⨆ s : Iic a, f s) - f a ≤ ⨆ u : Iic ε, (f (a + u) - f a) := by
  have : Nonempty (Iic a) := ⟨⟨a, le_rfl⟩⟩
  have (b : ℝ≥0) : CompactSpace (Iic b) :=
    isCompact_iff_compactSpace.mp (Icc_bot (a := b) ▸ isCompact_Icc)
  have hbdd : BddAbove (range fun u : Iic ε ↦ f (a + u) - f a) :=
    (isCompact_range (by fun_prop)).bddAbove
  constructor
  · rintro ⟨t, ht, hrec⟩
    have hle : ⨆ s : Iic a, f s ≤ f t :=
      ciSup_le fun s ↦ hrec s ((mem_Iic.1 s.property).trans ht.1)
    refine (sub_le_sub_right hle _).trans ?_
    simpa [add_tsub_cancel_of_le ht.1] using
      le_ciSup hbdd ⟨t - a, tsub_le_iff_left.2 ht.2⟩
  · intro h
    -- A time at which the path is maximal over the window is a record time.
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (le_self_add : a ≤ a + ε)) hf.continuousOn
    have hle : ⨆ u : Iic ε, (f (a + u) - f a) ≤ f t - f a :=
      have : Nonempty (Iic ε) := ⟨⟨ε, le_rfl⟩⟩
      ciSup_le fun u ↦ sub_le_sub_right
        (hmax ⟨le_self_add, by gcongr; exact u.property⟩) _
    refine ⟨t, ht, fun s hs ↦ ?_⟩
    rcases le_total s a with hsa | has
    · have := le_ciSup (isCompact_range (hf.comp continuous_subtypeVal)).bddAbove (⟨s, hsa⟩ : Iic a)
      exact this.trans (sub_le_sub_iff_right _ |>.1 (h.trans hle))
    · exact hmax ⟨has, hs.trans ht.2⟩

/-- **Record times of Brownian motion in a window.** For `a ≠ 0`, a real Brownian motion has a
record time in `[a, a + ε]`, that is, a time `t` with `B s ω ≤ B t ω` for every `s ≤ t`, with
probability `(2 / π) arctan √(ε / a)`. This is also the probability of a zero in the same window
(`ProbabilityTheory.IsBrownianReal.measure_exists_mem_Icc_eq_zero_eq`). -/
theorem measure_exists_mem_Icc_recordTime_eq (hB : IsBrownianReal B P) {a : ℝ≥0} (ha : a ≠ 0)
    (ε : ℝ≥0) :
    P {ω | ∃ t ∈ Icc a (a + ε), ∀ s ≤ t, B s ω ≤ B t ω} =
      ENNReal.ofReal (2 / π * arctan √(ε / a)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hD := hB.hasLaw_iSup_Iic_sub_eval_map_abs a
  have hN := (hB.shift a).hasLaw_iSup_Iic_map_abs ε
  have hT : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  calc P {ω | ∃ t ∈ Icc a (a + ε), ∀ s ≤ t, B s ω ≤ B t ω}
      = P ((fun ω ↦ ((⨆ s : Iic a, B s ω) - B a ω, ⨆ u : Iic ε, (B (a + u) ω - B a ω))) ⁻¹'
          {p | p.1 ≤ p.2}) :=
        measure_congr (hB.cont.mono fun ω hc ↦ exists_mem_Icc_recordTime_iff hc a ε)
    _ = ((gaussianReal 0 a).prod (gaussianReal 0 ε)) {p | |p.1| ≤ |p.2|} := by
        rw [← Measure.map_apply_of_aemeasurable (hD.aemeasurable.prodMk hN.aemeasurable) hT,
          (hB.indepFun_iSup_Iic_sub_eval a ε).map_prod_eq_prod_map_map hD.aemeasurable
            hN.aemeasurable, hD.map_eq, hN.map_eq,
          Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Measure.map_apply (by fun_prop) hT, preimage_ofPred_eq]
        simp only [Prod.map_fst, Prod.map_snd]
    _ = ENNReal.ofReal (2 / π * arctan √(ε / a)) :=
        TauCeti.Probability.prod_gaussianReal_abs_le_abs ha ε

/-- **Windows without record times.** For `a ≠ 0`, a real Brownian motion has with positive
probability no record time in the window `[a, a + ε]`: at every time `t` of the window it is
strictly below an earlier value. So the bound `ae_le_dimH_recordTimes`, for windows starting at time
`0`, does not hold almost surely for a window starting later. -/
theorem measure_forall_mem_Icc_exists_lt_pos (hB : IsBrownianReal B P) {a : ℝ≥0} (ha : a ≠ 0)
    (ε : ℝ≥0) :
    0 < P {ω | ∀ t ∈ Icc a (a + ε), ∃ s ≤ t, B t ω < B s ω} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine pos_iff_ne_zero.2 fun h ↦ ?_
  have hae : ∀ᵐ ω ∂P, ∃ t ∈ Icc a (a + ε), ∀ s ≤ t, B s ω ≤ B t ω := by
    refine ae_iff.2 ((congrArg P ?_).trans h)
    ext ω
    simp
  have h1 : P {ω | ∃ t ∈ Icc a (a + ε), ∀ s ≤ t, B s ω ≤ B t ω} = 1 :=
    (measure_congr (Filter.eventuallyEqSet_univ.2 hae)).trans measure_univ
  have hlt : 2 / π * arctan √(ε / a) < 1 := by
    calc 2 / π * arctan √(ε / a) < 2 / π * (π / 2) := by gcongr; exact arctan_lt_pi_div_two _
      _ = 1 := by field_simp
  rw [hB.measure_exists_mem_Icc_recordTime_eq ha, ENNReal.ofReal_eq_one] at h1
  exact hlt.ne h1

end ProbabilityTheory.IsBrownianReal
