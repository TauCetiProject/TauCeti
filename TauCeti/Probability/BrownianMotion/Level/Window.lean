/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.Distributions.Gaussian.Cauchy
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.SmallBall
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Brownian motion hitting a level in a time window

For a real Brownian motion `B`, a level `c` and a window `[a, a + ε]` of times, this file computes
the probability that `B` takes the value `c` somewhere in the window. By the Markov property at
time `a`, the path must climb or descend by `c - B a` within time `ε`, and by the reflection
principle it does so with the probability that `|c - B a| ≤ |Z|`, where `Z` is an independent
centred Gaussian variable of variance `ε`.

At the level `c = 0` this is a comparison of two independent centred Gaussian variables, whose
quotient has a Cauchy law, and the probability is `(2 / π) arctan √(ε / a)`. At a general level the
Gaussian density bounds the probability by `(2 / π) √(ε / a)`. The square root is what gives the
level sets of Brownian motion the dimension at most `1 / 2`.

## Main results

* `ProbabilityTheory.IsBrownianReal.measure_exists_le_eq`: `B` takes the value `y` by time `t` with
  probability `P(|y| ≤ |Z|)`, where `Z` is centred Gaussian of variance `t`.
* `ProbabilityTheory.IsBrownianReal.measure_exists_mem_Icc_eq`: the probability of hitting `c` in
  `[a, a + ε]`, as a Gaussian probability in the plane.
* `ProbabilityTheory.IsBrownianReal.measure_exists_mem_Icc_eq_zero`: the probability of a zero in
  `[a, a + ε]` is `(2 / π) arctan √(ε / a)`.
* `ProbabilityTheory.IsBrownianReal.measure_exists_mem_Icc_eq_le`: the probability of hitting `c` in
  `[a, a + ε]` is at most `(2 / π) √(ε / a)`.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Lemma 6.10.4 (p. 185) and Exercise 6.12.
-/

public section

open MeasureTheory Real Set
open scoped NNReal ENNReal

namespace ProbabilityTheory.IsBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Reflection principle for the values of Brownian motion.** A real Brownian motion takes the
value `y` by time `t` with the probability that a centred Gaussian variable of variance `t` has
absolute value at least `|y|`. -/
theorem measure_exists_le_eq (hB : IsBrownianReal B P) (t : ℝ≥0) (y : ℝ) :
    P {ω | ∃ s ≤ t, B s ω = y} = gaussianReal 0 t {z | |y| ≤ |z|} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  -- By symmetry it is enough to treat positive levels.
  have hpos {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {x : ℝ} (hx : 0 < x) :
      P {ω | ∃ s ≤ t, W s ω = x} = gaussianReal 0 t {z | |x| ≤ |z|} := by
    have hhit : P {ω | ∃ s ≤ t, W s ω = x} = P {ω | ∃ s ≤ t, x ≤ W s ω} := by
      refine measure_congr ?_
      filter_upwards [hW.cont, hW.eval_zero_ae_eq_zero] with ω hc h0
      refine ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h.ge⟩, fun ⟨s, hs, h⟩ ↦ ?_⟩
      obtain ⟨u, hu, hux⟩ := intermediate_value_Icc (zero_le (a := s)) hc.continuousOn
        ⟨h0.trans_le hx.le, h⟩
      exact ⟨u, hu.2.trans hs, hux⟩
    have habs : {z : ℝ | |x| ≤ |z|} = Ici x ∪ (- ·) ⁻¹' Ici x := by
      ext z
      simp [abs_of_pos hx, le_abs, le_neg]
    have hdisj : Disjoint (Ici x) ((- ·) ⁻¹' Ici x) :=
      disjoint_left.2 fun z hz hz' ↦ by
        rw [mem_Ici] at hz
        rw [mem_preimage, mem_Ici] at hz'
        linarith
    rw [hhit, hW.measure_exists_le_ge t hx, (hW.hasLaw_eval t).measure_eq (p := (x ≤ ·))
      measurableSet_Ici, habs, measure_union hdisj (measurableSet_Ici.preimage measurable_neg),
      ← Measure.map_apply measurable_neg measurableSet_Ici, gaussianReal_map_neg, neg_zero, two_mul]
    rfl
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · simpa [neg_eq_iff_eq_neg] using hpos hB.neg (neg_pos.2 hy)
  · have h : ∀ᵐ ω ∂P, ∃ s ≤ t, B s ω = 0 := hB.eval_zero_ae_eq_zero.mono fun _ h ↦ ⟨0, zero_le, h⟩
    rw [measure_congr (Filter.eventuallyEqSet_univ.2 h)]
    simp
  · exact hpos hB hy

/-- **Hitting a level in a window.** A real Brownian motion takes the value `c` somewhere in
`[a, a + ε]` with the probability that `|c - X| ≤ |Z|`, where `X` and `Z` are independent centred
Gaussian variables of variances `a` and `ε`. -/
theorem measure_exists_mem_Icc_eq (hB : IsBrownianReal B P) (c : ℝ) (a ε : ℝ≥0) :
    P {ω | ∃ t ∈ Icc a (a + ε), B t ω = c} =
      ((gaussianReal 0 a).prod (gaussianReal 0 ε)) {p | |c - p.1| ≤ |p.2|} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  -- The path restarted at time `a`, read along a dense sequence of times in `[0, ε]`.
  let U (u : ℝ≥0) (ω : Ω) : ℝ := B (a + u) ω - B a ω
  have hU : IsBrownianReal U P := hB.shift a
  have : Nonempty (Iic ε) := ⟨⟨0, mem_Iic.2 zero_le⟩⟩
  let d : ℕ → Iic ε := TopologicalSpace.denseSeq (Iic ε)
  let V (ω : Ω) (n : ℕ) : ℝ := U (d n) ω
  have hV : AEMeasurable V P := .of_eval fun n ↦ hU.aemeasurable (d n)
  -- For a continuous path, hitting a level is a measurable condition on these values.
  let S : Set (ℝ × (ℕ → ℝ)) := {p | ⨅ n, edist (c - p.1) (p.2 n) = 0}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (.iInf fun n ↦ by fun_prop) measurable_const
  have hmem {f : ℝ≥0 → ℝ} (hf : Continuous f) (x : ℝ) :
      (x, fun n ↦ f (d n)) ∈ S ↔ ∃ u ≤ ε, f u = c - x :=
    (Icc_bot (a := ε) ▸ isCompact_Icc : IsCompact (Iic ε)).iInf_edist_eq_zero_iff hf.continuousOn
      (TopologicalSpace.denseRange_denseSeq (Iic ε)) (c - x)
  have hevent : P {ω | ∃ t ∈ Icc a (a + ε), B t ω = c} = P ((fun ω ↦ (B a ω, V ω)) ⁻¹' S) := by
    refine measure_congr ?_
    filter_upwards [hU.cont] with ω hc
    refine Iff.trans ⟨?_, ?_⟩ (hmem hc (B a ω)).symm
    · rintro ⟨t, ht, h⟩
      exact ⟨t - a, tsub_le_iff_left.2 ht.2, by simp [U, add_tsub_cancel_of_le ht.1, h]⟩
    · rintro ⟨u, hu, h⟩
      exact ⟨a + u, ⟨le_self_add, by gcongr⟩, sub_left_injective h⟩
  have hind : IndepFun (B a) V P :=
    ((hB.indepFun_shift a).comp (φ := fun (f : ℝ≥0 → ℝ) (n : ℕ) ↦ f (d n)) (by fun_prop)
      (measurable_pi_apply (⟨a, le_rfl⟩ : Iic a))).symm
  have hT : MeasurableSet {p : ℝ × ℝ | |c - p.1| ≤ |p.2|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [hevent, ← Measure.map_apply_of_aemeasurable ((hB.aemeasurable a).prodMk hV) hS,
    hind.map_prod_eq_prod_map_map (hB.aemeasurable a) hV, (hB.hasLaw_eval a).map_eq,
    Measure.prod_apply hS, Measure.prod_apply hT]
  refine lintegral_congr fun x ↦ ?_
  -- With `B a = x` frozen, the reflection principle gives the probability of hitting `c - x`.
  rw [Measure.map_apply_of_aemeasurable hV (hS.preimage measurable_prodMk_left)]
  refine Eq.trans (measure_congr ?_) (hU.measure_exists_le_eq ε (c - x))
  filter_upwards [hU.cont] with ω hc
  exact hmem hc x

/-- **Zeros of Brownian motion in a window.** For `a ≠ 0`, a real Brownian motion vanishes somewhere
in `[a, a + ε]` with probability `(2 / π) arctan √(ε / a)`. -/
theorem measure_exists_mem_Icc_eq_zero (hB : IsBrownianReal B P) {a : ℝ≥0} (ha : a ≠ 0)
    (ε : ℝ≥0) :
    P {ω | ∃ t ∈ Icc a (a + ε), B t ω = 0} = ENNReal.ofReal (2 / π * arctan √(ε / a)) := by
  rw [hB.measure_exists_mem_Icc_eq]
  simpa using TauCeti.Probability.prod_gaussianReal_abs_le_abs ha ε

/-- For `a ≠ 0` and every level `c`, a real Brownian motion takes the value `c` somewhere in
`[a, a + ε]` with probability at most `(2 / π) √(ε / a)`. -/
theorem measure_exists_mem_Icc_eq_le (hB : IsBrownianReal B P) (c : ℝ) {a : ℝ≥0} (ha : a ≠ 0)
    (ε : ℝ≥0) :
    P {ω | ∃ t ∈ Icc a (a + ε), B t ω = c} ≤ ENNReal.ofReal (2 / π * √(ε / a)) := by
  have hT : MeasurableSet {p : ℝ × ℝ | |c - p.1| ≤ |p.2|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [hB.measure_exists_mem_Icc_eq, Measure.prod_apply_symm hT]
  calc ∫⁻ z, gaussianReal 0 a ((fun x ↦ (x, z)) ⁻¹' {p : ℝ × ℝ | |c - p.1| ≤ |p.2|})
        ∂gaussianReal 0 ε
      ≤ ∫⁻ z, ENNReal.ofReal (√(2 / (π * a)) * |z|) ∂gaussianReal 0 ε := by
        refine lintegral_mono fun z ↦ ?_
        refine (measure_mono fun x hx ↦ ?_).trans
          (TauCeti.Probability.gaussianReal_closedBall_le 0 ha c |z|)
        rwa [Metric.mem_closedBall, dist_comm]
    _ = ENNReal.ofReal (√(2 / (π * a)) * √(2 * ε / π)) := by
        rw [← TauCeti.Probability.integral_abs_gaussianReal, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal]
        · exact ((memLp_id_gaussianReal 1).integrable le_rfl).abs.const_mul _
        · exact .of_forall fun z ↦ by positivity
    _ = ENNReal.ofReal (2 / π * √(ε / a)) := by
        rw [← sqrt_mul (by positivity)]
        congr 1
        rw [show 2 / (π * (a : ℝ)) * (2 * ε / π) = (2 / π) ^ 2 * (ε / a) by
          have : (a : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ha
          field_simp, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]

end ProbabilityTheory.IsBrownianReal
