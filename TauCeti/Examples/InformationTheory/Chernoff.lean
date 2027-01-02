/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Chernoff

/-!
# Worked examples: Chernoff's formula

Let `μ` be a probability measure, `A` a set with `0 < μ A < 1`, and `ν = μ[|A]` the law of `μ`
conditioned on `A`. Then `ν ≪ μ`, but `μ` is not absolutely continuous with respect to `ν`.

* `(1 - a) D_a(μ ‖ ν) = -a log (μ A)` for `0 < a < 1`, by
  `MeasureTheory.Measure.ofReal_one_sub_mul_renyiDiv_cond`.
* The Chernoff information of `μ` and `ν` is `-log (μ A)`.
* No order in `(0, 1)` maximizes `(1 - a) D_a(μ ‖ ν)`. So the hypothesis `μ ≪ ν` cannot be dropped
  from `MeasureTheory.Measure.exists_isMaxOn_one_sub_mul_renyiDiv`. Exchanging `μ` and `ν` shows
  the same for the hypothesis `ν ≪ μ`, since `(1 - a) D_a(ν ‖ μ) = a D_{1-a}(μ ‖ ν)`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.ChernoffExamples

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}

example (h0 : μ A ≠ 0) :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ μ[|A]) =
      ENNReal.ofReal (-Real.log (μ.real A)) := by
  have := cond_isProbabilityMeasure (μ := μ) h0
  -- The orders in `(0, 1)` have supremum `1`.
  have hsup : ⨆ a ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal a = 1 := by
    rw [← sSup_image, ← ENNReal.ofReal_mono.map_csSup_of_continuousAt
      ENNReal.continuous_ofReal.continuousAt (nonempty_Ioo.2 zero_lt_one) bddAbove_Ioo,
      csSup_Ioo zero_lt_one, ENNReal.ofReal_one]
  rw [μ.iInf_max_klDiv_eq_iSup_one_sub_mul_renyiDiv,
    biSup_congr fun a ha ↦ μ.ofReal_one_sub_mul_renyiDiv_cond h0 ha.1 ha.2]
  simp_rw [← ENNReal.iSup_mul]
  rw [hsup, one_mul]

example (h0 : μ A ≠ 0) (h1 : μ A ≠ 1) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ¬IsMaxOn (fun b : ℝ ↦ ENNReal.ofReal (1 - b) * renyiDiv b μ μ[|A]) (Ioo 0 1) a := by
  intro hmax
  -- A larger order gives a larger value, since `-log (μ A)` is positive.
  obtain ⟨b, hab, hb1⟩ := exists_between ha.2
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hab, hb1⟩
  have hc : ENNReal.ofReal (-Real.log (μ.real A)) ≠ 0 := by
    rw [measureReal_def, ENNReal.ofReal_ne_zero_iff, neg_pos]
    refine Real.log_neg (ENNReal.toReal_pos h0 (measure_ne_top _ _)) ?_
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_strict_mono ENNReal.one_ne_top (lt_of_le_of_ne prob_le_one h1)
  have hle := isMaxOn_iff.1 hmax b hb
  rw [μ.ofReal_one_sub_mul_renyiDiv_cond h0 hb.1 hb.2,
    μ.ofReal_one_sub_mul_renyiDiv_cond h0 ha.1 ha.2,
    ENNReal.mul_le_mul_iff_left hc ENNReal.ofReal_ne_top,
    ENNReal.ofReal_le_ofReal_iff ha.1.le] at hle
  exact hab.not_ge hle

end TauCeti.ChernoffExamples
