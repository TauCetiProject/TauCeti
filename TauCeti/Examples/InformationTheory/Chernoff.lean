/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Chernoff

/-!
# Worked examples: Chernoff's formula

Let `μ` be a probability measure, `A` an event with `0 < μ A < 1`, and `ν = μ[|A]` the law of `μ`
conditioned on `A`. Then `ν ≪ μ`, but `μ` is not absolutely continuous with respect to `ν`.

* `(1 - a) D_a(μ ‖ ν) = -a log (μ A)` for `0 < a < 1`.
* The Chernoff information of `μ` and `ν` is `-log (μ A)`.
* No order in `(0, 1)` maximizes `(1 - a) D_a(μ ‖ ν)`. So the hypothesis `μ ≪ ν` cannot be dropped
  from `MeasureTheory.Measure.exists_isMaxOn_one_sub_mul_renyiDiv`. Exchanging `μ` and `ν` shows
  the same for the hypothesis `ν ≪ μ`, since `(1 - a) D_a(ν ‖ μ) = a D_{1-a}(μ ‖ ν)`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace TauCeti.ChernoffExamples

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}

/-- The weighted Rényi divergence of a probability measure from its law conditioned on an event
`A` of positive probability is `-a log (μ A)`. -/
theorem one_sub_mul_renyiDiv_cond (hA : MeasurableSet A) (h0 : μ A ≠ 0) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - a) * renyiDiv a μ μ[|A] =
      ENNReal.ofReal a * ENNReal.ofReal (-Real.log (μ.real A)) := by
  rw [ofReal_one_sub_mul_renyiDiv_eq_ofReal_mul_renyiDiv_one_sub ha.1 ha.2,
    renyiDiv_cond hA h0 (sub_pos.2 ha.2) (sub_lt_self 1 ha.1).ne]

example (hA : MeasurableSet A) (h0 : μ A ≠ 0) :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ μ[|A]) =
      ENNReal.ofReal (-Real.log (μ.real A)) := by
  have := cond_isProbabilityMeasure (μ := μ) h0
  rw [μ.iInf_max_klDiv_eq_iSup_one_sub_mul_renyiDiv]
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) ?_
  · rw [one_sub_mul_renyiDiv_cond μ hA h0 ha]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ha.2.le)
  -- The supremum is approached as the order tends to `1`.
  · have hlim : Tendsto (fun a : ℝ ↦ ENNReal.ofReal a * ENNReal.ofReal (-Real.log (μ.real A)))
        (𝓝[<] 1) (𝓝 (ENNReal.ofReal (-Real.log (μ.real A)))) := by
      have h1 : Tendsto (fun a : ℝ ↦ ENNReal.ofReal a) (𝓝[<] 1) (𝓝 1) :=
        (ENNReal.continuous_ofReal.tendsto' 1 1 ENNReal.ofReal_one).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h1 (.inr ENNReal.ofReal_ne_top)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha
    rw [← one_sub_mul_renyiDiv_cond μ hA h0 ha]
    exact le_iSup₂ (f := fun b (_ : b ∈ Ioo (0 : ℝ) 1) ↦
      ENNReal.ofReal (1 - b) * renyiDiv b μ μ[|A]) a ha

example (hA : MeasurableSet A) (h0 : μ A ≠ 0) (h1 : μ A ≠ 1) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ¬IsMaxOn (fun b : ℝ ↦ ENNReal.ofReal (1 - b) * renyiDiv b μ μ[|A]) (Ioo 0 1) a := by
  intro hmax
  -- A larger order gives a larger value, since `-log (μ A)` is positive.
  obtain ⟨b, hab, hb1⟩ := exists_between ha.2
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hab, hb1⟩
  have hc : ENNReal.ofReal (-Real.log (μ.real A)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.2 <| neg_pos.2 <| Real.log_neg (ENNReal.toReal_pos h0
      (measure_ne_top _ _)) <| (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
      ENNReal.one_ne_top).2 <| lt_of_le_of_ne prob_le_one h1
  have hle := isMaxOn_iff.1 hmax b hb
  rw [one_sub_mul_renyiDiv_cond μ hA h0 hb, one_sub_mul_renyiDiv_cond μ hA h0 ha,
    ENNReal.mul_le_mul_iff_left hc ENNReal.ofReal_ne_top,
    ENNReal.ofReal_le_ofReal_iff ha.1.le] at hle
  exact hab.not_ge hle

end TauCeti.ChernoffExamples
