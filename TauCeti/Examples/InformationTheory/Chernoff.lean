/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.InformationTheory.RenyiDivergence.Chernoff

/-!
# Worked examples: Chernoff's formula

Let `μ` be the uniform law on `Bool` and `ν = μ[|{false}]` the law of `μ` conditioned on `{false}`,
which is the point mass at `false`. Then `ν ≪ μ`, but `μ` is not absolutely continuous with respect
to `ν`.

* The Chernoff information of `μ` and `ν` is `log 2`, by
  `MeasureTheory.Measure.iInf_max_klDiv_cond`.
* No order in `(0, 1)` maximizes `(1 - a) D_a(μ ‖ ν)`. So the hypothesis `μ ≪ ν` cannot be dropped
  from `MeasureTheory.Measure.exists_isMaxOn_one_sub_mul_renyiDiv`. Exchanging `μ` and `ν` shows
  the same for the hypothesis `ν ≪ μ`, since `(1 - a) D_a(ν ‖ μ) = a D_{1-a}(μ ‖ ν)`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.ChernoffExamples

example :
    (⨅ (ξ : Measure Bool) (_ : IsProbabilityMeasure ξ),
        max (klDiv ξ (uniformOn univ)) (klDiv ξ (uniformOn univ)[|{false}]) =
      ENNReal.ofReal (Real.log 2)) ∧
    ∀ a ∈ Ioo (0 : ℝ) 1, ¬IsMaxOn (fun b : ℝ ↦ ENNReal.ofReal (1 - b) *
      renyiDiv b (uniformOn univ) (uniformOn (univ : Set Bool))[|{false}]) (Ioo 0 1) a := by
  have h : uniformOn (univ : Set Bool) {false} = 2⁻¹ := by rw [uniformOn_univ]; simp
  have h0 : uniformOn (univ : Set Bool) {false} ≠ 0 := by rw [h]; simp
  have h1 : uniformOn (univ : Set Bool) {false} ≠ 1 := by rw [h]; simp
  refine ⟨?_, fun a ha ↦ (uniformOn univ).not_isMaxOn_one_sub_mul_renyiDiv_cond h0 h1 ha.1 ha.2⟩
  rw [(uniformOn univ).iInf_max_klDiv_cond h0, measureReal_def, h]
  simp [Real.log_inv]

end TauCeti.ChernoffExamples
