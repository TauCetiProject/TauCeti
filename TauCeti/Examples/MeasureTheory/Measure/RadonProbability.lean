/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.RadonProbability.Barycenter

/-!
# Worked examples: Radon probabilities on two points

On the two-point space `Bool` every Radon probability is `t δ_true + (1 - t) δ_false` for some
`t ∈ [0, 1]`. Every Radon probability is invariant under the identity, while under the swap
`not` exactly the uniform one is: `μ {true} = 1/2`. The Radon probabilities invariant under the
swap form a compact set (`TauCeti.RadonProbability.isClosed_setOf_map_eq`). In the convex
structure of `TauCeti.RadonProbability.convexComb`, the Radon probabilities are the segment from
`δ_false` to `δ_true`, and the invariant ones of the swap form a convex set containing the
midpoint.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti RadonProbability

namespace TauCeti.RadonProbabilityExamples

/-- The indicator function of `true`, as a continuous function on `Bool`. -/
def indTrue : C(Bool, ℝ) :=
  ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩

/-- Integrating a function on `Bool` against a Radon probability. -/
theorem integral_bool (μ : RadonProbability Bool) (h : Bool → ℝ) :
    ∫ b, h b ∂μ.toMeasure =
      μ.toMeasure.real {true} * h true + μ.toMeasure.real {false} * h false := by
  rw [integral_fintype (Integrable.of_finite)]
  simp [add_comm]

/-- The masses of the two points add up to `1`. -/
theorem real_true_add_real_false (μ : RadonProbability Bool) :
    μ.toMeasure.real {true} + μ.toMeasure.real {false} = 1 := by
  have h := integral_bool μ fun _ ↦ 1
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  linarith

/-- **Check.** Every Radon probability on two points is `t δ_true + (1 - t) δ_false` for some
`t ∈ [0, 1]`. -/
example (μ : RadonProbability Bool) :
    ∃ t ∈ Icc (0 : ℝ) 1, μ.toMeasure =
      ENNReal.ofReal t • Measure.dirac true + ENNReal.ofReal (1 - t) • Measure.dirac false := by
  refine ⟨μ.toMeasure.real {true}, ⟨measureReal_nonneg, measureReal_le_one⟩, ?_⟩
  rw [show 1 - μ.toMeasure.real {true} = μ.toMeasure.real {false} by
    linarith [real_true_add_real_false μ]]
  refine Measure.ext_iff_singleton.2 fun b ↦ ?_
  cases b <;> simp [measureReal_def]

/-- **Check.** Every Radon probability on two points is invariant under the identity. -/
example (μ : RadonProbability Bool) : map (ContinuousMap.id Bool) μ = μ :=
  map_id μ

/-- The swap of the two points. -/
def swap : C(Bool, Bool) :=
  ⟨not, continuous_of_discreteTopology⟩

/-- **Check.** A Radon probability on two points is invariant under the swap exactly when it is
uniform. -/
theorem map_swap_eq_iff (μ : RadonProbability Bool) :
    map swap μ = μ ↔ μ.toMeasure.real {true} = 1 / 2 := by
  have hsum := real_true_add_real_false μ
  constructor
  · intro h
    have : ∫ b, indTrue b ∂(map swap μ).toMeasure = ∫ b, indTrue b ∂μ.toMeasure := by rw [h]
    rw [RadonProbability.integral_map, integral_bool, integral_bool] at this
    simp [indTrue, swap] at this
    linarith
  · intro h
    refine ext_of_integral_eq_on_continuousMap fun f ↦ ?_
    rw [RadonProbability.integral_map, integral_bool, integral_bool]
    simp only [swap, ContinuousMap.coe_mk, Bool.not_true, Bool.not_false]
    have hf : μ.toMeasure.real {false} = 1 / 2 := by linarith
    rw [h, hf]
    ring

/-- **Check.** The invariant Radon probabilities of the swap form a compact set. -/
example : IsCompact {μ : RadonProbability Bool | map swap μ = μ} :=
  (isClosed_setOf_map_eq swap).isCompact

/-- **Check.** Every Radon probability on two points is the convex combination
`t δ_true + (1 - t) δ_false` of `TauCeti.RadonProbability.convexComb`, with `t = μ {true}`. -/
example (μ : RadonProbability Bool) :
    μ = convexComb ⟨μ.toMeasure.real {true}, measureReal_nonneg, measureReal_le_one⟩
      (dirac true) (dirac false) := by
  refine ext_of_integral_eq_on_continuousMap fun h ↦ ?_
  rw [integral_convexComb, integral_bool]
  simp only [toMeasure_dirac, integral_dirac]
  rw [show 1 - μ.toMeasure.real {true} = μ.toMeasure.real {false} by
    linarith [real_true_add_real_false μ]]

/-- The midpoint `1/2` of the unit interval. -/
def half : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- **Check.** The midpoint `(δ_true + δ_false)/2` is invariant under the swap. -/
example : map swap (convexComb half (dirac true) (dirac false)) =
    convexComb half (dirac true) (dirac false) := by
  rw [map_convexComb, map_dirac, map_dirac]
  refine ext_of_integral_eq_on_continuousMap fun h ↦ ?_
  simp [half, swap]
  ring

/-- **Check.** The invariant Radon probabilities of the swap form a convex set. -/
example {μ ν : RadonProbability Bool} (hμ : map swap μ = μ) (hν : map swap ν = ν)
    (t : unitInterval) : map swap (convexComb t μ ν) = convexComb t μ ν :=
  map_convexComb_eq hμ hν t

end TauCeti.RadonProbabilityExamples
