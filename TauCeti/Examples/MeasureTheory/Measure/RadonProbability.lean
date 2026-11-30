/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.RadonProbability

/-!
# Worked examples: Radon probabilities on two points

On the two-point space `Bool` every Radon probability is `t δ_true + (1 - t) δ_false` for some
`t ∈ [0, 1]`. Every Radon probability is invariant under the identity, while under the swap
`not` exactly the uniform one is: `μ {true} = 1/2`. In both cases the invariant Radon
probabilities form a compact set (`TauCeti.RadonProbability.isCompact_setOf_forall_map_smul_eq`).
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
  ext_of_integral fun h ↦ by simp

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
    have := congrArg (fun ν : RadonProbability Bool ↦ ∫ b, indTrue b ∂ν.toMeasure) h
    change ∫ b, indTrue b ∂(map swap μ).toMeasure = ∫ b, indTrue b ∂μ.toMeasure at this
    rw [RadonProbability.integral_map, integral_bool, integral_bool] at this
    simp [indTrue, swap] at this
    linarith
  · intro h
    refine ext_of_integral fun f ↦ ?_
    rw [RadonProbability.integral_map, integral_bool, integral_bool]
    simp only [swap, ContinuousMap.coe_mk, Bool.not_true, Bool.not_false]
    have hf : μ.toMeasure.real {false} = 1 / 2 := by linarith
    rw [h, hf]
    ring

/-- **Check.** The invariant Radon probabilities of the swap form a compact set, the single
uniform probability. -/
example : IsCompact {μ : RadonProbability Bool | map swap μ = μ} :=
  (isClosed_setOf_map_eq swap).isCompact

end TauCeti.RadonProbabilityExamples
