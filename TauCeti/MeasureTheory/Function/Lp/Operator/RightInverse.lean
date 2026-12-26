/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# Right inverses of operators into `Lᵖ` from two pieces

A right inverse of a bounded operator `D` into `Lᵖ(μ; W)` can be assembled from two operators which
invert `D` approximately on a measurable set `S` and on its complement: if `D Q₁` and `D Q₂` are
close to the multiplications by the indicators of `S` and of `Sᶜ`, then `D (Q₁ + Q₂)` is close to
the identity, and a Neumann series corrects `Q₁ + Q₂` to a right inverse
(`MeasureTheory.Lp.exists_rightInverse_of_norm_sub_indicatorMultiplication_le`). Linear gluing
theorems construct right inverses in this way from right inverses of the glued operators.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α 𝕜 W X : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {S : Set α}

/-- **From two approximate right inverses on complementary sets to a right inverse.** If `D Q₁` and
`D Q₂` are the restrictions to a measurable set `S` and to its complement, up to a total error of at
most `1 / 2`, then `D` has a right inverse of norm at most `2 (‖Q₁‖ + ‖Q₂‖)`. -/
theorem exists_rightInverse_of_norm_sub_indicatorMultiplication_le (hS : MeasurableSet S)
    (D : X →L[𝕜] Lp W p μ) {Q₁ Q₂ : Lp W p μ →L[𝕜] X} {δ₁ δ₂ : ℝ}
    (h₁ : ∀ η, ‖D (Q₁ η) - indicatorMultiplication 𝕜 p hS η‖ ≤ δ₁ * ‖η‖)
    (h₂ : ∀ η, ‖D (Q₂ η) - indicatorMultiplication 𝕜 p hS.compl η‖ ≤ δ₂ * ‖η‖)
    (hδ : δ₁ + δ₂ ≤ 1 / 2) :
    ∃ Q : Lp W p μ →L[𝕜] X, D.comp Q = ContinuousLinearMap.id 𝕜 _ ∧
      ‖Q‖ ≤ 2 * (‖Q₁‖ + ‖Q₂‖) := by
  obtain ⟨Q, hQ, hQn⟩ := D.exists_rightInverse_of_norm_comp_sub_id_le_half (Q₁ + Q₂)
    (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun η ↦ by
      have hη := indicatorMultiplication_add_compl (𝕜 := 𝕜) hS η
      have heq : (D.comp (Q₁ + Q₂) - ContinuousLinearMap.id 𝕜 (Lp W p μ)) η =
          (D (Q₁ η) - indicatorMultiplication 𝕜 p hS η) +
            (D (Q₂ η) - indicatorMultiplication 𝕜 p hS.compl η) := by
        rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, add_apply,
          map_add, sub_add_sub_comm, hη]
      rw [heq]
      calc _ ≤ δ₁ * ‖η‖ + δ₂ * ‖η‖ := (norm_add_le _ _).trans (add_le_add (h₁ η) (h₂ η))
        _ ≤ 1 / 2 * ‖η‖ := by rw [← add_mul]; gcongr)
  exact ⟨Q, hQ, hQn.trans (by gcongr; exact norm_add_le _ _)⟩

end MeasureTheory.Lp
