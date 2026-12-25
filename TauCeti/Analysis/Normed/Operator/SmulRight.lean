/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Norm bounds for sums with rank-one operators

For a continuous linear functional `a` and a vector `w`, `a.smulRight w` is the rank-one operator
`x ↦ a x • w`, of norm at most `‖a‖ * ‖w‖` (`ContinuousLinearMap.norm_smulRight_le`). This file
bounds the norm of a combination of operators plus a finite sum of rank-one operators. Such sums
arise as the derivative of `∑ i, φ i • g i` for scalar functions `φ i` and vector-valued `g i`.

## Main results

* `ContinuousLinearMap.norm_sum_smul_add_smulRight_le`: if the `‖c i‖` sum to one and `‖A i‖ ≤ C`,
  then `∑ i ∈ s, (c i • A i + (a i).smulRight (w i))` has norm at most `C + ∑ i ∈ s, ‖a i‖ * ‖w i‖`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]

/-- A combination `∑ i ∈ s, c i • A i` of operators of norm at most `C`, with coefficients whose
norms sum to one (for instance a convex combination), plus the rank-one maps `x ↦ a i x • w i`, has
norm at most `C + ∑ i ∈ s, ‖a i‖ * ‖w i‖`. -/
theorem norm_sum_smul_add_smulRight_le {ι : Type*} {s : Finset ι} {c : ι → 𝕜} {A : ι → E →L[𝕜] F}
    {C : ℝ} (hc : ∑ i ∈ s, ‖c i‖ = 1) (hA : ∀ i ∈ s, ‖A i‖ ≤ C) (a : ι → E →L[𝕜] 𝕜') (w : ι → F) :
    ‖∑ i ∈ s, (c i • A i + (a i).smulRight (w i))‖ ≤ C + ∑ i ∈ s, ‖a i‖ * ‖w i‖ := by
  calc _ ≤ ∑ i ∈ s, (‖c i‖ * C + ‖a i‖ * ‖w i‖) := norm_sum_le_of_le _ fun i hi ↦
        norm_add_le_of_le ((norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hA i hi) (norm_nonneg _))) (norm_smulRight_le _ _)
    _ = C + ∑ i ∈ s, ‖a i‖ * ‖w i‖ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hc, one_mul]

end ContinuousLinearMap

end
