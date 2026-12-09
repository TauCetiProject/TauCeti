/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.IntervalBound
public import TauCeti.Examples.Analysis.NeuralNetwork.Robustness.ExactRadius

/-!
# Interval bound propagation for a two-neuron ReLU network

For the network `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` of
`TauCeti.Examples.ExactRadius`, with `W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]`, this
file computes the specification-layer interval bound on the gap `f x 0 - f x 1` over the box
`Set.Icc (x - ε) (x + ε)`, the closed sup-norm ball of radius `ε` about `x`.

The hidden pre-activations `x 0` and `x 0 + x 1` range over `[x 0 - ε, x 0 + ε]` and
`[x 0 + x 1 - 2ε, x 0 + x 1 + 2ε]`. The specification layer subtracts the upper bound of the
second rectified unit from the lower bound of the first, so the gap is bounded below by
`relu (x 0 - ε) - relu (x 0 + x 1 + 2ε)`. The two hidden units share the input `x 0`, and the box
forgets this correlation. At `x₀ = (1, -1)` and for `0 ≤ ε ≤ 1` the bound is `1 - 3ε`, so the
interval certificate succeeds exactly for `ε < 1/3`, although the certified radius of the
network at `x₀` is `1` (`TauCeti.Examples.ExactRadius.certifiedRadius_center`).

## Main declarations

* `TauCeti.Examples.IntervalBound.ibpBounds_params_one`: the hidden box.
* `TauCeti.Examples.IntervalBound.ibpGapBounds_params`: the specification-layer bound on the gap
  over the box of radius `ε` about any `x`.
* `TauCeti.Examples.IntervalBound.ibpGapBounds_params_center`: the bound `1 - 3ε` at `(1, -1)`.
* `TauCeti.Examples.IntervalBound.ibpGapBounds_params_center_pos_iff`: the bound at `(1, -1)` is
  positive exactly when `ε < 1/3`.
* `TauCeti.Examples.IntervalBound.certifiedOn_Icc_center_of_lt`: the resulting interval
  certificate on the box of radius `ε < 1/3` about `(1, -1)`.

## References

* S. Gowal et al., *On the effectiveness of interval bound propagation for training verifiably
  robust models*, 2018, arXiv:1810.12715, Equation (9), for the specification layer.
-/

public section

open Matrix

namespace TauCeti.Examples.IntervalBound

open ExactRadius Neuromanifold

/-- The box of the hidden layer over the input box of radius `ε` about `x`: the rectified bounds
of the pre-activations `x 0 ± ε` and `x 0 + x 1 ± 2ε`. -/
theorem ibpBounds_params_one (x : Fin 2 → ℝ) (ε : ℝ) :
    spec.ibpBounds params (x - Function.const _ ε) (x + Function.const _ ε) 1 =
      (![max 0 (x 0 - ε), max 0 (x 0 + x 1 - 2 * ε)],
        ![max 0 (x 0 + ε), max 0 (x 0 + x 1 + 2 * ε)]) := by
  rw [← Fin.succ_zero_eq_one, MLPSpec.ibpBounds_succ]
  simp only [Fin.castSucc_zero, MLPSpec.ibpBounds_zero, params_zero, layerActivation_zero,
    ibpAffine_sub_add]
  have hr : !![(1 : ℝ), 0; 1, 1].map abs *ᵥ Function.const (Fin 2) ε = ![ε, 2 * ε] := by
    ext p
    fin_cases p <;> simp [mulVec, dotProduct, Fin.sum_univ_two, two_mul]
  ext p <;> fin_cases p <;> simp [hr, vecHead, vecTail, add_sub_assoc, add_assoc]

/-- **The specification-layer bound.** Over the box of radius `ε` about `x`, the
specification-layer interval bound on the gap `f x 0 - f x 1` is
`relu (x 0 - ε) - relu (x 0 + x 1 + 2ε)`: the lower bound of the first hidden unit minus the upper
bound of the second. -/
theorem ibpGapBounds_params (x : Fin 2 → ℝ) (ε : ℝ) :
    spec.ibpGapBounds params (x - Function.const _ ε) (x + Function.const _ ε) 0 1 =
      max 0 (x 0 - ε) - max 0 (x 0 + x 1 + 2 * ε) := by
  rw [MLPSpec.ibpGapBounds_def]
  simp only [Fin.reduceLast, Fin.reduceCastSucc, params_one]
  rw [ibpBounds_params_one]
  simp only [ibpAffine_fst, mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, map_apply, of_apply, cons_val', cons_val_zero,
    cons_val_one, sub_zero, abs_one, abs_neg]
  ring

/-- At the reference input `(1, -1)` and for `0 ≤ ε ≤ 1`, the specification-layer bound on the
gap over the box of radius `ε` is `1 - 3ε`. -/
theorem ibpGapBounds_params_center {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    spec.ibpGapBounds params (center - Function.const _ ε) (center + Function.const _ ε) 0 1 =
      1 - 3 * ε := by
  rw [ibpGapBounds_params, center_zero, center_one, max_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

/-- At the reference input `(1, -1)`, the specification-layer bound on the gap over the box of
radius `ε` is positive exactly when `ε < 1/3`. -/
theorem ibpGapBounds_params_center_pos_iff {ε : ℝ} :
    0 < spec.ibpGapBounds params (center - Function.const _ ε) (center + Function.const _ ε) 0 1 ↔
      ε < 1 / 3 := by
  rw [ibpGapBounds_params, center_zero, center_one]
  grind

/-- **The interval certificate.** For `ε < 1/3`, the specification-layer interval bound certifies
the network with class `0` on the box of radius `ε` about `(1, -1)`. By
`TauCeti.Examples.IntervalBound.ibpGapBounds_params_center_pos_iff`, this test fails for every
`ε ≥ 1/3`. -/
theorem certifiedOn_Icc_center_of_lt {ε : ℝ} (hε : ε < 1 / 3) :
    CertifiedOn (spec.realize params)
      (Set.Icc (center - Function.const _ ε) (center + Function.const _ ε)) 0 := by
  refine spec.certifiedOn_Icc_of_ibpGapBounds params (fun _ ↦ monotone_const.max monotone_id)
    fun j hj ↦ ?_
  obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
  exact ibpGapBounds_params_center_pos_iff.2 hε

end TauCeti.Examples.IntervalBound
