/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
public import TauCeti.Geometry.Neuromanifold.Activation
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Lipschitz constants of the layers of a neural network

A multilayer perceptron alternates affine layers `x ↦ W x + b` with coordinatewise activations
`x ↦ (σ (x i))_i`. A Lipschitz constant of the whole network is the product of Lipschitz
constants of its layers, so certified robustness radii start from these layer constants, in the
Euclidean norm or in the maximum norm on the inputs.

* For an affine layer, the least Lipschitz constant is the operator norm of `W`: the `ℓ²`
  operator norm between Euclidean spaces (`Matrix.l2_opNNNorm_le_iff_lipschitzWith_mulVec_add`)
  and the `L∞` operator norm, the largest absolute row sum, for the maximum norm
  (`Matrix.linfty_opNNNorm_le_iff_lipschitzWith_mulVec_add`). For `λ ≥ 0`, the bound
  `‖W‖₂ ^ 2 ≤ λ` is the positive semidefiniteness of `λ • 1 - Wᵀ W`
  (`Matrix.l2_opNorm_sq_le_iff_posSemidef`), which an exact factorization can certify.
* A coordinatewise activation of a `K`-Lipschitz scalar function is `K`-Lipschitz for the maximum
  norm (`LipschitzWith.piMap`) and for every `ℓ^p` norm with `1 ≤ p`, in particular on Euclidean
  space (`LipschitzWith.withLpPiMap`).

This file specializes the activation bounds to the ReLU and hyperbolic tangent layers
`TauCeti.Neuromanifold.reluActivation` and `TauCeti.Neuromanifold.tanhActivation`, which are
`1`-Lipschitz, and works out the constants for explicit weight matrices.

## Main declarations

* `TauCeti.Neuromanifold.lipschitzWith_reluActivation` and
  `TauCeti.Neuromanifold.lipschitzWith_withLpMap_reluActivation`: the ReLU layer is `1`-Lipschitz
  for the maximum norm and for every `ℓ^p` norm with `1 ≤ p`.
* `TauCeti.Neuromanifold.lipschitzWith_tanhActivation` and
  `TauCeti.Neuromanifold.lipschitzWith_withLpMap_tanhActivation`: the same for the hyperbolic
  tangent layer.

## References

* C. Szegedy, W. Zaremba, I. Sutskever, J. Bruna, D. Erhan, I. Goodfellow and R. Fergus,
  *Intriguing properties of neural networks*, ICLR 2014, arXiv:1312.6199, §4.3, for the
  layerwise operator-norm bounds.
-/

public section

open scoped NNReal ENNReal

namespace TauCeti.Neuromanifold

variable {ι : Type*} [Fintype ι] {p : PUnit}

/-- The ReLU layer `x ↦ (max 0 (x i))_i` is `1`-Lipschitz for the maximum norm. -/
theorem lipschitzWith_reluActivation : LipschitzWith 1 (reluActivation p : (ι → ℝ) → ι → ℝ) := by
  rw [reluActivation_def, activation_def]
  exact LipschitzWith.piMap fun _ ↦ LipschitzWith.id.const_max 0

/-- The ReLU layer `x ↦ (max 0 (x i))_i` is `1`-Lipschitz for every `ℓ^q` norm with `1 ≤ q`, in
particular on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_withLpMap_reluActivation {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    LipschitzWith 1
      (WithLp.map q (reluActivation p) : PiLp q (fun _ : ι ↦ ℝ) → PiLp q fun _ : ι ↦ ℝ) := by
  rw [reluActivation_def, activation_def]
  exact LipschitzWith.withLpPiMap fun _ ↦ LipschitzWith.id.const_max 0

/-- The hyperbolic tangent layer `x ↦ (tanh (x i))_i` is `1`-Lipschitz for the maximum norm. -/
theorem lipschitzWith_tanhActivation : LipschitzWith 1 (tanhActivation p : (ι → ℝ) → ι → ℝ) := by
  rw [tanhActivation_def, activation_def]
  exact LipschitzWith.piMap fun _ ↦ Real.lipschitzWith_tanh

/-- The hyperbolic tangent layer `x ↦ (tanh (x i))_i` is `1`-Lipschitz for every `ℓ^q` norm with
`1 ≤ q`, in particular on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_withLpMap_tanhActivation {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    LipschitzWith 1
      (WithLp.map q (tanhActivation p) : PiLp q (fun _ : ι ↦ ℝ) → PiLp q fun _ : ι ↦ ℝ) := by
  rw [tanhActivation_def, activation_def]
  exact LipschitzWith.withLpPiMap fun _ ↦ Real.lipschitzWith_tanh

/-! ### Examples -/

/-- The scalar ReLU is not `K`-Lipschitz for any `K < 1`: it moves `0` to `1` when its input
moves from `0` to `1`. -/
example {K : ℝ≥0} (h : LipschitzWith K fun t : ℝ ↦ max 0 t) : 1 ≤ K := by
  have := h.dist_le_mul 1 0
  norm_num at this
  exact_mod_cast this

end TauCeti.Neuromanifold

namespace TauCeti

open Matrix

section L2Operator

open scoped Matrix.Norms.L2Operator

/-- `W = diag(3, 1)` has `ℓ²` operator norm `3`. So `9 • 1 - Wᵀ W` is positive semidefinite,
and `8 • 1 - Wᵀ W` is not. -/
example : ‖diagonal ![(3 : ℝ), 1]‖ = 3 ∧
    ((9 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1]).PosSemidef ∧
    ¬ ((8 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1]).PosSemidef := by
  have h : ‖diagonal ![(3 : ℝ), 1]‖ = 3 := by
    rw [l2_opNorm_diagonal]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(3 : ℝ), 1] 0
  simp only [← conjTranspose_eq_transpose_of_trivial,
    ← l2_opNorm_sq_le_iff_posSemidef (by norm_num : (0 : ℝ) ≤ 9),
    ← l2_opNorm_sq_le_iff_posSemidef (by norm_num : (0 : ℝ) ≤ 8), h]
  norm_num

/-- For `W = diag(3, 1)`, the certificate matrix `9 • 1 - Wᵀ W` is `diag(0, 8)`. -/
example : (9 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1] = diagonal ![0, 8] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply]

/-- `W = [[1, 1]]` has `ℓ²` operator norm `√2`: the bound `‖W x‖² ≤ 2 ‖x‖²` is Cauchy–Schwarz,
with equality at `x = (1, 1)`. -/
example : ‖!![(1 : ℝ), 1]‖ = √2 := by
  have h2 : ‖!![(1 : ℝ), 1]‖ ^ 2 = 2 := by
    apply le_antisymm
    · refine (l2_opNorm_sq_le_iff zero_le_two).2 fun a ↦ ?_
      simp [Fin.sum_univ_two, mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (a 0 - a 1)]
    · have := sum_norm_sq_mulVec_le !![(1 : ℝ), 1] ![1, 1]
      simp [Fin.sum_univ_two, mulVec, dotProduct] at this
      nlinarith
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

end L2Operator

section LinftyOperator

open scoped Matrix.Norms.Operator

/-- `W = [[1, 1]]` has `L∞` operator norm `2`, the sum of the absolute values of its row. -/
example : ‖!![(1 : ℝ), 1]‖ = 2 := by
  rw [linfty_opNorm_def]
  simp [Fin.sum_univ_two]
  norm_num

end LinftyOperator

end TauCeti
