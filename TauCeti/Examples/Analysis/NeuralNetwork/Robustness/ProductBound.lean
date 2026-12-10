/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.NeuralNetwork.Robustness.Margin
import TauCeti.Geometry.Neuromanifold.Activation.Lipschitz
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Bipartite

/-!
# The product Lipschitz bound for a two-neuron ReLU network

Let `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` be the network with `W₁ = [[1, 0], [1, 1]]` and
`W₂ = [[1, -1], [0, 0]]` on the Euclidean plane. At `x₀ = (1, -1)` the logits are `(1, 0)`, so
`f` predicts the class `0` with margin `1`.

The `ℓ²` operator norms of the weights are `‖W₁‖₂ = φ`, the golden ratio, and `‖W₂‖₂ = √2`.
For `W₁`, `W₁ᵀ W₁ = [[2, 1], [1, 1]]` has largest eigenvalue `φ ^ 2 = (3 + √5) / 2`, with
eigenvector `(φ, 1)`; for `W₂`, the only nonzero row is `(1, -1)`. The ReLU layer is
`1`-Lipschitz, so composing the Lipschitz constants of the three layers bounds the Lipschitz
constant of `f` by the product `‖W₂‖₂ * ‖W₁‖₂ = √2 * φ`. The Lipschitz-margin certificate
`TauCeti.certifiedOn_ball_of_lipschitzWith` then certifies the open Euclidean ball of radius
`1 / (2 * φ)` about `x₀`, since `√2 * (√2 * φ) * (1 / (2 * φ)) = 1`.

The product constant is not sharp here. The gap `x ↦ f x 0 - f x 1` is
`relu (x 0) - relu (x 0 + x 1)`, whose gradient on each of its linear pieces has length at most
`√2`; a Lipschitz constant `√2` for the gap would give the per-pair radius `1 / √2`, and
`1 / (2 * φ) < 1 / √2`.

## Main declarations

* `TauCeti.Examples.ProductBound.l2_opNorm_eq_goldenRatio`: `‖W₁‖₂ = φ`.
* `TauCeti.Examples.ProductBound.l2_opNorm_eq_sqrt_two`: `‖W₂‖₂ = √2`.
* `TauCeti.Examples.ProductBound.lipschitzWith_sqrt_two_mul_goldenRatio`: `f` is `√2 * φ`-Lipschitz.
* `TauCeti.Examples.ProductBound.certifiedOn_ball`: the certificate on the open ball of radius
  `1 / (2 * φ)` about `(1, -1)`.
* `TauCeti.Examples.ProductBound.one_div_two_mul_goldenRatio_lt_one_div_sqrt_two`:
  `1 / (2 * φ) < 1 / √2`.

## References

* C. Szegedy, W. Zaremba, I. Sutskever, J. Bruna, D. Erhan, I. Goodfellow and R. Fergus,
  *Intriguing properties of neural networks*, ICLR 2014, arXiv:1312.6199, §4.3, for the product
  of layerwise operator norms.
* Y. Tsuzuku, I. Sato and M. Sugiyama, *Lipschitz-margin training: scalable certification of
  perturbation invariance for deep neural networks*, NeurIPS 2018, arXiv:1802.04034,
  Proposition 1, for the Lipschitz-margin certificate.
-/

public section

open Matrix Metric WithLp
open scoped NNReal goldenRatio Matrix.Norms.L2Operator

namespace TauCeti.Examples.ProductBound

/-- **`‖W₁‖₂ = φ`.** The weight matrix `W₁ = [[1, 0], [1, 1]]` has `ℓ²` operator norm the golden
ratio `φ`: `‖W₁ a‖² = a₀² + (a₀ + a₁)² ≤ φ² ‖a‖²`, with equality at the eigenvector `a = (φ, 1)`
of `W₁ᵀ W₁`. -/
theorem l2_opNorm_eq_goldenRatio : ‖!![(1 : ℝ), 0; 1, 1]‖ = φ := by
  have hφ := Real.goldenRatio_pos
  -- `W₁ᵀ (W₁ (φ, 1)) = (2φ + 1, φ + 1) = φ² (φ, 1)`, because `φ² = φ + 1`.
  have hβ : !![(1 : ℝ), 0; 1, 1]ᵀ *ᵥ (!![(1 : ℝ), 0; 1, 1] *ᵥ ![φ, 1]) = φ ^ 2 • ![φ, 1] := by
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -Real.goldenRatio_sq
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
  have h := eq_l2_opNorm_sq_of_transpose_mulVec_mulVec_eq_smul
    (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two, hφ]) hβ
  exact (pow_left_inj₀ (norm_nonneg _) hφ.le two_ne_zero).1 h.symm

/-- **`‖W₂‖₂ = √2`.** The weight matrix `W₂ = [[1, -1], [0, 0]]` has `ℓ²` operator norm `√2`:
`‖W₂ a‖² = (a₀ - a₁)² ≤ 2 ‖a‖²`, with equality at `a = (1, -1)`. -/
theorem l2_opNorm_eq_sqrt_two : ‖!![(1 : ℝ), -1; 0, 0]‖ = √2 := by
  have h : !![(1 : ℝ), -1; 0, 0] * !![(1 : ℝ), -1; 0, 0]ᴴ = single 0 0 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Real.sqrt_mul_self (norm_nonneg _), ← l2_opNorm_mul_conjTranspose_self, h,
    l2_opNorm_single, Real.norm_two]

/-- **The product Lipschitz bound.** The network `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` with
`W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]` is `√2 * φ`-Lipschitz on the Euclidean plane:
`√2 * φ = ‖W₂‖₂ * 1 * ‖W₁‖₂` is the product of the Lipschitz constants of its two affine layers
and its `1`-Lipschitz ReLU layer. -/
theorem lipschitzWith_sqrt_two_mul_goldenRatio :
    LipschitzWith (√2 * φ).toNNReal fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 (!![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q)) := by
  have h := (lipschitzWith_l2_opNNNorm_mulVec_add !![(1 : ℝ), -1; 0, 0] 0).comp
    ((Neuromanifold.lipschitzWith_withLpMap_reluActivation (p := PUnit.unit.{1})).comp
      (lipschitzWith_l2_opNNNorm_mulVec_add !![(1 : ℝ), 0; 1, 1] 0))
  have h0 : 0 ≤ √2 * φ := by positivity
  have hK : ‖!![(1 : ℝ), -1; 0, 0]‖₊ * (1 * ‖!![(1 : ℝ), 0; 1, 1]‖₊) = (√2 * φ).toNNReal := by
    ext
    simp [l2_opNorm_eq_sqrt_two, l2_opNorm_eq_goldenRatio, Real.coe_toNNReal _ h0]
  rw [hK] at h
  convert h using 2 with x
  simp only [Function.comp_apply, add_zero, WithLp.map, WithLp.ofLp_toLp]
  congr 2
  funext q
  rw [Neuromanifold.reluActivation_apply]

/-- **The certificate from the product bound.** The network `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` with
`W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]` predicts the class `0` on the open Euclidean
ball of radius `1 / (2 * φ)` about `(1, -1)`. This is the Lipschitz-margin certificate for the
margin `1` at `(1, -1)` and the product Lipschitz constant `√2 * φ`. -/
theorem certifiedOn_ball :
    CertifiedOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        !![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q))
      (ball (toLp 2 ![1, -1]) (1 / (2 * φ))) 0 := by
  have h := certifiedOn_ball_of_lipschitzWith (x := toLp 2 ![1, -1]) (i := 0) (ε := 1 / (2 * φ))
    lipschitzWith_sqrt_two_mul_goldenRatio one_pos ?gap ?radius
  · simpa only [WithLp.ofLp_toLp] using h
  case gap =>
    intro j hj
    obtain rfl := Fin.eq_one_of_ne_zero j hj
    norm_num [mulVec, dotProduct, Fin.sum_univ_two, PiLp.toLp_apply, WithLp.ofLp_toLp]
  case radius =>
    -- `√2 * (√2 * φ) * (1 / (2 * φ)) = 1`.
    rw [Real.coe_toNNReal _ (by positivity), ← mul_assoc, Real.mul_self_sqrt zero_le_two]
    exact (mul_one_div_cancel (by positivity)).le

/-- The radius `1 / (2 * φ)` of the product-bound certificate is strictly less than `1 / √2`. -/
theorem one_div_two_mul_goldenRatio_lt_one_div_sqrt_two : 1 / (2 * φ) < 1 / √2 := by
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [Real.one_lt_goldenRatio]

end TauCeti.Examples.ProductBound
