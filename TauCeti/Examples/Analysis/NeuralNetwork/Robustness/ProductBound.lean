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
import Mathlib.Tactic.NormNum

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
  have hsq := Real.goldenRatio_sq
  refine (pow_left_inj₀ (norm_nonneg _) hφ.le two_ne_zero).1 (le_antisymm ?_ ?_)
  · refine (l2_opNorm_sq_le_iff (sq_nonneg φ)).2 fun a ↦ ?_
    suffices h : a 0 ^ 2 + (a 0 + a 1) ^ 2 ≤ (φ + 1) * (a 0 ^ 2 + a 1 ^ 2) by
      simpa [Fin.sum_univ_two, mulVec, dotProduct] using h
    -- `φ² ‖a‖² - ‖W₁ a‖² = φ ((φ - 1) a₀ - a₁)²`, because `φ² = φ + 1`.
    have key : (φ + 1) * (a 0 ^ 2 + a 1 ^ 2) - (a 0 ^ 2 + (a 0 + a 1) ^ 2) =
        φ * ((φ - 1) * a 0 - a 1) ^ 2 := by
      linear_combination ((1 - φ) * a 0 ^ 2 + 2 * a 0 * a 1) * hsq
    nlinarith [mul_nonneg hφ.le (sq_nonneg ((φ - 1) * a 0 - a 1))]
  · -- At `a = (φ, 1)`, `‖W₁ a‖² = φ² + (φ + 1)² = φ² (φ² + 1)`.
    have h := sum_norm_sq_mulVec_le !![(1 : ℝ), 0; 1, 1] ![φ, 1]
    norm_num [Fin.sum_univ_two, mulVec, dotProduct] at h
    nlinarith

/-- **`‖W₂‖₂ = √2`.** The weight matrix `W₂ = [[1, -1], [0, 0]]` has `ℓ²` operator norm `√2`:
`‖W₂ a‖² = (a₀ - a₁)² ≤ 2 ‖a‖²`, with equality at `a = (1, -1)`. -/
theorem l2_opNorm_eq_sqrt_two : ‖!![(1 : ℝ), -1; 0, 0]‖ = √2 := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  refine le_antisymm ((l2_opNorm_sq_le_iff zero_le_two).2 fun a ↦ ?_) ?_
  · suffices h : (a 0 - a 1) ^ 2 ≤ 2 * (a 0 ^ 2 + a 1 ^ 2) by
      simpa [Fin.sum_univ_two, mulVec, dotProduct, ← sub_eq_add_neg] using h
    nlinarith [sq_nonneg (a 0 + a 1)]
  · -- At `a = (1, -1)`, `‖W₂ a‖² = 4 = 2 ‖a‖²`.
    have h := sum_norm_sq_mulVec_le !![(1 : ℝ), -1; 0, 0] ![1, -1]
    norm_num [Fin.sum_univ_two, mulVec, dotProduct] at h
    linarith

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
  have hK : ‖!![(1 : ℝ), -1; 0, 0]‖₊ * (1 * ‖!![(1 : ℝ), 0; 1, 1]‖₊) = (√2 * φ).toNNReal := by
    ext
    rw [one_mul, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, l2_opNorm_eq_sqrt_two,
      l2_opNorm_eq_goldenRatio, Real.coe_toNNReal _ (by positivity)]
  rw [hK] at h
  convert h using 1
  funext x
  simp only [Function.comp_apply, add_zero, WithLp.map]
  congr 2
  ext q
  simp

/-- **The certificate from the product bound.** The network `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` with
`W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]` predicts the class `0` on the open Euclidean
ball of radius `1 / (2 * φ)` about `(1, -1)`. This is the Lipschitz-margin certificate for the
margin `1` at `(1, -1)` and the product Lipschitz constant `√2 * φ`. -/
theorem certifiedOn_ball :
    CertifiedOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        !![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q))
      (ball (toLp 2 ![1, -1]) (1 / (2 * φ))) 0 := by
  refine certifiedOn_ball_of_lipschitzWith lipschitzWith_sqrt_two_mul_goldenRatio one_pos
    (fun j hj ↦ ?_) ?_
  · obtain rfl := Fin.eq_one_of_ne_zero j hj
    norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · -- `√2 * (√2 * φ) * (1 / (2 * φ)) = 1`.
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
