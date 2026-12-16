/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.NeuralNetwork.Robustness.Crown
public import TauCeti.Examples.Analysis.NeuralNetwork.Robustness.IntervalBound
public import TauCeti.Examples.Analysis.NeuralNetwork.Robustness.LipSDP
public import TauCeti.Examples.Analysis.NeuralNetwork.Robustness.ProductBound

/-!
# Comparing the certified radii of a two-neuron ReLU network

Let `f = spec.realize params` be the network `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` of
`TauCeti.Examples.ExactRadius`, with `W₁ = [[1, 0], [1, 1]]`, `W₂ = [[1, -1], [0, 0]]` and zero
biases. At `x₀ = (1, -1)` its logits are `(1, 0)`, so it predicts the class `0` with margin `1`,
and its certified radius at `x₀` is `1`, for the Euclidean norm and for the sup norm on inputs
alike (`TauCeti.Examples.ExactRadius.certifiedRadius_ofLp_center`,
`TauCeti.Examples.ExactRadius.certifiedRadius_center`). This file compares the exact radius with
the radii certified by the four methods worked out for the same network.

For the Euclidean norm on inputs:

* the product `‖W₂‖₂ * 1 * ‖W₁‖₂ = √2 * φ` of the Lipschitz constants of the layers, with the
  Lipschitz-margin certificate, certifies the open ball of radius `1 / (2 * φ)`
  (`TauCeti.Examples.ProductBound.certifiedOn_ball`);
* LipSDP shows that the gap `x ↦ f x 0 - f x 1` is `√2`-Lipschitz, and certifies the open ball of
  radius `1 / √2` (`TauCeti.Examples.LipSDP.certifiedOn_ball`). No feasible point of the per-pair
  LipSDP condition gives a smaller constant
  (`TauCeti.Examples.LipSDP.isLeast_setOf_posSemidef_lipSDPMatrix`).

The least Lipschitz constant of `f` between Euclidean planes is `√2`, which LipSDP attains, so
the product constant `√2 * φ` is not the least Lipschitz constant of `f`.

For the sup norm on inputs, with boxes `Set.Icc (x₀ - ε) (x₀ + ε)`:

* the specification-layer interval bound on the gap is `1 - 3ε` for `0 ≤ ε ≤ 1`, so interval
  bound propagation certifies the box of radius `ε` exactly when `ε < 1 / 3`
  (`TauCeti.Examples.IntervalBound.ibpGapBounds_params_center_pos_iff`);
* the CROWN lower bound of the gap has least value `1 - 2ε` on the box for `0 < ε ≤ 1`, so it
  certifies the box of radius `ε` for `ε < 1 / 2` and fails for `1 / 2 ≤ ε ≤ 1`
  (`TauCeti.Examples.Crown.certifiedOn_Icc`, `TauCeti.Examples.Crown.isLeast_crownBound`).

So the certified radii are `1 / (2 * φ) < 1 / √2 < 1` in the Euclidean norm and
`1 / 3 < 1 / 2 < 1` in the sup norm: in each norm the second method strictly improves on the
first, and both fall strictly short of the exact radius.

## Main declarations

* `TauCeti.Examples.Comparison.isLeast_setOf_lipschitzWith_realize_params`: the least Lipschitz
  constant of `f` between Euclidean planes is `√2`.
* `TauCeti.Examples.Comparison.not_isLeast_setOf_lipschitzWith_sqrt_two_mul_goldenRatio`: the
  product constant `√2 * φ` is not the least one.
* `TauCeti.Examples.Comparison.one_div_sqrt_two_mul_l2_opNorm_mul_l2_opNorm`: the product-bound
  radius `1 / (√2 * (‖W₂‖₂ * ‖W₁‖₂))` is `1 / (2 * φ)`.
* `TauCeti.Examples.Comparison.sSup_image_one_div_sqrt_setOf_posSemidef_lipSDPMatrix`: the radii
  `1 / √ρ` given by the feasible points `ρ` of the per-pair LipSDP condition have supremum
  `1 / √2`.
* `TauCeti.Examples.Comparison.ofReal_lt_ofReal_lt_certifiedRadius_ofLp_center`: the Euclidean
  radii `1 / (2 * φ) < 1 / √2 <` the certified radius at `x₀`.
* `TauCeti.Examples.Comparison.sSup_setOf_ibpGapBounds_pos`,
  `TauCeti.Examples.Comparison.sSup_setOf_crownBound_pos`: the radii certified by interval bound
  propagation and by CROWN have suprema `1 / 3` and `1 / 2`.
* `TauCeti.Examples.Comparison.ofReal_lt_ofReal_lt_certifiedRadius_center`: the sup-norm radii
  `1 / 3 < 1 / 2 <` the certified radius at `x₀`.

## References

* C. Szegedy et al., *Intriguing properties of neural networks*, ICLR 2014, arXiv:1312.6199, §4.3,
  for the product of layerwise operator norms.
* M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas, *Efficient and accurate
  estimation of Lipschitz constants for deep neural networks*, NeurIPS 2019, arXiv:1906.04893, for
  LipSDP.
* S. Gowal et al., *On the effectiveness of interval bound propagation for training verifiably
  robust models*, 2018, arXiv:1810.12715, for interval bound propagation.
* H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
  robustness certification with general activation functions*, NeurIPS 2018, arXiv:1811.00866,
  for CROWN.
-/

public section

open Matrix WithLp
open scoped NNReal goldenRatio Matrix.Norms.L2Operator

namespace TauCeti.Examples.Comparison

open ExactRadius

/-! ### The Euclidean norm -/

/-- **The least Lipschitz constant.** The least `K` for which the network `spec.realize params`,
`x ↦ W₂ *ᵥ relu (W₁ *ᵥ x)` with `W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]`, is
`K`-Lipschitz between Euclidean planes is `√2`. -/
theorem isLeast_setOf_lipschitzWith_realize_params :
    IsLeast {K : ℝ≥0 | LipschitzWith K fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 (spec.realize params (ofLp x))} (NNReal.sqrt 2) := by
  simpa only [realize_params_eq_mulVec] using LipSDP.isLeast_setOf_lipschitzWith_logits

/-- **The product constant is not the least.** The network `spec.realize params`,
`x ↦ W₂ *ᵥ relu (W₁ *ᵥ x)` with `W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]`, is
`√2 * φ`-Lipschitz between Euclidean planes, `√2 * φ = ‖W₂‖₂ * ‖W₁‖₂` being the product of the
Lipschitz constants of its layers
(`TauCeti.Examples.ProductBound.lipschitzWith_sqrt_two_mul_goldenRatio`). This constant is not the
least one, which is `√2`. -/
theorem not_isLeast_setOf_lipschitzWith_sqrt_two_mul_goldenRatio :
    ¬ IsLeast {K : ℝ≥0 | LipschitzWith K fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 (spec.realize params (ofLp x))} (√2 * φ).toNNReal := by
  intro h
  have h₂ := congrArg ((↑) : ℝ≥0 → ℝ) (h.unique isLeast_setOf_lipschitzWith_realize_params)
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_sqrt, NNReal.coe_ofNat] at h₂
  -- `√2 * φ = √2` would force `φ = 1`.
  have h1 : φ = 1 := by
    have := Real.sqrt_pos.2 (zero_lt_two : (0 : ℝ) < 2)
    nlinarith
  exact Real.one_lt_goldenRatio.ne' h1

/-- **The product-bound radius.** The Lipschitz-margin certificate with the product
`‖W₂‖₂ * ‖W₁‖₂` of the Lipschitz constants of the layers, for the margin `1` at `(1, -1)`,
certifies the radius `1 / (√2 * (‖W₂‖₂ * ‖W₁‖₂))`
(`TauCeti.Examples.ProductBound.certifiedOn_ball`). For `W₁ = [[1, 0], [1, 1]]` and
`W₂ = [[1, -1], [0, 0]]` it is `1 / (2 * φ)`. -/
theorem one_div_sqrt_two_mul_l2_opNorm_mul_l2_opNorm :
    1 / (√2 * (‖!![(1 : ℝ), -1; 0, 0]‖ * ‖!![(1 : ℝ), 0; 1, 1]‖)) = 1 / (2 * φ) := by
  rw [ProductBound.l2_opNorm_eq_sqrt_two, ProductBound.l2_opNorm_eq_goldenRatio, ← mul_assoc,
    Real.mul_self_sqrt zero_le_two]

/-- **The LipSDP radius.** A feasible point `ρ` of the per-pair LipSDP condition for the gap
`x ↦ f x 0 - f x 1` of the network, with `W₁ = [[1, 0], [1, 1]]`, the output row `(1, -1)` and the
ReLU parameters `α = 0`, `β = 1`, makes the gap `√ρ`-Lipschitz
(`TauCeti.lipschitzWith_gap_of_posSemidef_lipSDPMatrix`), so for the margin `1` at `(1, -1)` the
per-pair Lipschitz-margin certificate gives the radius `1 / √ρ`. The supremum of these radii is
`1 / √2`, attained at `ρ = 2` (`TauCeti.Examples.LipSDP.certifiedOn_ball`). -/
theorem sSup_image_one_div_sqrt_setOf_posSemidef_lipSDPMatrix :
    sSup ((fun ρ : ℝ ↦ 1 / √ρ) '' {ρ : ℝ | ∃ t : Fin 2 → ℝ,
      (lipSDPMatrix !![(1 : ℝ), 0; 1, 1] (replicateRow Unit ![(1 : ℝ), -1]) 0 1 ρ t).PosSemidef}) =
      1 / √2 := by
  obtain ⟨h₂, hle⟩ := LipSDP.isLeast_setOf_posSemidef_lipSDPMatrix
  refine IsGreatest.csSup_eq ⟨⟨2, h₂, rfl⟩, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (hle hρ))

/-- **The Euclidean radii.** For the network `spec.realize params` at `(1, -1)` with the Euclidean
norm on inputs, the radius `1 / (2 * φ)` certified by the product bound
(`TauCeti.Examples.Comparison.one_div_sqrt_two_mul_l2_opNorm_mul_l2_opNorm`) is less than the
radius `1 / √2` certified by LipSDP
(`TauCeti.Examples.Comparison.sSup_image_one_div_sqrt_setOf_posSemidef_lipSDPMatrix`), which is
less than the certified radius `1`. -/
theorem ofReal_lt_ofReal_lt_certifiedRadius_ofLp_center :
    ENNReal.ofReal (1 / (2 * φ)) < ENNReal.ofReal (1 / √2) ∧
      ENNReal.ofReal (1 / √2) <
        certifiedRadius (fun x : EuclideanSpace ℝ (Fin 2) ↦ spec.realize params (ofLp x))
          (toLp 2 center) 0 := by
  rw [certifiedRadius_ofLp_center]
  refine ⟨(ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    ProductBound.one_div_two_mul_goldenRatio_lt_one_div_sqrt_two, ?_⟩
  rw [ENNReal.ofReal_lt_one, div_lt_one (by positivity), Real.lt_sqrt zero_le_one]
  norm_num

/-! ### The sup norm -/

/-- **The interval radius.** The specification-layer interval bound on the gap `f x 0 - f x 1`
over the box of radius `ε` about `(1, -1)` is positive exactly when `ε < 1 / 3`
(`TauCeti.Examples.IntervalBound.ibpGapBounds_params_center_pos_iff`), so the supremum of the
radii certified by interval bound propagation is `1 / 3`. -/
theorem sSup_setOf_ibpGapBounds_pos :
    sSup {ε : ℝ | 0 < spec.ibpGapBounds params (center - Function.const _ ε)
      (center + Function.const _ ε) 0 1} = 1 / 3 := by
  have h : {ε : ℝ | 0 < spec.ibpGapBounds params (center - Function.const _ ε)
      (center + Function.const _ ε) 0 1} = Set.Iio (1 / 3) :=
    Set.ext fun _ ↦ IntervalBound.ibpGapBounds_params_center_pos_iff
  rw [h, csSup_Iio]

/-- **The CROWN radius.** For `0 < ε ≤ 1` and any lower slopes `α`, the CROWN lower bound of the
gap `f x 0 - f x 1`, computed from the interval bounds of the pre-activations on the box of
radius `ε` about `(1, -1)`, is positive on the whole box exactly when `ε < 1 / 2`: its least value
there is `1 - 2ε` (`TauCeti.Examples.Crown.isLeast_crownBound`). So the supremum of these radii is
`1 / 2`. -/
theorem sSup_setOf_crownBound_pos (α : Fin 2 → ℝ) :
    sSup {ε : ℝ | ε ∈ Set.Ioc 0 1 ∧
      ∀ x ∈ Set.Icc (center - Function.const _ ε) (center + Function.const _ ε),
        0 < (crownBound !![1, 0; 1, 1] 0 !![1, -1; 0, 0] 0 (Pi.single 0 1 - Pi.single 1 1)
          (ibpAffine !![1, 0; 1, 1] 0 (center - Function.const _ ε)
            (center + Function.const _ ε)).1
          (ibpAffine !![1, 0; 1, 1] 0 (center - Function.const _ ε)
            (center + Function.const _ ε)).2 α).1 ⬝ᵥ x +
        (crownBound !![1, 0; 1, 1] 0 !![1, -1; 0, 0] 0 (Pi.single 0 1 - Pi.single 1 1)
          (ibpAffine !![1, 0; 1, 1] 0 (center - Function.const _ ε)
            (center + Function.const _ ε)).1
          (ibpAffine !![1, 0; 1, 1] 0 (center - Function.const _ ε)
            (center + Function.const _ ε)).2 α).2} = 1 / 2 := by
  convert csSup_Ioo (show (0 : ℝ) < 1 / 2 by norm_num) using 2
  have hc : center = ![1, -1] := by
    ext p
    fin_cases p <;> simp
  ext ε
  simp only [hc, Crown.ibpAffine_eq, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo]
  refine ⟨fun ⟨⟨hε, hε₁⟩, hpos⟩ ↦ ⟨hε, ?_⟩, fun ⟨hε, hε₂⟩ ↦
    ⟨⟨hε, hε₂.le.trans (by norm_num)⟩, fun x hx ↦ ?_⟩⟩
  · -- The least value `1 - 2ε` of the lower bound on the box is attained, so it is positive.
    obtain ⟨⟨x, hx, hxε⟩, -⟩ := Crown.isLeast_crownBound hε hε₁ α
    linarith [hpos x hx]
  · have h := (Crown.isLeast_crownBound hε (hε₂.le.trans (by norm_num)) α).2 ⟨x, hx, rfl⟩
    linarith [hε₂]

/-- **The sup-norm radii.** For the network `spec.realize params` at `(1, -1)` with the sup norm on
inputs, the radius `1 / 3` certified by interval bound propagation
(`TauCeti.Examples.Comparison.sSup_setOf_ibpGapBounds_pos`) is less than the radius `1 / 2`
certified by CROWN (`TauCeti.Examples.Comparison.sSup_setOf_crownBound_pos`), which is less than
the certified radius `1`. -/
theorem ofReal_lt_ofReal_lt_certifiedRadius_center :
    ENNReal.ofReal (1 / 3) < ENNReal.ofReal (1 / 2) ∧
      ENNReal.ofReal (1 / 2) < certifiedRadius (spec.realize params) center 0 := by
  rw [certifiedRadius_center, ENNReal.ofReal_lt_ofReal_iff (by norm_num), ENNReal.ofReal_lt_one]
  norm_num

end TauCeti.Examples.Comparison
