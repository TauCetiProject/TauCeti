/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
public import TauCeti.Geometry.Neuromanifold.Activation
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Lipschitz constants of coordinatewise activation layers

A coordinatewise activation `x ↦ (σ (x i))_i` of a `K`-Lipschitz scalar function `σ` on a finite
coordinate type is `K`-Lipschitz for the maximum (sup) metric and for every `ℓ^q` metric with
`1 ≤ q`, in particular on Euclidean space. Together with the operator-norm Lipschitz constants of
affine layers, these give layerwise Lipschitz constants of a multilayer perceptron, as in
Szegedy et al., §4.3.

## Main declarations

* `TauCeti.Neuromanifold.lipschitzWith_activation` and
  `TauCeti.Neuromanifold.lipschitzWith_withLpMap_activation`: the layer `activation σ` is
  `K`-Lipschitz for the sup metric and for every `ℓ^q` metric with `1 ≤ q`, when `σ` is.
* `TauCeti.Neuromanifold.lipschitzWith_reluActivation`,
  `TauCeti.Neuromanifold.lipschitzWith_withLpMap_reluActivation`,
  `TauCeti.Neuromanifold.lipschitzWith_tanhActivation` and
  `TauCeti.Neuromanifold.lipschitzWith_withLpMap_tanhActivation`: the ReLU and hyperbolic tangent
  layers are `1`-Lipschitz in the same metrics.

## References

* C. Szegedy, W. Zaremba, I. Sutskever, J. Bruna, D. Erhan, I. Goodfellow and R. Fergus,
  *Intriguing properties of neural networks*, ICLR 2014, arXiv:1312.6199, §4.3, for the
  layerwise Lipschitz bounds.
-/

public section

open scoped NNReal ENNReal

namespace TauCeti.Neuromanifold

variable {ι K K' : Type*} [Fintype ι] {p : PUnit}

section General

variable [PseudoEMetricSpace K] [PseudoEMetricSpace K'] {k : ℝ≥0} {σ : K → K'}

/-- The coordinatewise activation `x ↦ (σ (x i))_i` of a `k`-Lipschitz map `σ` is `k`-Lipschitz
for the sup metric. -/
theorem lipschitzWith_activation (hσ : LipschitzWith k σ) :
    LipschitzWith k (activation σ p : (ι → K) → ι → K') := by
  rw [activation_def]
  exact LipschitzWith.piMap fun _ ↦ hσ

/-- The coordinatewise activation `x ↦ (σ (x i))_i` of a `k`-Lipschitz map `σ` is `k`-Lipschitz
for every `ℓ^q` metric with `1 ≤ q`, in particular on `EuclideanSpace ℝ ι` when `σ : ℝ → ℝ`. -/
theorem lipschitzWith_withLpMap_activation {q : ℝ≥0∞} [Fact (1 ≤ q)] (hσ : LipschitzWith k σ) :
    LipschitzWith k
      (WithLp.map q (activation σ p) : PiLp q (fun _ : ι ↦ K) → PiLp q fun _ : ι ↦ K') := by
  rw [activation_def]
  exact LipschitzWith.withLpPiMap fun _ ↦ hσ

end General

/-- The ReLU layer `x ↦ (max 0 (x i))_i` is `1`-Lipschitz for the maximum norm. -/
theorem lipschitzWith_reluActivation : LipschitzWith 1 (reluActivation p : (ι → ℝ) → ι → ℝ) :=
  reluActivation_def (ι := ι) ▸ lipschitzWith_activation (LipschitzWith.id.const_max 0)

/-- The ReLU layer `x ↦ (max 0 (x i))_i` is `1`-Lipschitz for every `ℓ^q` norm with `1 ≤ q`, in
particular on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_withLpMap_reluActivation {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    LipschitzWith 1
      (WithLp.map q (reluActivation p) : PiLp q (fun _ : ι ↦ ℝ) → PiLp q fun _ : ι ↦ ℝ) :=
  reluActivation_def (ι := ι) ▸ lipschitzWith_withLpMap_activation (LipschitzWith.id.const_max 0)

/-- The hyperbolic tangent layer `x ↦ (tanh (x i))_i` is `1`-Lipschitz for the maximum norm. -/
theorem lipschitzWith_tanhActivation : LipschitzWith 1 (tanhActivation p : (ι → ℝ) → ι → ℝ) :=
  tanhActivation_def (ι := ι) ▸ lipschitzWith_activation Real.lipschitzWith_tanh

/-- The hyperbolic tangent layer `x ↦ (tanh (x i))_i` is `1`-Lipschitz for every `ℓ^q` norm with
`1 ≤ q`, in particular on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_withLpMap_tanhActivation {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    LipschitzWith 1
      (WithLp.map q (tanhActivation p) : PiLp q (fun _ : ι ↦ ℝ) → PiLp q fun _ : ι ↦ ℝ) :=
  tanhActivation_def (ι := ι) ▸ lipschitzWith_withLpMap_activation Real.lipschitzWith_tanh

/-- The scalar ReLU is not `k`-Lipschitz for any `k < 1`: it moves `0` to `1` when its input
moves from `0` to `1`. So the constant `1` of the ReLU layer is optimal when `ι` is nonempty. -/
example {k : ℝ≥0} (h : LipschitzWith k fun t : ℝ ↦ max 0 t) : 1 ≤ k := by
  simpa using h.dist_le_mul 1 0

end TauCeti.Neuromanifold
