/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.Distribution.TestFunction.DivergenceForm
import TauCeti.Analysis.Distribution.LineDeriv

/-!
# The transpose of a divergence-form operator on distributions

Let `b i` be finitely many vectors of a real normed space `E` and let `a i j` and `V` be real
functions, with every `a i j` smooth. This file computes the transpose of the operator

`L φ = -∑ i, ∂_{b i} (∑ j, a i j • ∂_{b j} φ) + V • φ`

(`TestFunction.divergenceFormCLM`) on distributions, as a sum of terms of orders two, one and zero.

## Main results

* `Distribution.apply_divergenceFormCLM`: the formula for `T (L φ)`.
-/

public section

open LineDeriv TopologicalSpace
open scoped ContDiff Distributions

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {ι : Type*} [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- For smooth `a i j`, the transpose of the divergence-form operator
`L φ = -∑ i, ∂_{b i} (∑ j, a i j ∂_{b j} φ) + V φ` on test functions is
`T ↦ -(∑ i, ∑ j, a i j ∂_{b j} ∂_{b i} T + ∑ i, ∑ j, (∂_{b j} (a i j)) ∂_{b i} T) + V T`. -/
theorem apply_divergenceFormCLM (b : ι → E) {a : ι → ι → E → ℝ}
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (V : E → ℝ) (T : 𝓓'(Ω, F)) (φ : 𝓓(Ω, ℝ)) :
    T (TestFunction.divergenceFormCLM Ω b a V φ) =
      -(∑ i, ∑ j, smulLeftCLM Ω F ⊤ (a i j) (∂_{b j} (∂_{b i} T)) φ +
        ∑ i, ∑ j, smulLeftCLM Ω F ⊤ (fun x ↦ fderiv ℝ (a i j) x (b j)) (∂_{b i} T) φ) +
      smulLeftCLM Ω F ⊤ V T φ := by
  simp only [TestFunction.divergenceFormCLM_apply, lineDerivOp_sum, map_add, map_neg, map_sum,
    apply_lineDerivOp_smulLeftCLM_lineDerivOp (ha _ _), Finset.sum_add_distrib,
    smulLeftCLM_apply_apply (F := F) (g := V)]

end Distribution
