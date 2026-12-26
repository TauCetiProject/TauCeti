/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# The product rule for test functions

For a smooth function `g` and a test function `φ`, the product rule
`∂_v (g φ) = g ∂_v φ + (∂_v g) φ` holds as an equality of test functions, with the products given by
Mathlib's continuous linear map `TestFunction.smulLeftCLM`. In this form it can be used under a
distribution. The pointwise statement is `TestFunction.lineDerivOp_smulLeftCLM_apply`.

## Main results

* `TestFunction.lineDerivOp_smulLeftCLM`: the product rule.
-/

public section

open LineDeriv TopologicalSpace
open scoped ContDiff Distributions

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- **The product rule for `TestFunction.smulLeftCLM`**, as an equality of test functions: for a
smooth `g`, `∂_v (g φ) = g ∂_v φ + (∂_v g) φ`. -/
theorem lineDerivOp_smulLeftCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] {g : E → 𝕜} (hg : ContDiff ℝ ∞ g)
    (φ : 𝓓(Ω, F)) (v : E) :
    ∂_{v} (smulLeftCLM Ω F ⊤ g φ) =
      smulLeftCLM Ω F ⊤ g (∂_{v} φ) + smulLeftCLM Ω F ⊤ (fun x ↦ fderiv ℝ g x v) φ := by
  have hdg : ContDiff ℝ ∞ fun x ↦ fderiv ℝ g x v :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  ext x
  rw [lineDerivOp_smulLeftCLM_apply hg, add_apply, smulLeftCLM_apply_apply (n := ⊤) hg,
    smulLeftCLM_apply_apply (n := ⊤) hdg]

end TestFunction
