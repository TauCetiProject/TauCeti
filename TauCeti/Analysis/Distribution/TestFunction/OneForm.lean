/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Test one-forms with a single component

Let `Ω` be an open set of a real inner product space `E` with an orthonormal basis `e`. A vector
valued test function `η` on `Ω` gives the test one-form `η ⊗ e k`, whose only component in the basis
`e` is the `k`-th, `η`. Testing an equation for one-forms with these gives the equation in
components.

## Main results

* `TestFunction.exists_orthonormalBasis_component`: the test one-form `η ⊗ e k`, with the components
  of its values and of its derivative.
-/

public section

open TopologicalSpace
open scoped Distributions

namespace TestFunction

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [Fintype ι] [DecidableEq ι] {Ω : Opens E} {n : ℕ∞}

/-- **Test one-forms with a single component.** For an orthonormal basis `e` and a test function `η`
there is a test one-form, `η ⊗ e k`, whose only component in the basis `e` is the `k`-th, `η`. -/
theorem exists_orthonormalBasis_component (hn : 1 ≤ n) (e : OrthonormalBasis ι ℝ E) (k : ι)
    (η : 𝓓^{n}(Ω, F)) :
    ∃ φ : 𝓓^{n}(Ω, E →L[ℝ] F), (∀ x j, φ x (e j) = if k = j then η x else 0) ∧
      ∀ x v j, fderiv ℝ (φ : E → E →L[ℝ] F) x v (e j) =
        if k = j then fderiv ℝ (η : E → F) x v else 0 := by
  let L : F →L[ℝ] E →L[ℝ] F := ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (innerSL ℝ (e k))
  have hL (y : F) (j : ι) : L y (e j) = if k = j then y else 0 := by
    simp [L, e.inner_eq_ite]
  refine ⟨postcompCLM (𝕜 := ℝ) L η, fun x j => ?_, fun x v j => ?_⟩
  · rw [postcompCLM_apply, Function.comp_apply, hL]
  · rw [fderiv_postcompCLM_apply hn, hL]

end TestFunction
