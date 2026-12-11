/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Regular perturbations of invertible linear equations

`ContinuousLinearEquiv.exists_hasStrictDerivAt_apply_add_smul_eq` solves
`T x + ε R(ε, x) = T x₀` near `ε = 0`, and computes the strict derivative of the solution.
Only strict differentiability of `R` at `(0, x₀)` is needed. This is useful when the perturbation
itself depends on a previously constructed, strictly differentiable solution.

The proof uses Mathlib's `HasStrictFDerivAt.implicitFunctionOfProdDomain`.
-/

public section

open Filter
open scoped Topology

namespace ContinuousLinearEquiv

/-- A regular perturbation of an invertible linear equation: if `T : X ≃L[𝕜] Y` and `R` is
strictly differentiable at `(0, x₀)` over a complete nontrivially normed field `𝕜`, the equation
`T x + ε R(ε, x) = T x₀` has a solution
`x = φ ε` for `ε` near `0`, with `φ 0 = x₀` and `φ' 0 = -T⁻¹ (R (0, x₀))`. -/
theorem exists_hasStrictDerivAt_apply_add_smul_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] (T : X ≃L[𝕜] Y) {R : 𝕜 × X → Y} {R' : 𝕜 × X →L[𝕜] Y} {x₀ : X}
    (hR : HasStrictFDerivAt R R' (0, x₀)) :
    ∃ φ : 𝕜 → X, φ 0 = x₀ ∧ HasStrictDerivAt φ (-T.symm (R (0, x₀))) 0 ∧
      ∀ᶠ ε in 𝓝 (0 : 𝕜), T (φ ε) + ε • R (ε, φ ε) = T x₀ := by
  have hG : HasStrictFDerivAt (fun p : 𝕜 × X ↦ T p.2 + p.1 • R p)
      ((T : X →L[𝕜] Y) ∘L ContinuousLinearMap.snd 𝕜 𝕜 X +
        ((0 : 𝕜) • R' + (ContinuousLinearMap.fst 𝕜 𝕜 X).smulRight (R (0, x₀)))) (0, x₀) :=
    (T.hasStrictFDerivAt.comp _ hasStrictFDerivAt_snd).add (hasStrictFDerivAt_fst.smul hR)
  have hinr : ((T : X →L[𝕜] Y) ∘L ContinuousLinearMap.snd 𝕜 𝕜 X +
      ((0 : 𝕜) • R' + (ContinuousLinearMap.fst 𝕜 𝕜 X).smulRight (R (0, x₀)))) ∘L
        ContinuousLinearMap.inr 𝕜 𝕜 X = T := by
    ext x
    simp
  have hinv := ContinuousLinearMap.isInvertible_equiv (f := T)
  rw [← hinr] at hinv
  refine ⟨hG.implicitFunctionOfProdDomain hinv, ?_, ?_, ?_⟩
  · exact (hG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  · have h := (hG.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasStrictDerivAt
    rw [hinr, ContinuousLinearMap.inverse_equiv] at h
    convert h using 1
    simp
  · filter_upwards [hG.eventually_apply_implicitFunctionOfProdDomain hinv] with ε hε
    simpa using hε

end ContinuousLinearEquiv
