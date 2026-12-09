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

/-- A regular perturbation of an invertible linear equation: if `T : X ≃L[ℝ] Y` and `R` is
strictly differentiable at `(0, x₀)`, the equation `T x + ε R(ε, x) = T x₀` has a solution
`x = φ ε` for `ε` near `0`, with `φ 0 = x₀` and `φ' 0 = -T⁻¹ (R (0, x₀))`. -/
theorem exists_hasStrictDerivAt_apply_add_smul_eq {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (T : X ≃L[ℝ] Y) {R : ℝ × X → Y} {R' : ℝ × X →L[ℝ] Y} {x₀ : X}
    (hR : HasStrictFDerivAt R R' (0, x₀)) :
    ∃ φ : ℝ → X, φ 0 = x₀ ∧ HasStrictDerivAt φ (-T.symm (R (0, x₀))) 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), T (φ ε) + ε • R (ε, φ ε) = T x₀ := by
  have hG : HasStrictFDerivAt (fun p : ℝ × X ↦ T p.2 + p.1 • R p)
      ((T : X →L[ℝ] Y) ∘L ContinuousLinearMap.snd ℝ ℝ X +
        ((0 : ℝ) • R' + (ContinuousLinearMap.fst ℝ ℝ X).smulRight (R (0, x₀)))) (0, x₀) :=
    (T.hasStrictFDerivAt.comp _ hasStrictFDerivAt_snd).add (hasStrictFDerivAt_fst.smul hR)
  have hinr : ((T : X →L[ℝ] Y) ∘L ContinuousLinearMap.snd ℝ ℝ X +
      ((0 : ℝ) • R' + (ContinuousLinearMap.fst ℝ ℝ X).smulRight (R (0, x₀)))) ∘L
        ContinuousLinearMap.inr ℝ ℝ X = T := by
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
