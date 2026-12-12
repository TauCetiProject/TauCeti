/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Critical points along one-parameter groups

Let `A` be a complete real normed algebra, `f : A → ℝ` a function with derivative `f'` at `u`,
and `S` a subset of `A` on which `f` is maximal at `u`. If the one-parameter group `exp (s • D)`,
`s ∈ ℝ`, moves `u` inside `S` by left multiplication, then `u` is a critical point of `f` along
it: the function `s ↦ f (exp (s • D) * u)` has a maximum at `s = 0`, where its derivative is
`f' (D * u)`. So `f' (D * u) = 0`.

This is the first-order step of the nearest-point arguments on orbits of compact groups. For
example, with `A` the operators on a real inner product space, `S` a compact group of unitary
operators, `D` a skew-adjoint operator whose one-parameter group lies in `S`, and
`f T = ⟪H, T Y⟫`, a maximizer `u` of `f` on `S` moves `Y` to a point of the orbit `S Y` closest to
`H`, and the conclusion `⟪H, D (u Y)⟫ = 0` says that the orbit is orthogonal to `H` there. This is
how one shows that the maximal abelian subspaces of the `-1`-eigenspace of a Cartan involution are
conjugate.

## Main results

* `IsMaxOn.hasFDerivAt_apply_mul_eq_zero`: a maximizer `u` of `f` on `S` with
  `exp (s • D) * u ∈ S` for every `s ∈ ℝ` satisfies `f' (D * u) = 0`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, proof of Theorem 6.51.
-/

public section

open NormedSpace

/-- **A maximizer is critical along one-parameter groups that stay in the set.** If `f` has
derivative `f'` at a maximizer `u` of `f` on a subset `S` of a complete real normed algebra, and
`exp (s • D) * u ∈ S` for every `s ∈ ℝ`, then `f' (D * u) = 0`. -/
theorem IsMaxOn.hasFDerivAt_apply_mul_eq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {f : A → ℝ} {f' : A →L[ℝ] ℝ} {S : Set A} {u D : A} (hu : IsMaxOn f S u)
    (hf : HasFDerivAt f f' u) (hD : ∀ s : ℝ, exp (s • D) * u ∈ S) : f' (D * u) = 0 := by
  -- `s ↦ f (exp (s • D) * u)` has derivative `f' (D * u)` at `0`, where it is maximal.
  have hderiv : HasDerivAt (fun s : ℝ ↦ f (exp (s • D) * u)) (f' (D * u)) 0 := by
    have h := hf.comp_hasDerivAt_of_eq 0 ((hasDerivAt_exp_smul_const D (0 : ℝ)).mul_const u)
      (by rw [zero_smul, exp_zero, one_mul])
    rwa [zero_smul, exp_zero, one_mul] at h
  refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s ↦ ?_) hderiv
  simpa only [zero_smul, exp_zero, one_mul] using isMaxOn_iff.mp hu _ (hD s)
