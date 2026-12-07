/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Critical points along one-parameter groups

Let `S` be a nonempty compact subset of a complete real normed algebra `A`, and `φ` a continuous
linear functional on `A`. Suppose that `S` is stable under left multiplication by the
one-parameter groups `exp (s • D)`, `s ∈ ℝ`, of the elements `D` of some set `𝒟`. A maximizer `u`
of `φ` on `S` is then a critical point along each of these one-parameter groups: the function
`s ↦ φ (exp (s • D) * u)` has a maximum at `s = 0`, where its derivative is `φ (D * u)`. So
`φ (D * u) = 0` for every `D ∈ 𝒟`.

This is the first-order step of the nearest-point arguments on orbits of compact groups. For
example, with `A` the operators on a real inner product space, `S` a compact group of unitary
operators, `𝒟` the skew-adjoint operators whose one-parameter groups lie in `S`, and
`φ T = ⟪H, T Y⟫`, the maximizer moves `Y` to a point of the orbit `S Y` closest to `H`, and the
conclusion `⟪H, D (u Y)⟫ = 0` says that the orbit is orthogonal to `H` there. This is how one
shows that the maximal abelian subspaces of the `-1`-eigenspace of a Cartan involution are
conjugate.

## Main results

* `IsCompact.exists_mem_forall_apply_mul_eq_zero`: a maximizer of `φ` on `S` satisfies
  `φ (D * u) = 0` for every `D ∈ 𝒟`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, proof of Theorem 6.51.
-/

public section

open NormedSpace

/-- **A maximizer on a compact set stable under one-parameter groups is critical along them.** If
a nonempty compact subset `S` of a complete real normed algebra is stable under left
multiplication by `exp (s • D)` for every `s ∈ ℝ` and every `D ∈ 𝒟`, then some `u ∈ S`, a
maximizer of the continuous linear functional `φ` on `S`, satisfies `φ (D * u) = 0` for every
`D ∈ 𝒟`. -/
theorem IsCompact.exists_mem_forall_apply_mul_eq_zero {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {S : Set A} (hS : IsCompact S) (hS₀ : S.Nonempty)
    (φ : A →L[ℝ] ℝ) {𝒟 : Set A} (h𝒟 : ∀ D ∈ 𝒟, ∀ s : ℝ, ∀ T ∈ S, exp (s • D) * T ∈ S) :
    ∃ u ∈ S, ∀ D ∈ 𝒟, φ (D * u) = 0 := by
  obtain ⟨u, huS, hu⟩ := hS.exists_isMaxOn hS₀ φ.continuous.continuousOn
  refine ⟨u, huS, fun D hD ↦ ?_⟩
  -- `s ↦ φ (exp (s • D) * u)` has derivative `φ (D * u)` at `0`, where it is maximal.
  have hderiv : HasDerivAt (fun s : ℝ ↦ φ (exp (s • D) * u)) (φ (D * u)) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) φ.hasFDerivAt
      ((hasDerivAt_exp_smul_const D (0 : ℝ)).mul_const u)
    rwa [zero_smul, exp_zero, one_mul] at h
  refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s ↦ ?_) hderiv
  simpa only [zero_smul, exp_zero, one_mul] using isMaxOn_iff.mp hu _ (h𝒟 D hD s u huS)
