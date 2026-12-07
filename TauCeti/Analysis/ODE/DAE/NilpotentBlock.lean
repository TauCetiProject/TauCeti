/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The nilpotent block of a linear differential-algebraic equation

In Weierstrass form, a linear constant-coefficient differential-algebraic equation
`B u' + A u = d` with a regular pencil splits into an ordinary differential equation
`y' + C y = d₁` and an algebraic part `N w' + w = δ` with `N` nilpotent. This file solves the
algebraic part: if `N ^ ν = 0`, the differentiable solutions are exactly the single curve

`w = ∑_{i < ν} (-N) ^ i δ^(i)`,

so the algebraic part has no free initial data and its solution involves `ν - 1` derivatives
of the right-hand side.

## Main results

* `TauCeti.eq_zero_of_forall_clm_apply_deriv_add_eq_zero`: the homogeneous equation
  `N w' + w = 0` has only the zero differentiable solution.
* `TauCeti.clm_apply_deriv_add_eq_of_pow_eq_zero`: the curve `∑_{i < ν} (-N) ^ i δ^(i)` solves
  `N w' + w = δ`.
* `TauCeti.forall_clm_apply_deriv_add_eq_iff`: a differentiable curve solves `N w' + w = δ`
  if and only if it is that curve, for a continuous linear map `N` on a normed space.
* `TauCeti.forall_mulVec_deriv_add_eq_iff`: the same characterisation for a nilpotent square
  matrix acting on `ι → 𝕜` by `Matrix.mulVec`.

The regularity asked of `δ` is that `iteratedDeriv i δ` be differentiable for `i < ν`, which
follows from `ContDiff 𝕜 ν δ` by `ContDiff.differentiable_iteratedDeriv`.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Section VII.1, (1.6)–(1.7) and the
  text after them, pp. 453–454.
* P. Kunkel and V. Mehrmann, *Differential-Algebraic Equations: Analysis and Numerical
  Solution*, 2nd ed., EMS Press, 2024, Lemma 2.1.8, p. 17 (in the sign convention
  `N x' = x + f`).
-/

public section

open Finset

open scoped Matrix

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- One downward step for the homogeneous equation: if `N ^ (k + 1)` kills every value of a
differentiable solution of `N e' + e = 0`, so does `N ^ k`. -/
private theorem pow_apply_eq_zero_of_pow_succ_apply_eq_zero {N : E →L[𝕜] E} {e : 𝕜 → E}
    (he : Differentiable 𝕜 e) (heq : ∀ t, N (deriv e t) + e t = 0) {k : ℕ}
    (hk : ∀ t, (N ^ (k + 1)) (e t) = 0) (t : 𝕜) : (N ^ k) (e t) = 0 := by
  have hderiv : HasDerivAt (fun s ↦ (N ^ (k + 1)) (e s)) ((N ^ (k + 1)) (deriv e t)) t :=
    HasFDerivAt.comp_hasDerivAt t (N ^ (k + 1)).hasFDerivAt (he t).hasDerivAt
  have hzero : (N ^ (k + 1)) (deriv e t) = 0 := by
    simpa [hk] using hderiv.deriv.symm
  have h := congrArg (N ^ k) (heq t)
  rwa [map_add, map_zero, ← mul_apply_eq_comp, ← pow_succ, hzero, zero_add] at h

/-- The homogeneous algebraic equation `N e' + e = 0` with `N ^ ν = 0` has no nonzero
differentiable solution. -/
theorem eq_zero_of_forall_clm_apply_deriv_add_eq_zero {ν : ℕ} {N : E →L[𝕜] E}
    (hN : N ^ ν = 0) {e : 𝕜 → E} (he : Differentiable 𝕜 e)
    (heq : ∀ t, N (deriv e t) + e t = 0) (t : 𝕜) : e t = 0 := by
  -- Descend from `N ^ ν = 0` to `N ^ 0 = 1`, one power at a time.
  have key : ∀ j t, (N ^ (ν - j)) (e t) = 0 := by
    intro j
    induction j with
    | zero => simp [hN]
    | succ j ih =>
      rcases lt_or_ge j ν with hj | hj
      · rw [show ν - j = ν - (j + 1) + 1 by omega] at ih
        exact pow_apply_eq_zero_of_pow_succ_apply_eq_zero he heq ih
      · rwa [show ν - (j + 1) = ν - j by omega]
  simpa using key ν t

/-- The derivative of the curve `∑_{i < ν} (-N) ^ i δ^(i)`. -/
private theorem hasDerivAt_sum_neg_pow_apply_iteratedDeriv {ν : ℕ} (N : E →L[𝕜] E)
    {δ : 𝕜 → E} (hδ : ∀ i < ν, Differentiable 𝕜 (iteratedDeriv i δ)) (t : 𝕜) :
    HasDerivAt (fun s ↦ ∑ i ∈ range ν, ((-N) ^ i) (iteratedDeriv i δ s))
      (∑ i ∈ range ν, ((-N) ^ i) (iteratedDeriv (i + 1) δ t)) t := by
  refine HasDerivAt.fun_sum fun i hi ↦ ?_
  rw [iteratedDeriv_succ]
  exact HasFDerivAt.comp_hasDerivAt t ((-N) ^ i).hasFDerivAt
    (hδ i (mem_range.mp hi) t).hasDerivAt

/-- The curve `∑_{i < ν} (-N) ^ i δ^(i)` solves the algebraic equation `N w' + w = δ` when
`N ^ ν = 0`. -/
theorem clm_apply_deriv_add_eq_of_pow_eq_zero {ν : ℕ} {N : E →L[𝕜] E} (hN : N ^ ν = 0)
    {δ : 𝕜 → E} (hδ : ∀ i < ν, Differentiable 𝕜 (iteratedDeriv i δ)) (t : 𝕜) :
    N (deriv (fun s ↦ ∑ i ∈ range ν, ((-N) ^ i) (iteratedDeriv i δ s)) t) +
      ∑ i ∈ range ν, ((-N) ^ i) (iteratedDeriv i δ t) = δ t := by
  rw [(hasDerivAt_sum_neg_pow_apply_iteratedDeriv N hδ t).deriv, map_sum]
  -- `N (-N) ^ i = -(-N) ^ (i + 1)`, so the sum telescopes to `δ - (-N) ^ ν δ^(ν)`.
  have hterm : ∀ i, N (((-N) ^ i) (iteratedDeriv (i + 1) δ t)) =
      -((-N) ^ (i + 1)) (iteratedDeriv (i + 1) δ t) := by
    intro i
    rw [pow_succ', neg_mul, neg_apply, neg_neg, mul_apply_eq_comp]
  have hν : (-N) ^ ν = 0 := by rw [neg_pow, hN, mul_zero]
  simp_rw [hterm, sum_neg_distrib]
  have htel := sum_range_sub (fun i ↦ ((-N) ^ i) (iteratedDeriv i δ t)) ν
  simp only [hν, zero_apply, pow_zero, one_apply_eq_self,
    iteratedDeriv_zero, sum_sub_distrib] at htel
  rw [neg_add_eq_sub, ← neg_sub, htel, zero_sub, neg_neg]

/-- **The algebraic part of a linear differential-algebraic equation.** If `N ^ ν = 0`, a
differentiable curve `w` solves `N w' + w = δ` if and only if
`w = ∑_{i < ν} (-N) ^ i δ^(i)`. -/
theorem forall_clm_apply_deriv_add_eq_iff {ν : ℕ} {N : E →L[𝕜] E} (hN : N ^ ν = 0)
    {w δ : 𝕜 → E} (hw : Differentiable 𝕜 w)
    (hδ : ∀ i < ν, Differentiable 𝕜 (iteratedDeriv i δ)) :
    (∀ t, N (deriv w t) + w t = δ t) ↔
      ∀ t, w t = ∑ i ∈ range ν, ((-N) ^ i) (iteratedDeriv i δ t) := by
  set F : 𝕜 → E := fun s ↦ ∑ i ∈ range ν, ((-N) ^ i) (iteratedDeriv i δ s)
  have hFsol := clm_apply_deriv_add_eq_of_pow_eq_zero hN hδ
  constructor
  · intro heq t
    -- The difference `w - F` solves the homogeneous equation.
    have hFd : Differentiable 𝕜 F := fun s ↦
      (hasDerivAt_sum_neg_pow_apply_iteratedDeriv N hδ s).differentiableAt
    have hzero := eq_zero_of_forall_clm_apply_deriv_add_eq_zero hN (hw.sub hFd)
      (fun s ↦ by
        rw [deriv_sub (hw s) (hFd s), map_sub, Pi.sub_apply, sub_add_sub_comm, heq, hFsol,
          sub_self]) t
    exact sub_eq_zero.mp hzero
  · intro hwF
    have hwF' : w = F := funext hwF
    subst hwF'
    exact hFsol

/-- **The algebraic part of a linear differential-algebraic equation**, for matrices. If
`N ^ ν = 0`, a differentiable curve `w` solves `N w' + w = δ` if and only if
`w = ∑_{i < ν} (-N) ^ i δ^(i)`. -/
theorem forall_mulVec_deriv_add_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ℕ}
    {N : Matrix ι ι 𝕜} (hN : N ^ ν = 0) {w δ : 𝕜 → ι → 𝕜} (hw : Differentiable 𝕜 w)
    (hδ : ∀ i < ν, Differentiable 𝕜 (iteratedDeriv i δ)) :
    (∀ t, N *ᵥ deriv w t + w t = δ t) ↔
      ∀ t, w t = ∑ i ∈ range ν, ((-N) ^ i) *ᵥ iteratedDeriv i δ t := by
  -- Transport along the continuous linear map `v ↦ M *ᵥ v`, continuous because `ι` is finite.
  let toCLM : Matrix ι ι 𝕜 → (ι → 𝕜) →L[𝕜] ι → 𝕜 := fun M ↦
    ⟨M.mulVecLin, M.mulVecLin.continuous_on_pi⟩
  have hpow : ∀ (M : Matrix ι ι 𝕜) (i : ℕ) (v : ι → 𝕜), (toCLM M ^ i) v = (M ^ i) *ᵥ v := by
    intro M i v
    induction i generalizing v with
    | zero => simp
    | succ i ih => simp [pow_succ, mul_apply_eq_comp, ih, toCLM, Matrix.mulVec_mulVec]
  have hneg : -toCLM N = toCLM (-N) := by
    ext v : 1
    simp [toCLM]
  have hν : toCLM N ^ ν = 0 := by
    ext v : 1
    simp [hpow, hN]
  convert forall_clm_apply_deriv_add_eq_iff hν hw hδ using 3 with t t
  · simp [toCLM]
  · simp [hneg, hpow]

end TauCeti
