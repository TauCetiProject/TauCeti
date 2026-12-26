/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.ConjugateGradient
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ShiftedResidual
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Algebra.Polynomial.DivX
import TauCeti.Analysis.Matrix.ApproximateInverse
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.ConjugateGradient
import TauCeti.Analysis.Matrix.SpectralMeasure.Moments
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Chebyshev iteration and the convergence of conjugate gradients

For a system `A x = b`, `Matrix.chebyshevIterate` corrects the starting vector by applying
a polynomial in `A` to the initial residual. When the residual polynomial has value one at
zero, applying it to the initial error gives the error of the iterate. For a Hermitian
matrix with eigenvalues in `[α, β]` and `0 < α < β`, the polynomial bounds for its scalar
spectral measures give the same error factor in the energy and Euclidean norms
(`Matrix.IsHermitian.energyNorm_chebyshevIterate_sub_le`).

The correction belongs to the Krylov space of the initial residual. Thus the conjugate
gradient iterate, which minimizes the energy norm of the error over the same affine space,
inherits the Chebyshev bound. `Matrix.IsCGIterate.energyNorm_sub_le` gives the resulting
geometric estimate, including the case of a single eigenvalue.
`Matrix.IsCGIterate.energyNorm_sub_le_of_outliers` gives a bound for clustered spectra
by removing a finite set of exceptional eigenvalues before applying the interval estimate.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003,
  §12.3.2, pp. 397–399 (Chebyshev iteration), Theorem 6.29 and (6.128), pp. 214–215
  (conjugate gradients).
* J. R. Shewchuk, *An Introduction to the Conjugate Gradient Method Without the Agonizing
  Pain*, Edition 1¼, 1994, §9.2, equation (52).
-/

public section

open Polynomial TauCeti
open scoped ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Iteration

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The `k`-th Chebyshev iterate for `A x = b` from `x₀` on the interval `[α, β]`.
For the residual polynomial `p`, the correction polynomial `-p.divX` is the quotient of
`1 - p` by `X`. The division is exact when `p(0) = 1`. -/
noncomputable def chebyshevIterate (A : Matrix ι ι R) (b : ι → R) (α β : ℝ) (k : ℕ)
    (x₀ : ι → R) : ι → R :=
  x₀ + aeval A (-(chebyshevResidual α β k).divX) *ᵥ (b - A *ᵥ x₀)

/-- The Chebyshev iterate as a polynomial correction to the starting vector. -/
theorem chebyshevIterate_def (A : Matrix ι ι R) (b : ι → R) (α β : ℝ) (k : ℕ) (x₀ : ι → R) :
    chebyshevIterate A b α β k x₀ =
      x₀ + aeval A (-(chebyshevResidual α β k).divX) *ᵥ (b - A *ᵥ x₀) :=
  (rfl)

/-- The zeroth Chebyshev iterate is the starting vector. -/
@[simp]
theorem chebyshevIterate_zero (A : Matrix ι ι R) (b : ι → R) (α β : ℝ) (x₀ : ι → R) :
    chebyshevIterate A b α β 0 x₀ = x₀ := by
  simp [chebyshevIterate_def, chebyshevResidual_def]

/-- Chebyshev iteration leaves a solution fixed. -/
@[simp]
theorem chebyshevIterate_mulVec (A : Matrix ι ι R) (x₀ : ι → R) (α β : ℝ) (k : ℕ) :
    chebyshevIterate A (A *ᵥ x₀) α β k x₀ = x₀ := by
  simp [chebyshevIterate_def]

/-- The error relative to any solution is the normalized residual polynomial applied
to the initial error. No inverse is needed, even for a singular system. -/
theorem chebyshevIterate_sub_of_mulVec_eq {A : Matrix ι ι R} {b y : ι → R} {α β : ℝ} {k : ℕ}
    (hy : A *ᵥ y = b) (hp : (chebyshevResidual α β k).eval 0 = 1) (x₀ : ι → R) :
    chebyshevIterate A b α β k x₀ - y = aeval A (chebyshevResidual α β k) *ᵥ (x₀ - y) := by
  let p := chebyshevResidual α β k
  have hdefect : 1 - aeval A (-p.divX) * A = aeval A p := by
    simpa only [map_sub, map_one, map_mul, aeval_X] using
      congrArg (aeval A) (one_sub_neg_divX_mul_X hp)
  have h := mulVec_sub_mulVec_add_one_sub_mul_mulVec_sub A (aeval A (-p.divX)) (x := x₀) hy
  rw [hdefect, ← neg_sub x₀ y, mulVec_neg] at h
  rw [chebyshevIterate_def]
  linear_combination (norm := abel) h

end Iteration

/-- The correction at step `k` lies in the `k`-th Krylov space of the initial residual. -/
theorem chebyshevIterate_sub_mem_krylov {R : Type*} [CommRing R] [Algebra ℝ R]
    (A : Matrix ι ι R) (b : ι → R) (α β : ℝ) (k : ℕ) (x₀ : ι → R) :
    chebyshevIterate A b α β k x₀ - x₀ ∈ krylov A (b - A *ᵥ x₀) k := by
  rw [chebyshevIterate_def, add_sub_cancel_left, ← aeval_map_algebraMap R]
  apply aeval_mulVec_mem_krylov
  refine degree_map_le.trans_lt ?_
  rw [degree_neg]
  exact degree_divX_lt_of_natDegree_le (natDegree_chebyshevResidual_le α β k)

variable {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} {α β : ℝ}

/-- For a Hermitian matrix with eigenvalues in `[α, β]`, where `0 < α < β`, the Chebyshev
iterate reduces the initial error by a factor of at most `1/T_k((β + α)/(β - α))` in both
the energy norm and the Euclidean norm. -/
theorem IsHermitian.energyNorm_chebyshevIterate_sub_le (hA : A.IsHermitian) (hα : 0 < α)
    (hαβ : α < β) (hspec : ∀ i, hA.eigenvalues i ∈ Set.Icc α β) (b x₀ : ι → 𝕜)
    (k : ℕ) :
    energyNorm A (chebyshevIterate A b α β k x₀ - A⁻¹ *ᵥ b) ≤
        ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ * energyNorm A (x₀ - A⁻¹ *ᵥ b) ∧
      energyNorm 1 (chebyshevIterate A b α β k x₀ - A⁻¹ *ᵥ b) ≤
        ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ * energyNorm 1 (x₀ - A⁻¹ *ᵥ b) := by
  have hpos := hA.posDef_of_le_eigenvalues hα fun i ↦ (hspec i).1
  have hsol := mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det A).mp hpos.isUnit) b
  obtain ⟨-, hp, hbound⟩ := chebyshevResidual_spec hα.le hαβ k
  rw [chebyshevIterate_sub_of_mulVec_eq hsol hp]
  have hs := hA.support_vectorSpectralMeasure_subset hspec (x₀ - A⁻¹ *ᵥ b)
  constructor
  · rw [energyNorm_def, energyNorm_def]
    exact hpos.posSemidef.sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le _ fun t ht ↦
      hbound t (hs ht)
  · rw [energyNorm_one, energyNorm_one]
    exact hA.norm_aeval_mulVec_le _ fun t ht ↦ hbound t (hs ht)

/-- **Conjugate gradient convergence bound.** For a Hermitian matrix with spectrum in
`[α, β]` and `0 < α`, the energy norm of the error after `k` steps is at most
`2 ((√κ - 1)/(√κ + 1))^k` times the initial energy error, where `κ = β/α`. -/
theorem IsCGIterate.energyNorm_sub_le (hA : A.IsHermitian) (hα : 0 < α)
    (hspec : ∀ i, hA.eigenvalues i ∈ Set.Icc α β) {b x₀ x : ι → 𝕜} {k : ℕ}
    (hx : IsCGIterate A b x₀ k x) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤
      2 * ((√(β / α) - 1) / (√(β / α) + 1)) ^ k * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · simp [energyNorm_def, dotProduct]
  rcases ((hspec i).1.trans (hspec i).2).lt_or_eq with hαβ | rfl
  · have hmin := hx.energyNorm_le (chebyshevIterate_sub_mem_krylov A b α β k x₀)
    exact (hmin.trans (hA.energyNorm_chebyshevIterate_sub_le hα hαβ hspec b x₀ k).1).trans
      (mul_le_mul_of_nonneg_right (inv_eval_T_le_two_mul_pow hα hαβ k) (energyNorm_nonneg _ _))
  -- A singleton interval gives at most one atom, hence termination after one step.
  cases k with
  | zero =>
    rw [isCGIterate_zero_iff.mp hx, pow_zero, mul_one, two_mul]
    exact le_add_of_nonneg_right (energyNorm_nonneg _ _)
  | succ k =>
    have hpos := hA.posDef_of_le_eigenvalues hα fun j ↦ (hspec j).1
    have hs := Set.range_subset_iff.mpr hspec
    rw [Set.Icc_self] at hs
    have hcard := Set.ncard_le_ncard hs
    rw [Set.ncard_singleton] at hcard
    have heq := hx.eq_of_ncard_range_eigenvalues_le hpos (hcard.trans (Nat.succ_pos k))
    simp [heq, div_self hα.ne']

/-- A real polynomial of degree at most `k` with value one at zero bounds the relative
energy error of conjugate gradients by its largest absolute value on the spectrum. -/
theorem IsCGIterate.energyNorm_sub_le_of_abs_eval_le (hA : A.PosDef) {b x₀ x : ι → 𝕜}
    {k : ℕ} (hx : IsCGIterate A b x₀ k x) {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hp0 : p.eval 0 = 1) {M : ℝ} (hM : ∀ i, |p.eval (hA.isHermitian.eigenvalues i)| ≤ M) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤ M * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  have hp' : (p.map (algebraMap ℝ 𝕜)).natDegree ≤ k := natDegree_map_le.trans hp
  refine (hx.energyNorm_le_energyNorm_aeval_mulVec hA.isUnit hp'
    (by rw [eval_zero_map, hp0, map_one])).trans ?_
  rw [aeval_map_algebraMap, energyNorm_def, energyNorm_def]
  exact hA.posSemidef.sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le _
    fun _ ht ↦ hA.isHermitian.support_vectorSpectralMeasure_subset
      (s := {t | |p.eval t| ≤ M}) hM _ ht

/-- **Conjugate gradients with outlying eigenvalues.** If the eigenvalues outside
`[a, c]` belong to `O`, spending one degree on each point of `O` leaves a Chebyshev
bound on the smaller interval. The points need not be eigenvalues or even positive. -/
theorem IsCGIterate.energyNorm_sub_le_of_outliers (hA : A.PosDef) {a c : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (O : Finset ℝ)
    (hspec : ∀ i, hA.isHermitian.eigenvalues i ∈ Set.Icc a c ∨ hA.isHermitian.eigenvalues i ∈ O)
    {b x₀ x : ι → 𝕜} {k : ℕ} (hx : IsCGIterate A b x₀ k x) (hk : O.card ≤ k) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤
      2 * (∏ t ∈ O, max |1 - a / t| |1 - c / t|) *
        ((√(c / a) - 1) / (√(c / a) + 1)) ^ (k - O.card) * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  let F (t : ℝ) : ℝ[X] := 1 - X * C t⁻¹
  have hd (t : ℝ) : (F t).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_mul_C_le ..).trans (by simp)))
  let m := k - O.card
  obtain ⟨p, hp, hp0, hbound⟩ : ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 0 = 1 ∧
      ∀ u ∈ Set.Icc a c, |p.eval u| ≤ 2 * ((√(c / a) - 1) / (√(c / a) + 1)) ^ m := by
    rcases hac.lt_or_eq with h | rfl
    · obtain ⟨hd', h0, hb⟩ := chebyshevResidual_spec ha.le h m
      exact ⟨_, hd', h0, fun u hu ↦ (hb u hu).trans (inv_eval_T_le_two_mul_pow ha h m)⟩
    refine ⟨F a ^ m, natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left m (hd a)),
      by simp [F], ?_⟩
    intro u hu
    rw [hu.2.antisymm hu.1]
    simp [F, ha.ne', two_mul]
  have hprod : (∏ t ∈ O, F t).natDegree ≤ O.card := by
    refine (natDegree_prod_le ..).trans ?_
    simpa using O.sum_le_card_nsmul (fun t ↦ (F t).natDegree) 1 (fun t _ ↦ hd t)
  have hdeg : ((∏ t ∈ O, F t) * p).natDegree ≤ k :=
    natDegree_mul_le.trans ((Nat.add_le_add hprod hp).trans_eq (Nat.add_sub_of_le hk))
  refine hx.energyNorm_sub_le_of_abs_eval_le hA hdeg (by simp [eval_prod, F, hp0]) fun i ↦ ?_
  let u := hA.isHermitian.eigenvalues i
  have hpos : 0 ≤ (√(c / a) - 1) / (√(c / a) + 1) :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_sqrt.mpr (by rwa [le_div_iff₀ ha, one_mul])))
      (by positivity)
  have hnn : 0 ≤ ∏ t ∈ O, max |1 - a / t| |1 - c / t| :=
    Finset.prod_nonneg fun _ _ ↦ (abs_nonneg _).trans (le_max_left ..)
  rw [eval_mul, eval_prod]
  rcases hspec i with hu | hu
  · rw [abs_mul, Finset.abs_prod, mul_assoc 2, mul_left_comm 2]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ ?_)
      (hbound u hu) (abs_nonneg _) hnn
    simp only [F, eval_sub, eval_one, eval_mul, eval_X, eval_C, div_eq_mul_inv]
    rcases le_total t⁻¹ 0 with ht | ht
    · exact abs_le_max_abs_abs (sub_le_sub_left (mul_le_mul_of_nonpos_right hu.1 ht) _)
        (sub_le_sub_left (mul_le_mul_of_nonpos_right hu.2 ht) _)
    rw [max_comm]
    exact abs_le_max_abs_abs (sub_le_sub_left (mul_le_mul_of_nonneg_right hu.2 ht) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hu.1 ht) _)
  · rw [Finset.prod_eq_zero hu (by simp [F, (hA.eigenvalues_pos i).ne']), zero_mul, abs_zero]
    positivity

end Matrix
