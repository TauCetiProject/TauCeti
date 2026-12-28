/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.HestenesStiefel
public import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Analysis.Matrix.SpectralMeasure.Moments
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Exact termination of conjugate gradients and the spectral measure

Let `A` be a positive definite matrix, `x₀` a starting vector for `A x = b`, `r₀ = b − A x₀` the
initial residual and `μ` the scalar spectral measure of `A` at `r₀`. The number of atoms
`g = |supp μ|` of `μ` is the grade of `r₀` (`Matrix.IsHermitian.finrank_krylov_card`), and it
counts the steps conjugate gradients take exactly:

* the `k`-th conjugate gradient iterate is the solution `A⁻¹ b` if and only if `g ≤ k`
  (`Matrix.IsCGIterate.eq_inv_mulVec_iff`);
* the energy norm of the error decreases strictly from the `k`-th to the `(k + 1)`-th iterate if
  and only if `k < g` (`Matrix.IsCGIterate.energyNorm_sub_inv_mulVec_lt_iff`).

So the method improves at every step until it reaches the solution, at step `g` and not
before. For the first statement, the error of the `k`-th iterate is `p(A) e₀` with `p(0) = 1`
and `deg p ≤ k`; if it vanishes, `p` annihilates `r₀ = −A e₀`, so it vanishes on the support of
`μ` and has at least `g` roots. For the second, an iterate whose error does not decrease is also
the next iterate, so its residual lies in, and is orthogonal to, the next Krylov space; it is
therefore `0`.

## Main results

* `Matrix.PosSemidef.energyNorm_aeval_mulVec_sq`: `‖p(A) b‖_A² = ∫ t |p(t)|² dμ`, for the scalar
  spectral measure `μ` of `A` at `b`.
* `Matrix.IsCGIterate.energyNorm_sub_le_of_abs_eval_le`: a bound on a normalized residual polynomial
  at the eigenvalues gives the same relative bound on the energy error.
* `Matrix.IsCGIterate.eq_inv_mulVec_iff`: `x_k = A⁻¹ b` if and only if `|supp μ| ≤ k`.
* `Matrix.IsCGIterate.energyNorm_sub_inv_mulVec_lt_iff`: `‖x_(k+1) − A⁻¹ b‖_A < ‖x_k − A⁻¹ b‖_A`
  if and only if `k < |supp μ|`.
* `Matrix.hsStepSize_hsIterate_pos_iff_lt_ncard_support`: the `k`-th step size of the
  Hestenes–Stiefel recurrence is a positive real number if and only if `k < |supp μ|`.

* `Matrix.IsCGIterate.eq_of_ncard_range_eigenvalues_le` and
  `Matrix.PosDef.forall_isCGIterate_eq_inv_mulVec_iff`: the number of distinct eigenvalues is
  the sharp uniform bound on the number of steps for any fixed starting vector.

## References

* J. R. Shewchuk, *An Introduction to the Conjugate Gradient Method Without the Agonizing
  Pain*, Edition 1¼, 1994, §9.1, p. 34 (termination by the number of distinct eigenvalues).

* J. Liesen, P. Tichý, *Convergence analysis of Krylov subspace methods*, GAMM-Mitteilungen
  27 (2004), 153–173, §2: (14) and the remarks after it, the error decreases strictly up to the
  grade of `r₀` (p. 8 of the preprint available from J. Liesen's web page).
* J. Liesen, Z. Strakoš, *Krylov Subspace Methods: Principles and Analysis*, Oxford University
  Press, 2013, §2.5 and §3.5.
-/

public section

open Polynomial
open scoped ComplexOrder

namespace Matrix

/-- The squared energy norm of `p(A) b` is `∫ t |p(t)|² dμ`, for a positive semidefinite matrix `A`,
the scalar spectral measure `μ` of `A` at `b`, and a polynomial `p` with real or complex
coefficients. -/
theorem PosSemidef.energyNorm_aeval_mulVec_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} {R : Type*} [CommSemiring R] [Algebra R 𝕜]
    (hA : A.PosSemidef) (b : ι → 𝕜) (p : R[X]) :
    energyNorm A (aeval A p *ᵥ b) ^ 2 =
      ∫ t, t * ‖aeval (t : 𝕜) p‖ ^ 2 ∂hA.isHermitian.vectorSpectralMeasure b := by
  -- the quadratic form of `A` at `v` is the mean of the spectral measure of `A` at `v`
  have h := hA.isHermitian.integral_pow_vectorSpectralMeasure (aeval A p *ᵥ b) 1
  simp only [pow_one] at h
  rw [hA.energyNorm_sq, ← h, RCLike.ofReal_re, hA.isHermitian.integral_vectorSpectralMeasure,
    hA.isHermitian.integral_vectorSpectralMeasure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.isHermitian.eigenvectorBasis_repr_aeval_mulVec, norm_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- A real polynomial of degree at most `k` with value one at zero bounds the relative
energy error of conjugate gradients by its largest absolute value on the spectrum. -/
theorem IsCGIterate.energyNorm_sub_le_of_abs_eval_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosDef) {b x₀ x : ι → 𝕜} {k : ℕ}
    (hx : IsCGIterate A b x₀ k x) {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hp0 : p.eval 0 = 1) {M : ℝ} (hM : ∀ i, |p.eval (hA.isHermitian.eigenvalues i)| ≤ M) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤ M * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  have hp' : (p.map (algebraMap ℝ 𝕜)).natDegree ≤ k := natDegree_map_le.trans hp
  refine (hx.energyNorm_le_energyNorm_aeval_mulVec hA.isUnit hp'
    (by rw [eval_zero_map, hp0, map_one])).trans ?_
  rw [aeval_map_algebraMap, energyNorm_def, energyNorm_def]
  exact hA.posSemidef.sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le _
    fun _ ht ↦ hA.isHermitian.support_vectorSpectralMeasure_subset
      (s := {t | |p.eval t| ≤ M}) hM _ ht

namespace IsCGIterate

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}
  {b x₀ x x' : ι → 𝕜} {k : ℕ}

/-- **Exact termination of conjugate gradients.** For positive definite `A`, the `k`-th conjugate
gradient iterate is the solution `A⁻¹ b` if and only if `k` is at least the number of atoms of
the scalar spectral measure of `A` at the initial residual `b − A x₀`. -/
theorem eq_inv_mulVec_iff (hA : A.PosDef) (hx : IsCGIterate A b x₀ k x) :
    x = A⁻¹ *ᵥ b ↔ (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)).support.ncard ≤ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ hx.eq_of_finrank_le hA (by rwa [hA.isHermitian.finrank_krylov_card])⟩
  obtain ⟨p, hpk, hp0, hpx⟩ := exists_sub_inv_mulVec_eq_aeval_mulVec hA.isUnit hx.sub_mem_krylov
  rw [h, sub_self] at hpx
  -- `p(A) e₀ = 0`, so `p(A) r₀ = −A p(A) e₀ = 0`
  have hcomm : Commute A (aeval A p) := by simpa using (commute_X p).map (aeval A)
  have hpr : aeval A p *ᵥ (b - A *ᵥ x₀) = 0 := by
    rw [← neg_neg (b - A *ᵥ x₀), ← mulVec_sub_nonsing_inv_mulVec hA.isUnit x₀ b, mulVec_neg,
      mulVec_mulVec, ← hcomm.eq, ← mulVec_mulVec, ← hpx, mulVec_zero, neg_zero]
  exact (hA.isHermitian.ncard_support_vectorSpectralMeasure_le_natDegree _
    (fun h0 ↦ by simp [h0] at hp0) hpr).trans hpk

/-- **Strict decrease of the error.** For positive definite `A`, the energy norm of the error of
the `(k + 1)`-th conjugate gradient iterate is strictly smaller than that of the `k`-th if and
only if `k` is less than the number of atoms of the scalar spectral measure of `A` at the
initial residual `b − A x₀`. -/
theorem energyNorm_sub_inv_mulVec_lt_iff (hA : A.PosDef) (hx : IsCGIterate A b x₀ k x)
    (hx' : IsCGIterate A b x₀ (k + 1) x') :
    energyNorm A (x' - A⁻¹ *ᵥ b) < energyNorm A (x - A⁻¹ *ᵥ b) ↔
      k < (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)).support.ncard := by
  have hmem : x - x₀ ∈ krylov A (b - A *ᵥ x₀) (k + 1) := krylov_mono _ _ k.le_succ hx.sub_mem_krylov
  constructor
  · intro hlt
    by_contra hk
    rw [not_lt] at hk
    rw [(hx.eq_inv_mulVec_iff hA).2 hk, (hx'.eq_inv_mulVec_iff hA).2 (hk.trans k.le_succ)] at hlt
    exact hlt.false
  · intro hk
    refine (hx'.energyNorm_le hmem).lt_of_ne fun heq ↦ hk.not_ge ?_
    -- `x` is also the `(k + 1)`-th iterate, so its residual is orthogonal to `K_(k+1)`, in
    -- which it lies: it vanishes
    have hxk : IsCGIterate A b x₀ (k + 1) x :=
      isCGIterate_def.2 ⟨hmem, fun y hy ↦ heq ▸ hx'.energyNorm_le hy⟩
    have hr : b - A *ᵥ x = 0 := dotProduct_star_self_eq_zero.1 <|
      hxk.star_dotProduct_residual_eq_zero hA hx.residual_mem_krylov
    refine (hx.eq_inv_mulVec_iff hA).1 ?_
    rw [sub_eq_zero.1 hr,
      nonsing_inv_mulVec_mulVec ((isUnit_iff_isUnit_det A).1 hA.isUnit)]

/-- Conjugate gradients solve a positive definite system in at most as many steps as
there are distinct eigenvalues of the matrix. -/
theorem eq_of_ncard_range_eigenvalues_le (hA : A.PosDef) (hx : IsCGIterate A b x₀ k x)
    (hk : (Set.range hA.isHermitian.eigenvalues).ncard ≤ k) : x = A⁻¹ *ᵥ b :=
  hx.eq_of_finrank_le hA ((hA.isHermitian.isGreatest_finrank_krylov.2
    (Set.mem_range_self (b - A *ᵥ x₀))).trans hk)

end IsCGIterate

/-- For positive definite `A`, the `k`-th step size of the Hestenes–Stiefel recurrence is a positive
real number if and only if `k` is less than the number of atoms of the scalar spectral measure of
`A` at the initial residual `b − A x₀`. Together with `Matrix.PosSemidef.hsStepSize_nonneg`, it is
zero from there on. -/
theorem hsStepSize_hsIterate_pos_iff_lt_ncard_support {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosDef) {b x₀ : ι → 𝕜} {k : ℕ} :
    0 < hsStepSize A (hsIterate A b x₀ k) ↔
      k < (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)).support.ncard := by
  rw [hsStepSize_hsIterate_pos_iff hA, ne_eq,
    (isCGIterate_fst_hsIterate hA b x₀ k).eq_inv_mulVec_iff hA, not_le]

/-- For any starting vector, the least step at which conjugate gradients solve every
right-hand side is the number of distinct eigenvalues of the positive definite matrix. -/
theorem PosDef.forall_isCGIterate_eq_inv_mulVec_iff {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosDef) (x₀ : ι → 𝕜) {k : ℕ} :
    (∀ b x, IsCGIterate A b x₀ k x → x = A⁻¹ *ᵥ b) ↔
      (Set.range hA.isHermitian.eigenvalues).ncard ≤ k := by
  refine ⟨fun h ↦ ?_, fun hk _ _ hx ↦ hx.eq_of_ncard_range_eigenvalues_le hA hk⟩
  obtain ⟨r, hr⟩ := hA.isHermitian.isGreatest_finrank_krylov.1
  dsimp only at hr
  obtain ⟨x, hx, -⟩ := existsUnique_isCGIterate hA (r + A *ᵥ x₀) x₀ k
  have hk := (hx.eq_inv_mulVec_iff hA).mp (h _ _ hx)
  rwa [add_sub_cancel_right, ← hA.isHermitian.finrank_krylov_card, hr] at hk

end Matrix
