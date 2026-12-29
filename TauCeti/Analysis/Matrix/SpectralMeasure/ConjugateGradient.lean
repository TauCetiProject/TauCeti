/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.HestenesStiefel
public import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov
public import TauCeti.Analysis.Matrix.SpectralMeasure.Moments
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.MeasureTheory.Integral.Bochner.Dirac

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
before. For the first statement, the residual of the `k`-th iterate is `p(A) r₀` with `p(0) = 1`
and `deg p ≤ k`; if it vanishes, `p` annihilates `r₀`, so it vanishes on the support of `μ` and
has at least `g` roots. For the second, an iterate whose error does not decrease is also
the next iterate, so its residual lies in, and is orthogonal to, the next Krylov space; it is
therefore `0`.

## Main results

* `Matrix.PosDef.energyNorm_sub_inv_mulVec_sq`: for every `x`, `‖x − A⁻¹ b‖_A² = ∫ t⁻¹ dν` with the
  scalar spectral measure `ν` of `A` at the residual `b − A x`.
* `Matrix.IsCGIterate.energyNorm_sub_le_of_forall_mem_support`: a bound on a normalized residual
  polynomial on the support of the scalar spectral measure of `A` at the initial error gives the
  same relative bound on the energy error.
* `Matrix.IsCGIterate.energyNorm_sub_le_of_abs_eval_le`: the same from a bound at all eigenvalues.
* `Matrix.PosSemidef.energyNorm_aeval_mulVec_sq_eq_sum`: if the spectral measure of `A` at `e` is
  `∑ i ∈ s, w i • δ_(x i)`, then `‖p(A) e‖_A² = ∑ i ∈ s, w i * x i * p(x i)²`.
* `Matrix.PosDef.isCGIterate_inv_mulVec_add_aeval_mulVec_iff`: the `k`-th error is `p(A) e₀` if
  and only if `x p(x)` is orthogonal to `x q(x)`, `deg q < k`, for the spectral measure of `A` at
  `e₀`.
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

open MeasureTheory Polynomial
open scoped ComplexOrder NNReal

namespace Matrix

/-- A real polynomial of degree at most `k` with value one at zero bounds the relative energy error
of conjugate gradients by its largest absolute value on the support of the scalar spectral measure
of `A` at the initial error, that is, on the eigenvalues of `A` whose eigenspaces are not orthogonal
to the initial error. -/
theorem IsCGIterate.energyNorm_sub_le_of_forall_mem_support {ι : Type*} [Fintype ι]
    [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosDef) {b x₀ x : ι → 𝕜}
    {k : ℕ} (hx : IsCGIterate A b x₀ k x) {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hp0 : p.eval 0 = 1) {M : ℝ}
    (hM : ∀ t ∈ (hA.isHermitian.vectorSpectralMeasure (x₀ - A⁻¹ *ᵥ b)).support, |p.eval t| ≤ M) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤ M * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  have hp' : (p.map (algebraMap ℝ 𝕜)).natDegree ≤ k := natDegree_map_le.trans hp
  refine (hx.energyNorm_le_energyNorm_aeval_mulVec hA.isUnit hp'
    (by rw [eval_zero_map, hp0, map_one])).trans ?_
  rw [aeval_map_algebraMap, energyNorm_def, energyNorm_def]
  exact hA.posSemidef.sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le _ hM

/-- A real polynomial of degree at most `k` with value one at zero bounds the relative
energy error of conjugate gradients by its largest absolute value on the spectrum. -/
theorem IsCGIterate.energyNorm_sub_le_of_abs_eval_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosDef) {b x₀ x : ι → 𝕜} {k : ℕ}
    (hx : IsCGIterate A b x₀ k x) {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hp0 : p.eval 0 = 1) {M : ℝ} (hM : ∀ i, |p.eval (hA.isHermitian.eigenvalues i)| ≤ M) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤ M * energyNorm A (x₀ - A⁻¹ *ᵥ b) :=
  hx.energyNorm_sub_le_of_forall_mem_support hA hp hp0 fun _ ht ↦
    hA.isHermitian.support_vectorSpectralMeasure_subset (s := {t | |p.eval t| ≤ M}) hM _ ht

/-- **The energy norm for a finite spectral measure.** If the scalar spectral measure of the
positive semidefinite matrix `A` at `e` is `∑ i ∈ s, w i • δ_(x i)`, then the squared energy
seminorm of `p(A) e` is `∑ i ∈ s, w i * x i * p(x i)²`. -/
theorem PosSemidef.energyNorm_aeval_mulVec_sq_eq_sum {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) {e : ι → 𝕜} {s : Finset κ} {w : κ → ℝ≥0}
    {x : κ → ℝ}
    (he : hA.isHermitian.vectorSpectralMeasure e = ∑ i ∈ s, w i • Measure.dirac (x i))
    (p : ℝ[X]) :
    energyNorm A (aeval A p *ᵥ e) ^ 2 = ∑ i ∈ s, w i * x i * p.eval (x i) ^ 2 := by
  have hf : Continuous fun t ↦ t * p.eval t ^ 2 := by fun_prop
  rw [hA.energyNorm_sq, hA.isHermitian.re_star_aeval_mulVec_dotProduct_mulVec, he,
    hf.stronglyMeasurable.integral_finsetSum_smul_dirac]
  simp only [smul_eq_mul, mul_assoc]

/-- **The error polynomial of conjugate gradients.** Let `A` be positive definite, `μ` the scalar
spectral measure of `A` at the initial error `e₀ = x₀ − A⁻¹ b`, and `p` a real polynomial of degree
at most `k` with `p(0) = 1`. Then the vector with error `p(A) e₀` is the `k`-th conjugate gradient
iterate if and only if `x p(x)` is orthogonal to `x q(x)` in `L²(μ)` for every real polynomial `q`
of degree less than `k`. -/
theorem PosDef.isCGIterate_inv_mulVec_add_aeval_mulVec_iff {ι 𝕜 : Type*} [Fintype ι]
    [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜} {b x₀ : ι → 𝕜} {k : ℕ} (hA : A.PosDef) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) (hp0 : p.eval 0 = 1) :
    IsCGIterate A b x₀ k (A⁻¹ *ᵥ b + aeval A p *ᵥ (x₀ - A⁻¹ *ᵥ b)) ↔
      ∀ q : ℝ[X], q.degree < k → TauCeti.OrthogonalPolynomials.pairing
        (hA.isHermitian.vectorSpectralMeasure (x₀ - A⁻¹ *ᵥ b)) (X * q) (X * p) = 0 := by
  set e := x₀ - A⁻¹ *ᵥ b with he
  have hr : b - A *ᵥ x₀ = -(A *ᵥ e) := by
    rw [he, mulVec_sub_nonsing_inv_mulVec hA.isUnit, neg_neg]
  have hX (q : ℝ[X]) : aeval A (X * q) *ᵥ e = A *ᵥ (aeval A q *ᵥ e) := by
    rw [map_mul, aeval_X, mulVec_mulVec]
  have hX' (q : ℝ[X]) : aeval A q *ᵥ (b - A *ᵥ x₀) = -(aeval A (X * q) *ᵥ e) := by
    rw [hr, mulVec_neg, mulVec_mulVec, mul_comm X q, map_mul, aeval_X]
  have hmem (q : ℝ[X]) (hq : q.degree < k) :
      aeval A q *ᵥ (b - A *ᵥ x₀) ∈ krylov A (b - A *ᵥ x₀) k := by
    rw [← aeval_map_algebraMap 𝕜]
    exact aeval_mulVec_mem_krylov (degree_map_le.trans_lt hq)
  have hx : A⁻¹ *ᵥ b + aeval A p *ᵥ e - x₀ ∈ krylov A (b - A *ᵥ x₀) k := by
    rw [← aeval_map_algebraMap 𝕜]
    exact A.inv_mulVec_add_aeval_mulVec_sub_mem_krylov hA.isUnit b x₀ (natDegree_map_le.trans hp)
      (by rw [eval_zero_map, hp0, map_one])
  have hres : b - A *ᵥ (A⁻¹ *ᵥ b + aeval A p *ᵥ e) = -(aeval A (X * p) *ᵥ e) := by
    rw [hX, ← mulVec_neg, ← neg_eq_iff_eq_neg.2 (mulVec_sub_nonsing_inv_mulVec hA.isUnit _ b)]
    simp [mulVec_neg]
  rw [isCGIterate_iff hA, and_iff_right hx, hres]
  constructor
  · intro h q hq
    have := h _ (hmem q hq)
    rw [hX', star_neg, neg_dotProduct_neg, ← hA.isHermitian.pairing_vectorSpectralMeasure] at this
    exact_mod_cast this
  · intro h v hv
    rw [krylov_def] at hv
    refine star_dotProduct_eq_zero_of_mem_span (Set.forall_mem_range.2 fun i ↦ ?_) hv
    have := h (X ^ (i : ℕ)) (by rw [degree_X_pow]; exact_mod_cast i.isLt)
    rw [← aeval_X_pow (R := ℝ) A, hX', star_neg, neg_dotProduct_neg,
      ← hA.isHermitian.pairing_vectorSpectralMeasure, this, RCLike.ofReal_zero]

/-- For positive definite `A`, the squared energy norm of the error `x − A⁻¹ b` of any vector `x` is
the integral of `t⁻¹` against the scalar spectral measure of `A` at the residual `b − A x`. -/
theorem PosDef.energyNorm_sub_inv_mulVec_sq {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosDef) (b x : ι → 𝕜) :
    energyNorm A (x - A⁻¹ *ᵥ b) ^ 2 =
      ∫ t, t⁻¹ ∂hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x) := by
  -- the residual is `A e` for `e = A⁻¹ b − x`, so the integral is `∫ t² t⁻¹ dν = ∫ t dν = e* A e`
  -- for the spectral measure `ν` at `e`
  have hr : b - A *ᵥ x = aeval A (X : ℝ[X]) *ᵥ (A⁻¹ *ᵥ b - x) := by
    rw [aeval_X, ← neg_sub x, mulVec_neg, mulVec_sub_nonsing_inv_mulVec hA.isUnit, neg_neg]
  have h (t : ℝ) : ‖aeval (t : 𝕜) (X : ℝ[X])‖ ^ 2 • t⁻¹ = t ^ 1 := by
    rw [aeval_X, RCLike.norm_ofReal, sq_abs, smul_eq_mul, sq, pow_one, mul_self_mul_inv]
  rw [hr, hA.isHermitian.integral_vectorSpectralMeasure_aeval_mulVec, energyNorm_sub_rev,
    hA.posSemidef.energyNorm_sq]
  simp_rw [h]
  rw [← RCLike.ofReal_re (K := 𝕜) (∫ t, t ^ 1 ∂_),
    hA.isHermitian.integral_pow_vectorSpectralMeasure, pow_one]

namespace IsCGIterate

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}
  {b x₀ x x' : ι → 𝕜} {k : ℕ}

/-- **Exact termination of conjugate gradients.** For positive definite `A`, the `k`-th conjugate
gradient iterate is the solution `A⁻¹ b` if and only if `k` is at least the number of atoms of
the scalar spectral measure of `A` at the initial residual `b − A x₀`. -/
theorem eq_inv_mulVec_iff (hA : A.PosDef) (hx : IsCGIterate A b x₀ k x) :
    x = A⁻¹ *ᵥ b ↔ (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)).support.ncard ≤ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ hx.eq_of_finrank_le hA (by rwa [hA.isHermitian.finrank_krylov_card])⟩
  obtain ⟨p, hpk, hp0, hpx⟩ := exists_sub_mulVec_eq_aeval_mulVec hx.sub_mem_krylov
  -- the residual of the solution vanishes, so `p(A) r₀ = 0`
  rw [h, mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det A).1 hA.isUnit), sub_self] at hpx
  exact (hA.isHermitian.ncard_support_vectorSpectralMeasure_le_natDegree _
    (fun h0 ↦ by simp [h0] at hp0) hpx.symm).trans hpk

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
