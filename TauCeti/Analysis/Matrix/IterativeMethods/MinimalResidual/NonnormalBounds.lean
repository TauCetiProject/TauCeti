/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.MinimalResidual
public import TauCeti.Analysis.Normed.Ring.StableSequence
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Residual bounds for GMRES with a non-normal matrix

Let `x_k` be a `k`-th minimal residual (GMRES) iterate for `A x = b` from `x₀`
(`Matrix.IsGMRESIterate`), with residual `r_k = b - A x_k`, over `ℝ` or `ℂ`. For a normal matrix,
`‖r_k‖` is bounded by the values on the spectrum of `A` of any polynomial `p` of degree at most `k`
with `p(0) = 1`. This file gives two bounds for matrices that need not be normal. The norms are
the Euclidean norm of vectors, written `Matrix.energyNorm 1`, and the spectral norm of matrices.

If `A = V diag(d) V⁻¹`, then `p(A) = V diag(p(d)) V⁻¹`, and the bound for normal matrices holds with
the condition number `κ(V) = ‖V‖ ‖V⁻¹‖` of the eigenvector matrix as an additional factor:
`‖r_k‖ ≤ κ(V) max |p(d i)| ‖r₀‖`.

If instead the field of values of `A` stays away from `0`, say `|v* A v| ≥ ν > 0` for every unit
vector `v`, then `A` is invertible and `‖r_k‖ ≤ (1 - ν² / ‖A‖²)^(k/2) ‖r₀‖` (Elman). The factor is
that of one step of the method which minimises `‖r - α A r‖` over the scalars `α`: the minimum is
the distance from `r` to the line spanned by `A r`, and the projection of `r` to this line has
norm at least `|r* A r| / ‖A r‖ ≥ (ν / ‖A‖) ‖r‖`. Each residual of GMRES is at most the result of
such a step applied to the previous one.

## Main results

* `Matrix.l2_opNorm_aeval_le_conditionNumber_mul`: `‖p(A)‖ ≤ κ(V) M` if `A = V diag(d) V⁻¹` and
  `|p(d i)| ≤ M` for every `i`.
* `Matrix.IsGMRESIterate.energyNorm_one_residual_le_conditionNumber`: the bound for diagonalizable
  matrices.
* `Matrix.exists_energyNorm_one_sub_smul_mulVec_le`: the one-step estimate
  `‖v - α A v‖ ≤ √(1 - ν² / ‖A‖²) ‖v‖` for some `α`.
* `Matrix.IsGMRESIterate.energyNorm_one_residual_succ_le_sub_smul_mulVec`: the residual of a
  `(k + 1)`-st iterate is at most `‖r_k - α A r_k‖`, for every `α`.
* `Matrix.IsGMRESIterate.energyNorm_one_residual_le_of_fieldOfValues`: the field-of-values bound.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 35.2.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003: Proposition 6.32
  (diagonalizable matrices) and Theorem 5.10 (one step, for real matrices).
* A. Greenbaum, *Iterative Methods for Solving Linear Systems*, SIAM, 1997, Theorem 2.2.2 and
  (3.16).
* S. C. Eisenstat, H. C. Elman, M. H. Schultz, *Variational iterative methods for nonsymmetric
  systems of linear equations*, SIAM J. Numer. Anal. 20 (1983), 345–357.
* The field-of-values bound is adapted from B. Braams, `lean-NASC`,
  <https://github.com/bjbraams/lean-NASC>.
-/

public section

open Polynomial

open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-! ### Diagonalizable matrices -/

/-- If `A = V diag(d) V⁻¹` with `V` invertible and `|p(d i)| ≤ M` for every `i`, then the spectral
norm of `p(A)` is at most `κ(V) M`. -/
theorem l2_opNorm_aeval_le_conditionNumber_mul {V : Matrix ι ι 𝕜} (hV : IsUnit V) {d : ι → 𝕜}
    (hA : A = V * diagonal d * V⁻¹) {p : 𝕜[X]} {M : ℝ} (hM : ∀ i, ‖p.eval (d i)‖ ≤ M) :
    ‖aeval A p‖ ≤ TauCeti.conditionNumber V * M := by
  have hdet := (isUnit_iff_isUnit_det V).1 hV
  have hAV : A * V = V * diagonal d := by rw [hA, nonsing_inv_mul_cancel_right _ _ hdet]
  have hp : aeval A p = V * diagonal (fun i ↦ p.eval (d i)) * V⁻¹ := by
    rw [← aeval_diagonal, ← aeval_mul_eq_mul_aeval hAV, mul_nonsing_inv_cancel_right _ _ hdet]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [TauCeti.conditionNumber_def, norm_of_subsingleton]
  have hdiag : ‖(diagonal fun i ↦ p.eval (d i) : Matrix ι ι 𝕜)‖ ≤ M := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonempty _).2 hM
  rw [hp, TauCeti.conditionNumber_def, ← nonsing_inv_eq_ringInverse]
  calc ‖V * diagonal (fun i ↦ p.eval (d i)) * V⁻¹‖
      ≤ ‖V‖ * ‖(diagonal fun i ↦ p.eval (d i) : Matrix ι ι 𝕜)‖ * ‖V⁻¹‖ := norm_mul₃_le
    _ ≤ ‖V‖ * M * ‖V⁻¹‖ := by gcongr
    _ = ‖V‖ * ‖V⁻¹‖ * M := mul_right_comm _ _ _

/-- **The bound for diagonalizable matrices.** Let `A = V diag(d) V⁻¹` with `V` invertible. If a
polynomial `p` of degree at most `k` with `p(0) = 1` satisfies `|p(d i)| ≤ M` for every `i`, then
every `k`-th minimal residual iterate has residual at most `κ(V) M ‖r₀‖`. -/
theorem IsGMRESIterate.energyNorm_one_residual_le_conditionNumber {V : Matrix ι ι 𝕜}
    (hV : IsUnit V) {d : ι → 𝕜} (hA : A = V * diagonal d * V⁻¹) {b x₀ x : ι → 𝕜} {k : ℕ}
    (hx : IsGMRESIterate A b x₀ k x) {p : 𝕜[X]} (hp : p.natDegree ≤ k) (hp0 : p.eval 0 = 1)
    {M : ℝ} (hM : ∀ i, ‖p.eval (d i)‖ ≤ M) :
    energyNorm 1 (b - A *ᵥ x) ≤ TauCeti.conditionNumber V * M * energyNorm 1 (b - A *ᵥ x₀) := by
  rw [energyNorm_one, energyNorm_one]
  refine (hx.norm_sub_mulVec_le_norm_aeval_mulVec hp hp0).trans
    ((l2_opNorm_mulVec _ _).trans ?_)
  gcongr
  exact l2_opNorm_aeval_le_conditionNumber_mul hV hA hM

/-! ### The field of values -/

/-- A lower bound `ν` for `|v* A v|` on the unit sphere gives `ν ‖v‖² ≤ |v* A v|` for all `v`. -/
theorem mul_energyNorm_one_sq_le_norm_star_dotProduct_mulVec {ν : ℝ}
    (hW : ∀ v : ι → 𝕜, energyNorm 1 v = 1 → ν ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖) (v : ι → 𝕜) :
    ν * energyNorm 1 v ^ 2 ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖ := by
  rcases (energyNorm_nonneg 1 v).eq_or_lt with h | h
  · simp [← h]
  have hc : ‖((energyNorm 1 v)⁻¹ : 𝕜)‖ = (energyNorm 1 v)⁻¹ := by
    rw [norm_inv, RCLike.norm_of_nonneg h.le]
  have := hW (((energyNorm 1 v)⁻¹ : 𝕜) • v) (by rw [energyNorm_smul, hc, inv_mul_cancel₀ h.ne'])
  simp only [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, norm_smul, norm_star,
    hc] at this
  calc ν * energyNorm 1 v ^ 2
      ≤ (energyNorm 1 v)⁻¹ * ((energyNorm 1 v)⁻¹ * ‖star v ⬝ᵥ (A *ᵥ v)‖) * energyNorm 1 v ^ 2 := by
        gcongr
    _ = ‖star v ⬝ᵥ (A *ᵥ v)‖ := by field_simp

/-- A matrix with `|v* A v| ≥ ν > 0` for every unit vector `v` is invertible. -/
theorem isUnit_of_forall_le_norm_star_dotProduct_mulVec {ν : ℝ} (hν : 0 < ν)
    (hW : ∀ v : ι → 𝕜, energyNorm 1 v = 1 → ν ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖) : IsUnit A := by
  refine (MulEquiv.isUnit_map (toEuclideanCLM (n := ι) (𝕜 := 𝕜))).1
    (ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := .mk ν hν.le)
      (by rwa [← NNReal.coe_pos, NNReal.coe_mk]) fun w ↦ ?_)
  have h := mul_energyNorm_one_sq_le_norm_star_dotProduct_mulVec hW w.ofLp
  rw [energyNorm_one, dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, norm_inner_symm,
    mul_comm] at h
  -- `toEuclideanCLM A` acts on `w` by `mulVec` on `ofLp w`.
  simp only [← ofLp_toEuclideanCLM, WithLp.toLp_ofLp] at h
  simpa only [NNReal.coe_mk] using h

/-- **One step of residual minimisation.** If `ν ‖v‖² ≤ |v* A v|` with `0 ≤ ν`, then
`‖v - α A v‖ ≤ √(1 - ν² / ‖A‖²) ‖v‖` for some scalar `α`. -/
theorem exists_energyNorm_one_sub_smul_mulVec_le {ν : ℝ} (hν : 0 ≤ ν) {v : ι → 𝕜}
    (hv : ν * energyNorm 1 v ^ 2 ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖) :
    ∃ α : 𝕜, energyNorm 1 (v - α • A *ᵥ v) ≤ √(1 - ν ^ 2 / ‖A‖ ^ 2) * energyNorm 1 v := by
  simp only [energyNorm_one] at hv ⊢
  set w : EuclideanSpace 𝕜 ι := WithLp.toLp 2 v
  set u : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (A *ᵥ v)
  have hu : ‖u‖ ≤ ‖A‖ * ‖w‖ := l2_opNorm_mulVec A v
  -- `α u` is the orthogonal projection of `v` to the line spanned by `u = A v`
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 (Submodule.starProjection_apply_mem (𝕜 ∙ u) w)
  have horth : ⟪u, w - α • u⟫_𝕜 = 0 := by
    rw [hα]
    exact Submodule.sub_starProjection_mem_orthogonal w u (Submodule.mem_span_singleton_self u)
  refine ⟨α, ?_⟩
  rw [WithLp.toLp_sub, WithLp.toLp_smul]
  have hpyth : ‖w‖ ^ 2 = ‖α • u‖ ^ 2 + ‖w - α • u‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (α • u) (w - α • u)
      (by rw [inner_smul_left, horth, mul_zero])
    rwa [add_sub_cancel, ← sq, ← sq, ← sq] at h
  have hinner : ν * ‖w‖ ^ 2 ≤ ‖u‖ * ‖α • u‖ := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, norm_inner_symm] at hv
    have h : ⟪u, w⟫_𝕜 = ⟪u, α • u⟫_𝕜 := by rwa [inner_sub_right, sub_eq_zero] at horth
    exact hv.trans (h ▸ norm_inner_le_norm u (α • u))
  have hproj : ν / ‖A‖ * ‖w‖ ≤ ‖α • u‖ := by
    rcases (norm_nonneg w).eq_or_lt with hw | hw
    · simp [← hw]
    rcases (norm_nonneg A).eq_or_lt with hA | hA
    · simp [← hA]
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    refine le_of_mul_le_mul_right ?_ hw
    nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg (α • u))]
  have hsq := pow_le_pow_left₀ (by positivity) hproj 2
  rw [mul_pow, div_pow] at hsq
  rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Consecutive residuals.** If `x` is a `k`-th and `y` a `(k + 1)`-st minimal residual iterate
from the same starting vector, then `‖b - A y‖ ≤ ‖r - α A r‖` for `r = b - A x` and every scalar
`α`. -/
theorem IsGMRESIterate.energyNorm_one_residual_succ_le_sub_smul_mulVec {b x₀ x y : ι → 𝕜}
    {k : ℕ} (hx : IsGMRESIterate A b x₀ k x) (hy : IsGMRESIterate A b x₀ (k + 1) y) (α : 𝕜) :
    energyNorm 1 (b - A *ᵥ y) ≤ energyNorm 1 (b - A *ᵥ x - α • A *ᵥ (b - A *ᵥ x)) := by
  obtain ⟨p, hp, hp0, hpx⟩ := hx.exists_sub_mulVec_eq_aeval_mulVec
  have hdeg : ((1 - C α * X) * p).natDegree ≤ k + 1 := by
    refine natDegree_mul_le.trans ?_
    have h : (1 - C α * X : 𝕜[X]).natDegree ≤ 1 := by compute_degree
    omega
  have h := hy.norm_sub_mulVec_le_norm_aeval_mulVec hdeg (by simp [hp0])
  -- The factor `1 - α X` acts as one step `r ↦ r - α A r`.
  have hstep : aeval A (1 - C α * X) = 1 - α • A := by simp [Algebra.algebraMap_eq_smul_one]
  rwa [map_mul, hstep, ← mulVec_mulVec, ← hpx, sub_mulVec, one_mulVec, smul_mulVec,
    ← energyNorm_one, ← energyNorm_one] at h

/-- **The field-of-values bound** (Elman). If `|v* A v| ≥ ν > 0` for every unit vector `v`, then
`A` is invertible, `ν ≤ ‖A‖` when the order is positive, and every `k`-th minimal residual iterate
has residual at most `(1 - ν² / ‖A‖²)^(k/2) ‖r₀‖`. -/
theorem IsGMRESIterate.energyNorm_one_residual_le_of_fieldOfValues {ν : ℝ} (hν : 0 < ν)
    (hW : ∀ v : ι → 𝕜, energyNorm 1 v = 1 → ν ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖) :
    IsUnit A ∧ (Nonempty ι → ν ≤ ‖A‖) ∧
      ∀ (b x₀ x : ι → 𝕜) (k : ℕ), IsGMRESIterate A b x₀ k x →
        energyNorm 1 (b - A *ᵥ x) ≤ √(1 - ν ^ 2 / ‖A‖ ^ 2) ^ k * energyNorm 1 (b - A *ᵥ x₀) := by
  refine ⟨isUnit_of_forall_le_norm_star_dotProduct_mulVec hν hW, fun ⟨i⟩ ↦ ?_,
    fun b x₀ x k hx ↦ ?_⟩
  · have hi : energyNorm 1 (Pi.single i 1 : ι → 𝕜) = 1 := by simp [energyNorm_one]
    have h := norm_star_dotProduct_mulVec_le_l2_opNorm A (Pi.single i 1) (Pi.single i 1)
    rw [← energyNorm_one, hi, one_mul, mul_one] at h
    exact (hW _ hi).trans h
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_mul, energyNorm_one, energyNorm_one]
    simpa using hx.norm_sub_mulVec_le_norm_aeval_mulVec (p := 1) (by simp) (by simp)
  | succ k ih =>
    obtain ⟨y, hy⟩ := exists_isGMRESIterate A b x₀ k
    obtain ⟨α, hα⟩ := exists_energyNorm_one_sub_smul_mulVec_le hν.le
      (mul_energyNorm_one_sq_le_norm_star_dotProduct_mulVec hW (b - A *ᵥ y))
    rw [pow_succ', mul_assoc]
    exact (hy.energyNorm_one_residual_succ_le_sub_smul_mulVec hx α).trans
      (hα.trans (mul_le_mul_of_nonneg_left (ih y hy) (Real.sqrt_nonneg _)))

end Matrix
