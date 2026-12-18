/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.InnerProductSpace.LogarithmicNorm
public import TauCeti.Analysis.Matrix.MaxAbsRowSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Logarithmic norms of matrices for the `ℓ²`, `ℓ^∞` and `ℓ¹` norms

For a square matrix `A` over `𝕜 = ℝ` or `ℂ` with a nonempty index type, the logarithmic norm
`μ(A) = inf_{τ > 0} (‖1 + τ A‖ - 1) / τ` (`TauCeti.logNorm`) of the operator `v ↦ A v` has a
closed form for the three classical vector norms:

* for the Euclidean norm, `μ₂(A)` is the largest eigenvalue of the Hermitian part
  `(A + Aᴴ) / 2`, and the largest real part `re ⟪v, A v⟫` over unit vectors `v`;
* for the maximum norm, `μ∞(A) = max_i (re a_ii + ∑_{j ≠ i} ‖a_ij‖)`;
* for the `ℓ¹` norm, `μ₁(A) = max_j (re a_jj + ∑_{i ≠ j} ‖a_ij‖)`.

Unlike the operator norms, the diagonal enters through its real part, not its modulus.

## Main results

* `Matrix.logNorm_toEuclideanCLM`: the Euclidean logarithmic norm.
* `Matrix.logNorm_toLpLin_top`: the logarithmic norm for the maximum norm.
* `Matrix.logNorm_toLpLin_one`: the logarithmic norm for the `ℓ¹` norm.

## References

* W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003, §I.2.3, (2.30), p. 33.
-/

public section

open Finset TauCeti
open scoped InnerProductSpace

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The absolute row sum of `1 + τ A` at row `i`, for `τ ≥ 0`, is
`‖1 + τ a_ii‖ + τ ∑_{j ≠ i} ‖a_ij‖`. -/
private theorem sum_norm_one_add_smul_apply (A : Matrix n n 𝕜) {τ : ℝ} (hτ : 0 ≤ τ) (i : n) :
    ∑ j, ‖(1 + (τ : 𝕜) • A) i j‖ = ‖1 + (τ : 𝕜) • A i i‖ + τ * ∑ j ∈ univ.erase i, ‖A i j‖ := by
  rw [← add_sum_erase _ _ (mem_univ i), mul_sum]
  congr 1
  · rw [Matrix.add_apply, one_apply_eq, Matrix.smul_apply]
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [Matrix.add_apply, one_apply_ne' (ne_of_mem_erase hj), zero_add, Matrix.smul_apply,
      RCLike.norm_ofReal_smul_of_nonneg hτ]

/-- The shift `1 + c T` of the operator `T` of `A` for an `ℓ^p` norm is the operator of
`1 + c A`. -/
private theorem one_add_smul_toContinuousLinearMap_toLpLin (p : ENNReal) [Fact (1 ≤ p)] (c : 𝕜)
    (A : Matrix n n 𝕜) :
    1 + c • LinearMap.toContinuousLinearMap (toLpLin p p A) =
      LinearMap.toContinuousLinearMap (toLpLin p p (1 + c • A)) := by
  ext v : 1
  simp [toLpLin_apply]

/-- **The Euclidean logarithmic norm** (Hundsdorfer–Verwer, (2.30)): `μ₂(A)` is the largest
eigenvalue of the Hermitian part `(A + Aᴴ) / 2`, and the largest real part `re ⟪v, A v⟫` over
unit vectors `v`. -/
theorem logNorm_toEuclideanCLM [Nonempty n] (A : Matrix n n 𝕜) :
    IsGreatest (Set.range fun i ↦ (isHermitian_add_transpose_self A).eigenvalues₀ i / 2)
        (logNorm 𝕜 (toEuclideanCLM (𝕜 := 𝕜) A)) ∧
      IsGreatest {r : ℝ | ∃ v : EuclideanSpace 𝕜 n, ‖v‖ = 1 ∧
          r = RCLike.re ⟪v, toEuclideanCLM (𝕜 := 𝕜) A v⟫_𝕜}
        (logNorm 𝕜 (toEuclideanCLM (𝕜 := 𝕜) A)) := by
  set hB := isHermitian_add_transpose_self A
  set T := toEuclideanCLM (𝕜 := 𝕜) A
  set i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  -- The quadratic form of `A + Aᴴ` is twice the real part of that of `A`.
  have hform (v : EuclideanSpace 𝕜 n) :
      RCLike.re (star v.ofLp ⬝ᵥ (A + Aᴴ) *ᵥ v.ofLp) = 2 * RCLike.re ⟪v, T v⟫_𝕜 := by
    have hT : T v = toEuclideanLin A v := by
      rw [← ContinuousLinearMap.coe_coe, coe_toEuclideanCLM_eq_toEuclideanLin]
    have hstar : star v.ofLp ⬝ᵥ Aᴴ *ᵥ v.ofLp = star (star v.ofLp ⬝ᵥ A *ᵥ v.ofLp) := by
      rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
    rw [add_mulVec, dotProduct_add, map_add, hstar, RCLike.star_def, RCLike.conj_re,
      ← re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec, inner_re_symm, hT]
    ring
  have hnorm (v : EuclideanSpace 𝕜 n) : RCLike.re (star v.ofLp ⬝ᵥ v.ofLp) = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  have hray (v : EuclideanSpace 𝕜 n) :
      RCLike.re ⟪v, T v⟫_𝕜 ≤ hB.eigenvalues₀ i₀ / 2 * ‖v‖ ^ 2 := by
    have h := (hB.re_star_dotProduct_mulVec_mem_Icc v.ofLp).2
    rw [hform, hnorm] at h
    linarith
  obtain ⟨u, hu⟩ := hB.exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  have hu1 : ‖u i₀‖ = 1 := u.orthonormal.1 i₀
  have hmax : RCLike.re ⟪u i₀, T (u i₀)⟫_𝕜 = hB.eigenvalues₀ i₀ / 2 := by
    have h := hform (u i₀)
    rw [hu i₀, dotProduct_smul, smul_eq_mul, RCLike.re_ofReal_mul, hnorm, hu1] at h
    linarith
  have hμ : logNorm 𝕜 T = hB.eigenvalues₀ i₀ / 2 :=
    le_antisymm (T.logNorm_le_of_forall_re_inner_le hray)
      (by simpa [hmax, hu1] using T.re_inner_apply_self_le_logNorm_mul (u i₀))
  refine ⟨⟨⟨i₀, hμ.symm⟩, ?_⟩, ⟨⟨u i₀, hu1, by rw [hmax, hμ]⟩, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    rw [hμ]
    exact div_le_div_of_nonneg_right (hB.eigenvalues₀_antitone (Fin.zero_le i)) two_pos.le
  · rintro _ ⟨v, hv, rfl⟩
    simpa [hv] using T.re_inner_apply_self_le_logNorm_mul v

/-- **The logarithmic norm for the maximum norm** (Hundsdorfer–Verwer, (2.30)): for the sup norm
on vectors, `μ∞(A) = max_i (re a_ii + ∑_{j ≠ i} ‖a_ij‖)`. -/
theorem logNorm_toLpLin_top [Nonempty n] (A : Matrix n n 𝕜) :
    IsGreatest (Set.range fun i ↦ RCLike.re (A i i) + ∑ j ∈ univ.erase i, ‖A i j‖)
      (logNorm 𝕜 (LinearMap.toContinuousLinearMap (toLpLin ⊤ ⊤ A))) := by
  set a := LinearMap.toContinuousLinearMap (toLpLin ⊤ ⊤ A)
  have h (τ : ℝ) : ‖1 + (τ : 𝕜) • a‖ = maxAbsRowSum (1 + (τ : 𝕜) • A) := by
    rw [← norm_toLpLin_top_top, one_add_smul_toContinuousLinearMap_toLpLin]
  set r : n → ℝ := fun i ↦ RCLike.re (A i i) + ∑ j ∈ univ.erase i, ‖A i j‖
  obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ r univ_nonempty
  have hlow (i : n) : r i ≤ logNorm 𝕜 a := by
    refine le_logNorm_of_forall_one_add_mul_le fun τ hτ ↦ ?_
    have hre : 1 + τ * RCLike.re (A i i) ≤ ‖1 + (τ : 𝕜) • A i i‖ := by
      simpa using RCLike.re_le_norm (1 + (τ : 𝕜) • A i i)
    have hrow := sum_norm_le_maxAbsRowSum (1 + (τ : 𝕜) • A) i
    rw [sum_norm_one_add_smul_apply A hτ.le, ← h τ] at hrow
    simp only [r]
    linarith
  set C := ∑ i, ‖A i i‖ ^ 2 / 2
  have hup : logNorm 𝕜 a ≤ r i₀ := by
    refine logNorm_le_of_forall_norm_one_add_smul_le (C := C) a fun τ hτ ↦ ?_
    have hrow (i : n) : ∑ j, ‖(1 + (τ : 𝕜) • A) i j‖ ≤ 1 + τ * r i₀ + τ ^ 2 * C := by
      rw [sum_norm_one_add_smul_apply A hτ.le]
      have h1 := RCLike.norm_one_add_ofReal_smul_le τ (A i i)
      have h2 : ‖A i i‖ ^ 2 / 2 ≤ C :=
        single_le_sum (f := fun i ↦ ‖A i i‖ ^ 2 / 2) (fun _ _ ↦ by positivity) (mem_univ i)
      have h3 : τ * r i ≤ τ * r i₀ := mul_le_mul_of_nonneg_left (hi₀ i (mem_univ i)) hτ.le
      simp only [r] at h3
      nlinarith
    have hc : 0 ≤ 1 + τ * r i₀ + τ ^ 2 * C :=
      (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hrow i₀)
    rw [h τ]
    exact coe_maxAbsRowSum_le hc hrow
  exact ⟨⟨i₀, le_antisymm (hlow i₀) hup⟩, by rintro _ ⟨i, rfl⟩; exact hlow i⟩

/-- **The logarithmic norm for the `ℓ¹` norm** (Hundsdorfer–Verwer, (2.30)): for the `ℓ¹` norm
on vectors, `μ₁(A) = max_j (re a_jj + ∑_{i ≠ j} ‖a_ij‖)`, the column form of the maximum-norm
formula. -/
theorem logNorm_toLpLin_one [Nonempty n] (A : Matrix n n 𝕜) :
    IsGreatest (Set.range fun j ↦ RCLike.re (A j j) + ∑ i ∈ univ.erase j, ‖A i j‖)
      (logNorm 𝕜 (LinearMap.toContinuousLinearMap (toLpLin 1 1 A))) := by
  -- The shifts of the `ℓ¹` operator of `A` have the norms of the sup-norm operator of `Aᵀ`.
  have h (τ : ℝ) : ‖1 + (τ : 𝕜) • LinearMap.toContinuousLinearMap (toLpLin 1 1 A)‖ =
      ‖1 + (τ : 𝕜) • LinearMap.toContinuousLinearMap (toLpLin ⊤ ⊤ Aᵀ)‖ := by
    rw [one_add_smul_toContinuousLinearMap_toLpLin, one_add_smul_toContinuousLinearMap_toLpLin,
      norm_toLpLin_one_one, norm_toLpLin_top_top, transpose_add, transpose_one, transpose_smul]
  rw [logNorm_eq_of_forall_norm_one_add_smul_eq fun τ _ ↦ h τ]
  simpa only [transpose_apply] using logNorm_toLpLin_top Aᵀ

end Matrix
