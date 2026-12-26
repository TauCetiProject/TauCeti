/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.SpectralMeasure.Lanczos
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.InnerProductSpace.Spectral.KatoTemple
import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov

/-!
# Ritz residuals in the Lanczos method

For a Hermitian matrix `A`, write `Qₘ` for the first `m` Lanczos vectors and `Tₘ = Qₘᴴ A Qₘ`.
If `Tₘ s = θ s`, the residual of the lifted vector `Qₘ s` is a multiple of the next Lanczos
vector. Its squared Euclidean norm is the recurrence coefficient `βₘ` times the squared
modulus of the last coordinate of `s`. This also holds at breakdown, when `βₘ = 0`.

Up to the grade, a unit vector `s` lifts to a unit vector with Rayleigh quotient `θ`.
The Kato–Temple bound then encloses an isolated eigenvalue using only the last coordinate
and the recurrence coefficient.

## References

* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, second edition, SIAM, 2011,
  Lemma 3.2 and Theorem 3.8.
-/

public section

open TauCeti.OrthogonalPolynomials
open scoped Matrix

namespace Matrix.IsHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}
  {b : ι → 𝕜} {k : ℕ}

/-- The last row of the extended Lanczos matrix has just one possible nonzero entry,
the square root of the next recurrence coefficient. -/
theorem arnoldiMatrix_mulVec_last (hA : A.IsHermitian) (b : ι → 𝕜) (s : Fin (k + 1) → 𝕜) :
    (arnoldiMatrix A b (k + 1) *ᵥ s) (Fin.last (k + 1)) =
      (↑(√(beta (hA.vectorSpectralMeasure b) (k + 1))) : 𝕜) * s (Fin.last k) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (Fin.last k)]
  · have he : arnoldiMatrix A b (k + 1) (Fin.last (k + 1)) (Fin.last k) =
        lanczosMatrix A b (k + 2) (Fin.last (k + 1)) (Fin.last k).castSucc := by
      rw [arnoldiMatrix_apply, lanczosMatrix_apply, Fin.val_castSucc]
    rw [he, hA.lanczosMatrix_eq_map_orthonormalJacobiMatrix, map_apply,
      orthonormalJacobiMatrix_def, TauCeti.jacobiMatrix_apply]
    simp [RCLike.algebraMap_eq_ofReal, show k ≠ k + 1 + 1 by omega]
  · intro j _ hj
    rw [arnoldiMatrix_apply_eq_zero_of_succ_lt (by
      have := Fin.val_injective.ne hj
      simp only [Fin.val_last] at *
      omega), zero_mul]
  · simp

/-- **Lanczos residual identity.** The defect of the compressed action has only one
component, along the next vector. No independence assumption on the Krylov sequence
is needed. -/
theorem mulVec_arnoldiBasis_sub (hA : A.IsHermitian) (b : ι → 𝕜) (s : Fin (k + 1) → 𝕜) :
    A *ᵥ (arnoldiBasis A b (k + 1) *ᵥ s) -
        arnoldiBasis A b (k + 1) *ᵥ (lanczosMatrix A b (k + 1) *ᵥ s) =
      ((↑(√(beta (hA.vectorSpectralMeasure b) (k + 1))) : 𝕜) * s (Fin.last k)) •
        lanczosVec A b (k + 1) := by
  have ht (j : Fin (k + 1)) : (arnoldiMatrix A b (k + 1) *ᵥ s) j.castSucc =
      (lanczosMatrix A b (k + 1) *ᵥ s) j := by
    simp only [mulVec, dotProduct, arnoldiMatrix_castSucc]
  rw [mulVec_mulVec, mul_arnoldiBasis, ← mulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc, hA.arnoldiMatrix_mulVec_last]
  simp only [ht, arnoldiBasis_apply, Fin.val_castSucc, Fin.val_last]
  rw [mulVec, dotProduct]
  simp only [arnoldiBasis_apply, add_sub_cancel_left, mul_comm]

/-- The squared Euclidean residual of a Ritz vector. The coefficient vector need not
be normalized and the identity remains valid at or beyond the grade. -/
theorem energyNorm_sq_ritz_residual (hA : A.IsHermitian) {θ : 𝕜} {s : Fin (k + 1) → 𝕜}
    (hθ : lanczosMatrix A b (k + 1) *ᵥ s = θ • s) :
    let y := arnoldiBasis A b (k + 1) *ᵥ s
    energyNorm 1 (A *ᵥ y - θ • y) ^ 2 =
      beta (hA.vectorSpectralMeasure b) (k + 1) * ‖s (Fin.last k)‖ ^ 2 := by
  have he := hA.mulVec_arnoldiBasis_sub b s
  rw [hθ, mulVec_smul] at he
  dsimp only
  rw [he, energyNorm_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, Real.sq_sqrt (beta_nonneg _ _)]
  by_cases hq : lanczosVec A b (k + 1) = 0
  · have hg := lanczosVec_eq_zero_iff.mp hq
    rw [hA.finrank_krylov_card] at hg
    have hn : (hA.vectorSpectralMeasure b).support.encard ≤ (↑(k + 1 : ℕ)) := by
      rw [← (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq]
      exact Nat.cast_le.mpr hg
    have hz := beta_eq_zero_of_encard_le (fun _ ↦ hA.integrable_vectorSpectralMeasure b _) hn
    rw [hz, zero_mul, zero_mul]
  · simp [energyNorm_def, star_lanczosVec_dotProduct_self hq]

/-- **Kato–Temple enclosure for a Ritz value.** If `θ` lies in `(a, c)` and every
eigenvalue of `A` in that interval equals `λ₀`, a unit eigenvector of the Lanczos
matrix gives a two-sided estimate using only its last entry and the next coefficient.
At the grade this forces `θ = λ₀`. -/
theorem kato_temple_ritz (hA : A.IsHermitian) {θ a c lam : ℝ} {s : Fin (k + 1) → 𝕜}
    (hk : k + 1 ≤ (hA.vectorSpectralMeasure b).support.ncard)
    (hs : star s ⬝ᵥ s = 1) (hθ : lanczosMatrix A b (k + 1) *ᵥ s = (θ : 𝕜) • s)
    (ha : a < θ) (hc : θ < c) (hlam : lam ∈ Set.Icc a c)
    (hu : ∀ i, hA.eigenvalues i ∈ Set.Ioo a c → hA.eigenvalues i = lam) :
    let ε₂ := beta (hA.vectorSpectralMeasure b) (k + 1) * ‖s (Fin.last k)‖ ^ 2
    (-ε₂ / (θ - a) ≤ θ - lam ∧ θ - lam ≤ ε₂ / (c - θ)) := by
  let y := arnoldiBasis A b (k + 1) *ᵥ s
  let x : EuclideanSpace 𝕜 ι := WithLp.toLp 2 y
  let T := toEuclideanCLM (n := ι) (𝕜 := 𝕜) A
  have hT : T.toLinearMap.IsSymmetric := by
    rw [show T.toLinearMap = toEuclideanLin A from coe_toEuclideanCLM_eq_toEuclideanLin A]
    exact isSymmetric_toEuclideanLin_iff.mpr hA
  have hx : ‖x‖ = 1 := by
    have hQ := conjTranspose_arnoldiBasis_mul_arnoldiBasis
      ((hA.finrank_krylov b (k + 1)).trans (min_eq_left hk))
    rw [show x = WithLp.toLp 2 y from rfl, ← energyNorm_one, energyNorm_def, one_mulVec]
    dsimp only [y]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ, one_mulVec, hs, RCLike.one_re,
      Real.sqrt_one]
  have hy : star y ⬝ᵥ A *ᵥ y = (θ : 𝕜) := by
    dsimp only [y]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← lanczosMatrix_eq, hθ,
      dotProduct_smul, hs, smul_eq_mul, mul_one]
  have hr : T.rayleighQuotient x = θ := by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hx,
      one_pow, div_one, ← inner_conj_symm, RCLike.conj_re]
    dsimp only [T, x]
    rw [toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hy,
      RCLike.ofReal_re]
  have hspec (μ : ℝ) (hm : Module.End.HasEigenvalue T.toLinearMap (μ : 𝕜))
      (hi : μ ∈ Set.Ioo a c) : μ = lam := by
    have hmem : (μ : 𝕜) ∈ spectrum 𝕜 (toLpLin 2 2 A) := hm.mem_spectrum
    rw [spectrum_toLpLin, hA.spectrum_eq_image_range] at hmem
    obtain ⟨_, ⟨i, rfl⟩, he⟩ := hmem
    obtain rfl := RCLike.ofReal_injective he
    exact hu i hi
  have ht := T.kato_temple hT (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
    (ha.trans_eq hr.symm) (hr.trans_lt hc) hlam hspec
  have he := hA.energyNorm_sq_ritz_residual hθ
  simp only [energyNorm_one, WithLp.toLp_sub, WithLp.toLp_smul] at he
  rw [hr, hx, one_pow, div_one] at ht
  dsimp only [T, x, y] at ht
  rwa [toEuclideanCLM_toLp, he] at ht

end Matrix.IsHermitian
