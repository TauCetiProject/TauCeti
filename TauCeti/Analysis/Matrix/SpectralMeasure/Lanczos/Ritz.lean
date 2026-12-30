/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.SpectralMeasure.Lanczos
import TauCeti.Analysis.InnerProductSpace.Spectral.KatoTemple
import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Ritz residuals in the Lanczos method

For a Hermitian matrix `A`, write `Qₘ` for the first `m` Lanczos vectors and `Tₘ = Qₘᴴ A Qₘ`.
If `Tₘ s = θ s`, the residual of the lifted vector `Qₘ s` is a multiple of the next Lanczos
vector. Its squared Euclidean norm is the recurrence coefficient `βₘ` times the squared
modulus of the last coordinate of `s`. This also holds at breakdown, when `βₘ = 0`.

Suppose `m` is at most the grade of the starting vector and `s` is a unit vector. Then
`Qₘ s` is a unit vector with Rayleigh quotient `θ`. For `θ ∈ (a, c)`, let `λ₀ ∈ [a, c]` be a
candidate such that every eigenvalue of `A` in `(a, c)` equals `λ₀`. The Kato–Temple bound
estimates `θ - λ₀` without assuming such an eigenvalue exists. When one does, the bound
encloses that eigenvalue.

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

/-- **Kato–Temple enclosure for a Ritz value.** Suppose `k + 1` is at most the grade
of `b` and `s` is a unit eigenvector of the Lanczos matrix with eigenvalue `θ ∈ (a, c)`.
For any candidate `λ₀ ∈ [a, c]` such that every eigenvalue of `A` in `(a, c)` equals `λ₀`,
the last entry of `s` and the next recurrence coefficient give a two-sided bound on
`θ - λ₀`. The interval need not contain an eigenvalue. At the grade, `θ = λ₀`. -/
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
  have hlin : T.toLinearMap = toEuclideanLin A := coe_toEuclideanCLM_eq_toEuclideanLin A
  have hT : T.toLinearMap.IsSymmetric := by
    rw [hlin]
    exact isSymmetric_toEuclideanLin_iff.mpr hA
  have hx : ‖x‖ = 1 := by
    have hQ := conjTranspose_arnoldiBasis_mul_arnoldiBasis
      ((hA.finrank_krylov b (k + 1)).trans (min_eq_left hk))
    dsimp only [x, y]
    rw [norm_toLp_mulVec_of_conjTranspose_mul_self hQ s, ← energyNorm_one, energyNorm_def,
      one_mulVec, hs, RCLike.one_re, Real.sqrt_one]
  have hy : star y ⬝ᵥ A *ᵥ y = (θ : 𝕜) := by
    dsimp only [y]
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, ← lanczosMatrix_eq, hθ,
      dotProduct_smul, hs, smul_eq_mul, mul_one]
  have hr : T.rayleighQuotient x = θ := by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hx,
      one_pow, div_one, ← ContinuousLinearMap.coe_coe, hlin,
      re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]
    simp only [x, hy, RCLike.ofReal_re]
  have hspec (μ : ℝ) (hm : Module.End.HasEigenvalue T.toLinearMap (μ : 𝕜))
      (hi : μ ∈ Set.Ioo a c) : μ = lam := by
    rw [hlin] at hm
    have hmem := hm.mem_spectrum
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
