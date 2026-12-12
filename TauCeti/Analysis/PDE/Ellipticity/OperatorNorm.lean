/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Elliptic operators from an operator-norm bound

An operator `M` on Euclidean space with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for every `ξ` and `‖M‖ ≤ Λ` is elliptic
with constant `λ` and bounded by `Λ`, by the Cauchy–Schwarz inequality
(`TauCeti.PDE.mem_ellipticCLMSet_of_le_inner_of_norm_le`). In particular, the conjugate
`e ∘ T ∘ e⁻¹` of an operator `T` of a real inner product space by a linear isometry `e` onto
Euclidean space keeps the constants of `T` (`TauCeti.PDE.comp_comp_mem_ellipticCLMSet`).

Conversely, a uniformly elliptic coefficient matrix `a(x)` with constants `0 < λ ≤ Λ` is close to a
multiple of the identity in operator norm: `ξ ↦ ξ - (λ / Λ²) a(x) ξ` has norm at most
`√(1 - (λ / Λ)²) < 1` (`TauCeti.PDE.UniformlyEllipticOn.norm_sub_smul_toEuclideanCLM_apply_le`), so
the operator `-div (a ∇u)` is a perturbation of a multiple of the Laplacian.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

namespace PDE

/-- An operator with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for every `ξ` and operator norm at most `Λ` is elliptic
with constant `λ` and bounded by `Λ`. -/
theorem mem_ellipticCLMSet_of_le_inner_of_norm_le {ι : Type*} [Fintype ι] {lam Lam : ℝ}
    {M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hell : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ)
    (hM : ‖M‖ ≤ Lam) : M ∈ ellipticCLMSet lam Lam :=
  mem_ellipticCLMSet_iff.2 ⟨fun ξ => by rw [real_inner_comm]; exact hell ξ,
    fun η ξ => (abs_real_inner_le_norm _ _).trans <| by
      rw [mul_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (M.le_of_opNorm_le hM ξ) (norm_nonneg η)⟩

/-- Conjugating an operator `T` of `F` with `λ ‖ξ‖² ≤ ⟪T ξ, ξ⟫` for every `ξ` and `‖T‖ ≤ Λ` by a
linear isometry `e : F ≃ ℝ^ι` gives an elliptic operator with constant `λ` bounded by `Λ`. -/
theorem comp_comp_mem_ellipticCLMSet {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] (e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) {T : F →L[ℝ] F} {lam Lam : ℝ}
    (hT : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪T ξ, ξ⟫_ℝ) (hTΛ : ‖T‖ ≤ Lam) :
    (e : F →L[ℝ] EuclideanSpace ℝ ι) ∘L T ∘L (e.symm : EuclideanSpace ℝ ι →L[ℝ] F) ∈
      ellipticCLMSet lam Lam := by
  refine mem_ellipticCLMSet_of_le_inner_of_norm_le (fun ξ => ?_) ?_
  · rw [← e.symm.norm_map, ← e.symm.inner_map_map]
    simpa using hT (e.symm ξ)
  · rwa [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- **Uniformly elliptic coefficients are close to a multiple of the identity.** If `a` is
uniformly elliptic with constants `0 < λ ≤ Λ` at `x`, then `ξ ↦ ξ - (λ / Λ²) a(x) ξ` is a
contraction: `‖ξ - (λ / Λ²) a(x) ξ‖ ≤ √(1 - (λ / Λ)²) ‖ξ‖`. So `-div (a ∇u)` is a perturbation of
the Laplacian `-(Λ² / λ) Δ` of relative size `√(1 - (λ / Λ)²) < 1`. -/
theorem UniformlyEllipticOn.norm_sub_smul_toEuclideanCLM_apply_le {ι X : Type*} [Fintype ι]
    [DecidableEq ι] {Ω : Set X} {a : X → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) (ξ : EuclideanSpace ℝ ι) :
    ‖ξ - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) ξ‖ ≤
      √(1 - (lam / Lam) ^ 2) * ‖ξ‖ := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)
  have hlam := h.pos
  have hLam : 0 < Lam := hlam.trans_le h.le
  have hq : lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A ξ⟫_ℝ := by
    simpa only [A, Matrix.inner_toEuclideanCLM, Matrix.toQuadraticForm'_apply] using
      h.lower_bound hx ξ
  have hA : ‖A ξ‖ ≤ Lam * ‖ξ‖ := by
    refine (A.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← norm_matrixBilinearForm_eq_norm_toEuclideanCLM]
    exact h.opNorm_matrixBilinearForm_le hx
  have hsq : ‖ξ - (lam / Lam ^ 2) • A ξ‖ ^ 2 ≤ (1 - (lam / Lam) ^ 2) * ‖ξ‖ ^ 2 := by
    rw [@norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hA2 : ‖A ξ‖ ^ 2 ≤ Lam ^ 2 * ‖ξ‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hA 2
    calc ‖ξ‖ ^ 2 - 2 * (lam / Lam ^ 2 * ⟪ξ, A ξ⟫_ℝ) + (lam / Lam ^ 2 * ‖A ξ‖) ^ 2
        ≤ ‖ξ‖ ^ 2 - 2 * (lam / Lam ^ 2 * (lam * ‖ξ‖ ^ 2)) +
            (lam / Lam ^ 2) ^ 2 * (Lam ^ 2 * ‖ξ‖ ^ 2) := by
          rw [mul_pow]
          gcongr
      _ = (1 - (lam / Lam) ^ 2) * ‖ξ‖ ^ 2 := by
          field_simp
          ring
  have h1 : 0 ≤ 1 - (lam / Lam) ^ 2 := by
    rw [sub_nonneg, div_pow, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hlam.le h.le 2
  calc ‖ξ - (lam / Lam ^ 2) • A ξ‖ = √(‖ξ - (lam / Lam ^ 2) • A ξ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((1 - (lam / Lam) ^ 2) * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(1 - (lam / Lam) ^ 2) * ‖ξ‖ := by
        rw [Real.sqrt_mul h1, Real.sqrt_sq (norm_nonneg _)]

end PDE

end TauCeti
