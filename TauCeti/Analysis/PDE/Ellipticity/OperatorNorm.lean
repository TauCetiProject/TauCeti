/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive

/-!
# Elliptic operators from an operator-norm bound

An operator `M` on Euclidean space with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for every `ξ` and `‖M‖ ≤ Λ` is elliptic
with constant `λ` and bounded by `Λ`, by the Cauchy–Schwarz inequality
(`TauCeti.PDE.mem_ellipticCLMSet_of_le_inner_of_norm_le`). In particular, the conjugate
`e ∘ T ∘ e⁻¹` of an operator `T` of a real inner product space by a linear isometry `e` onto
Euclidean space keeps the constants of `T` (`TauCeti.PDE.comp_comp_mem_ellipticCLMSet`).

Conversely, an elliptic matrix is close to a multiple of the identity in operator norm, so the
operator `-div (a ∇u)` is a perturbation of a multiple of the Laplacian. For a matrix `A` with the
inverse-coercive bounds `λ ‖ξ‖² ≤ ξ · A ξ` and `Λ⁻¹ ‖ξ‖² ≤ ξ · A⁻¹ ξ`, the map `ξ ↦ ξ - Λ⁻¹ A ξ` has
norm at most `√(1 - λ / Λ) < 1` (`TauCeti.PDE.norm_sub_inv_smul_toEuclideanCLM_apply_le`). For a
uniformly elliptic coefficient matrix `a(x)` with operator bound `Λ`, whose inverse-coercive upper
constant is `Λ² / λ`, this says that `ξ ↦ ξ - (λ / Λ²) a(x) ξ` has norm at most
`√(1 - (λ / Λ)²) < 1` (`TauCeti.PDE.UniformlyEllipticOn.norm_sub_smul_toEuclideanCLM_apply_le`).
-/

public section

open scoped InnerProductSpace Matrix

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

/-- **Inverse-coercive matrices are close to a multiple of the identity.** If a matrix `A`, not
necessarily symmetric, satisfies `λ ‖ξ‖² ≤ ξ · A ξ` and `Λ⁻¹ ‖ξ‖² ≤ ξ · A⁻¹ ξ` for every `ξ`, with
`0 < λ ≤ Λ`, then `‖ξ - Λ⁻¹ A ξ‖ ≤ √(1 - λ / Λ) ‖ξ‖`: inverse coercivity gives
`‖A ξ‖² ≤ Λ ξ · A ξ`, so `‖ξ - Λ⁻¹ A ξ‖² ≤ ‖ξ‖² - Λ⁻¹ ξ · A ξ`. -/
theorem norm_sub_inv_smul_toEuclideanCLM_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hlower : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A *ᵥ ξ))
    (hinv : ∀ ξ : EuclideanSpace ℝ ι, Lam⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A⁻¹ *ᵥ ξ))
    (ξ : EuclideanSpace ℝ ι) :
    ‖ξ - Lam⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ‖ ≤ √(1 - lam / Lam) * ‖ξ‖ := by
  have hLam : 0 < Lam := hlam.trans_le hle
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ‖ ^ 2 ≤ Lam * (ξ ⬝ᵥ (A *ᵥ ξ)) := by
    simpa only [← Matrix.toEuclideanCLM_toLp, WithLp.toLp_ofLp] using
      norm_mulVec_sq_le_of_inverse_lower_bound hLam hinv ξ
  have h1 : 0 ≤ 1 - lam / Lam := sub_nonneg.2 ((div_le_one hLam).2 hle)
  rw [← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_mul h1]
  refine Real.le_sqrt_of_sq_le ?_
  rw [@norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLam.le),
    Matrix.inner_toEuclideanCLM, mul_pow]
  calc ‖ξ‖ ^ 2 - 2 * (Lam⁻¹ * (ξ ⬝ᵥ (A *ᵥ ξ))) +
        Lam⁻¹ ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ‖ ^ 2
      ≤ ‖ξ‖ ^ 2 - 2 * (Lam⁻¹ * (ξ ⬝ᵥ (A *ᵥ ξ))) +
          Lam⁻¹ ^ 2 * (Lam * (ξ ⬝ᵥ (A *ᵥ ξ))) := by gcongr
    _ = ‖ξ‖ ^ 2 - Lam⁻¹ * (ξ ⬝ᵥ (A *ᵥ ξ)) := by
        field_simp
        ring
    _ ≤ ‖ξ‖ ^ 2 - Lam⁻¹ * (lam * ‖ξ‖ ^ 2) := by
        gcongr
        exact hlower ξ
    _ = (1 - lam / Lam) * ‖ξ‖ ^ 2 := by ring

/-- **Uniformly elliptic coefficients are close to a multiple of the identity.** If `a` is
uniformly elliptic with constants `0 < λ ≤ Λ` at `x`, then `ξ ↦ ξ - (λ / Λ²) a(x) ξ` is a
contraction: `‖ξ - (λ / Λ²) a(x) ξ‖ ≤ √(1 - (λ / Λ)²) ‖ξ‖`. This is
`TauCeti.PDE.norm_sub_inv_smul_toEuclideanCLM_apply_le` for the inverse-coercive upper constant
`Λ² / λ` of `a(x)`. -/
theorem UniformlyEllipticOn.norm_sub_smul_toEuclideanCLM_apply_le {ι X : Type*} [Fintype ι]
    [DecidableEq ι] {Ω : Set X} {a : X → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) (ξ : EuclideanSpace ℝ ι) :
    ‖ξ - (lam / Lam ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) ξ‖ ≤
      √(1 - (lam / Lam) ^ 2) * ‖ξ‖ := by
  have hlower : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ) := by
    simpa only [Matrix.toQuadraticForm'_apply] using h.lower_bound hx
  have hle : lam ≤ Lam ^ 2 / lam :=
    (le_div_iff₀ h.pos).2 (by nlinarith [mul_self_le_mul_self h.pos.le h.le])
  have hρ : (lam / Lam) ^ 2 = lam / (Lam ^ 2 / lam) := by rw [div_div_eq_mul_div, div_pow, sq lam]
  rw [← inv_div (Lam ^ 2) lam, hρ]
  exact norm_sub_inv_smul_toEuclideanCLM_apply_le h.pos hle hlower
    (inverse_quadratic_lower_bound_of_bounds h.pos hlower (h.upper_bound hx)) ξ

end PDE

end TauCeti
