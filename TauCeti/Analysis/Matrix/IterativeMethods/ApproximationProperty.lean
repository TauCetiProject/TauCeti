/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Galerkin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The approximation property from a duality estimate

At a Galerkin level of a multigrid hierarchy, with fine matrix `A`, coarse matrix `A_c = pᴴ A p`
and restriction `r = pᴴ`, the vectors `y` with `pᴴ A y = 0` are the errors left by an exact
coarse-grid correction. If their Euclidean norm is at most `δ` times their energy norm, then

`‖A⁻¹ - p A_c⁻¹ r‖ ≤ δ²` and `‖(I - p A_c⁻¹ r A) x‖_A ≤ δ ‖A x‖`

(`TauCeti.LevelHierarchy.IsGalerkinLevel.l2_opNorm_inv_sub_coarse_le`,
`TauCeti.LevelHierarchy.IsGalerkinLevel.energyNorm_coarseCorrection_mulVec_le`). For finite element
matrices the hypothesis is the Aubin–Nitsche duality estimate, which gains one power of the mesh
size over the energy norm.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 6.4.3 and Corollary 6.4.4, p. 162.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TauCeti.LevelHierarchy

variable {𝕜 : Type*} [RCLike 𝕜] {H : LevelHierarchy 𝕜}

/-- At a Galerkin level, `pᴴ A (A⁻¹ - p A_c⁻¹ r) = 0`: the inverse defect maps into the fine
vectors that are `A`-orthogonal to the range of the prolongation. -/
theorem IsGalerkinLevel.conjTranspose_prol_mul_mul_inv_sub_coarse {ℓ : ℕ}
    (hG : H.IsGalerkinLevel ℓ) :
    (H.prol ℓ)ᴴ * H.A (ℓ + 1) * ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) = 0 := by
  have hA := (isUnit_iff_isUnit_det _).1 hG.posDef_fine.isUnit
  have hAc := (isUnit_iff_isUnit_det _).1 hG.isUnit_coarse
  rw [← hG.restr_eq, Matrix.mul_assoc, Matrix.mul_sub, mul_nonsing_inv _ hA, Matrix.mul_sub,
    Matrix.mul_one]
  simp only [← Matrix.mul_assoc]
  rw [← hG.coarse_eq, mul_nonsing_inv _ hAc, Matrix.one_mul, sub_self]

/-- **The inverse defect in the energy norm.** At a Galerkin level, if every fine vector `y` with
`pᴴ A y = 0` satisfies `‖y‖ ≤ δ ‖y‖_A` for some `δ ≥ 0`, then
`‖(A⁻¹ - p A_c⁻¹ r) x‖_A ≤ δ ‖x‖` for every `x`. -/
theorem IsGalerkinLevel.energyNorm_inv_sub_coarse_mulVec_le {ℓ : ℕ} {δ : ℝ}
    (hG : H.IsGalerkinLevel ℓ) (hδ : 0 ≤ δ)
    (h : ∀ y, (H.prol ℓ)ᴴ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 →
      ‖WithLp.toLp 2 y‖ ≤ δ * energyNorm (H.A (ℓ + 1)) y)
    (x : Fin (H.size (ℓ + 1)) → 𝕜) :
    energyNorm (H.A (ℓ + 1))
        (((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) *ᵥ x) ≤ δ * ‖WithLp.toLp 2 x‖ := by
  have hpd := hG.posDef_fine
  have hA := (isUnit_iff_isUnit_det _).1 hpd.isUnit
  have hQ := (posSemidef_inv_sub_coarse hG).isHermitian
  have horth := hG.conjTranspose_prol_mul_mul_inv_sub_coarse
  set Q := (H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ with hQdef
  -- `Q A Q = Q`, since `A Q = 1 - A p A_c⁻¹ r` and `Q A p = (pᴴ A Q)ᴴ = 0`.
  have hQAp : Q * H.A (ℓ + 1) * H.prol ℓ = 0 := by
    have := congrArg conjTranspose horth
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hQ.eq,
      hpd.isHermitian.eq, conjTranspose_zero, ← Matrix.mul_assoc] at this
  have hQAQ : Q * H.A (ℓ + 1) * Q = Q := by
    nth_rw 2 [hQdef]
    rw [Matrix.mul_sub, Matrix.mul_assoc Q, mul_nonsing_inv _ hA, Matrix.mul_one]
    simp only [← Matrix.mul_assoc]
    rw [hQAp, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  -- Hence `‖Q x‖_A² = (Q x)* x ≤ ‖Q x‖ ‖x‖ ≤ δ ‖Q x‖_A ‖x‖`.
  have hsq : energyNorm (H.A (ℓ + 1)) (Q *ᵥ x) ^ 2 ≤ ‖WithLp.toLp 2 (Q *ᵥ x)‖ *
      ‖WithLp.toLp 2 x‖ := by
    have hdot : star (Q *ᵥ x) ⬝ᵥ (H.A (ℓ + 1) *ᵥ (Q *ᵥ x)) = star (Q *ᵥ x) ⬝ᵥ x := by
      rw [star_mulVec, hQ.eq, ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        mulVec_mulVec, hQAQ]
    rw [hpd.posSemidef.energyNorm_sq, hdot]
    refine (RCLike.re_le_norm _).trans ?_
    have := norm_inner_le_norm (𝕜 := 𝕜) (WithLp.toLp 2 (Q *ᵥ x)) (WithLp.toLp 2 x)
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
  have hy := h (Q *ᵥ x) (by rw [mulVec_mulVec, mulVec_mulVec, horth, zero_mulVec])
  rcases (energyNorm_nonneg (H.A (ℓ + 1)) (Q *ᵥ x)).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_right hy (norm_nonneg (WithLp.toLp 2 x))]

/-- **The approximation property from a duality estimate.** At a Galerkin level, if every fine
vector `y` with `pᴴ A y = 0` satisfies `‖y‖ ≤ δ ‖y‖_A`, then `‖A⁻¹ - p A_c⁻¹ r‖ ≤ δ²` in the `ℓ²`
operator norm. -/
theorem IsGalerkinLevel.l2_opNorm_inv_sub_coarse_le {ℓ : ℕ} {δ : ℝ} (hG : H.IsGalerkinLevel ℓ)
    (h : ∀ y, (H.prol ℓ)ᴴ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 →
      ‖WithLp.toLp 2 y‖ ≤ δ * energyNorm (H.A (ℓ + 1)) y) :
    ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ δ ^ 2 := by
  have h' (y) (hy : (H.prol ℓ)ᴴ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0) :
      ‖WithLp.toLp 2 y‖ ≤ |δ| * energyNorm (H.A (ℓ + 1)) y :=
    (h y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self δ) (energyNorm_nonneg _ _))
  refine l2_opNorm_le_of_forall_norm_mulVec_le _ (sq_nonneg δ) fun x ↦ ?_
  refine (h' _ ?_).trans ?_
  · rw [mulVec_mulVec, mulVec_mulVec, hG.conjTranspose_prol_mul_mul_inv_sub_coarse, zero_mulVec]
  · rw [← sq_abs, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hG.energyNorm_inv_sub_coarse_mulVec_le (abs_nonneg δ) h' _) (abs_nonneg δ)

/-- **The approximation property in the energy norm** (Brenner–Scott, Corollary 6.4.4). At a
Galerkin level, if every fine vector `y` with `pᴴ A y = 0` satisfies `‖y‖ ≤ δ ‖y‖_A` for some
`δ ≥ 0`, then the coarse-grid correction, which is the energy projection onto the complement of
the coarse space, satisfies `‖(I - p A_c⁻¹ r A) x‖_A ≤ δ ‖A x‖`. -/
theorem IsGalerkinLevel.energyNorm_coarseCorrection_mulVec_le {ℓ : ℕ} {δ : ℝ}
    (hG : H.IsGalerkinLevel ℓ) (hδ : 0 ≤ δ)
    (h : ∀ y, (H.prol ℓ)ᴴ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 →
      ‖WithLp.toLp 2 y‖ ≤ δ * energyNorm (H.A (ℓ + 1)) y)
    (x : Fin (H.size (ℓ + 1)) → 𝕜) :
    energyNorm (H.A (ℓ + 1)) (H.coarseCorrection ℓ *ᵥ x) ≤
      δ * ‖WithLp.toLp 2 (H.A (ℓ + 1) *ᵥ x)‖ := by
  rw [H.coarseCorrection_eq_sub_mul ℓ hG.posDef_fine.isUnit, ← mulVec_mulVec]
  exact hG.energyNorm_inv_sub_coarse_mulVec_le hδ h _

end TauCeti.LevelHierarchy
