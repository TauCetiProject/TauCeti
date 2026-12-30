/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Galerkin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The approximation property from a duality estimate

At a Galerkin level of a multigrid hierarchy, with fine matrix `A`, coarse matrix `A_c = pᴴ A p`
and restriction `r = pᴴ`, the vectors `y` with `r A y = 0` are the errors left by an exact
coarse-grid correction. If their Euclidean norm is at most `δ` times their energy norm, then
`‖A⁻¹ - p A_c⁻¹ r‖ ≤ δ²` (`TauCeti.LevelHierarchy.IsGalerkinLevel.l2_opNorm_inv_sub_coarse_le`),
and if moreover `δ ≥ 0`, then `‖(I - p A_c⁻¹ r A) x‖_A ≤ δ ‖A x‖`
(`TauCeti.LevelHierarchy.IsGalerkinLevel.energyNorm_coarseCorrection_mulVec_le`).

For the stiffness matrices of nested finite element spaces, Aubin–Nitsche duality bounds the `L²`
norm of the function with coordinates `y` by `C h ‖y‖_A`, where `h` is the coarse mesh size, if the
adjoint problem has `H²` regularity and the coarse space approximates `H²` functions to first order
in the energy norm. A stability bound `‖y‖ ≤ c ‖∑ yᵢ bᵢ‖_{L²}` for these `y` converts this to the
hypothesis on the coordinates, with the additional factor `c`: `δ = c C h`. For Lagrange elements,
see `TauCeti.exists_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 6.4.3 and Corollary 6.4.4, p. 162.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TauCeti.LevelHierarchy

variable {𝕜 : Type*} [RCLike 𝕜] {H : LevelHierarchy 𝕜}

/-- **The inverse defect in the energy norm.** At a Galerkin level, if every fine vector `y` with
`r A y = 0` satisfies `‖y‖ ≤ δ ‖y‖_A` for some `δ ≥ 0`, then
`‖(A⁻¹ - p A_c⁻¹ r) x‖_A ≤ δ ‖x‖` for every `x`. -/
theorem IsGalerkinLevel.energyNorm_inv_sub_coarse_mulVec_le {ℓ : ℕ} {δ : ℝ}
    (hG : H.IsGalerkinLevel ℓ) (hδ : 0 ≤ δ)
    (h : ∀ y, H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 →
      ‖WithLp.toLp 2 y‖ ≤ δ * energyNorm (H.A (ℓ + 1)) y)
    (x : Fin (H.size (ℓ + 1)) → 𝕜) :
    energyNorm (H.A (ℓ + 1))
        (((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) *ᵥ x) ≤ δ * ‖WithLp.toLp 2 x‖ := by
  have hpd := hG.posDef_fine
  have hQ := (posSemidef_inv_sub_coarse hG).isHermitian
  have horth := hG.toIsGalerkinProduct.restr_mul_mul_inv_sub_coarse hpd.isUnit
  have hQAQ := hG.toIsGalerkinProduct.inv_sub_coarse_mul_mul_self hpd.isUnit
  set Q := (H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ
  -- As `Q A Q = Q`, `‖Q x‖_A² = (Q x)* x ≤ ‖Q x‖ ‖x‖ ≤ δ ‖Q x‖_A ‖x‖`.
  have hsq : energyNorm (H.A (ℓ + 1)) (Q *ᵥ x) ^ 2 ≤ ‖WithLp.toLp 2 (Q *ᵥ x)‖ *
      ‖WithLp.toLp 2 x‖ := by
    have hdot : star (Q *ᵥ x) ⬝ᵥ (H.A (ℓ + 1) *ᵥ (Q *ᵥ x)) = star (Q *ᵥ x) ⬝ᵥ x := by
      rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, star_mulVec_dotProduct, hQ.eq, hQAQ]
    rw [hpd.posSemidef.energyNorm_sq, hdot]
    have := re_inner_le_norm (𝕜 := 𝕜) (WithLp.toLp 2 (Q *ᵥ x)) (WithLp.toLp 2 x)
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
  have hy := h (Q *ᵥ x) (by
    simpa only [mulVec_mulVec, Matrix.mul_assoc, zero_mulVec] using congrArg (· *ᵥ x) horth)
  rcases (energyNorm_nonneg (H.A (ℓ + 1)) (Q *ᵥ x)).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_right hy (norm_nonneg (WithLp.toLp 2 x))]

/-- **The approximation property from a duality estimate.** At a Galerkin level, if every fine
vector `y` with `r A y = 0` satisfies `‖y‖ ≤ δ ‖y‖_A`, then `‖A⁻¹ - p A_c⁻¹ r‖ ≤ δ²` in the `ℓ²`
operator norm. -/
theorem IsGalerkinLevel.l2_opNorm_inv_sub_coarse_le {ℓ : ℕ} {δ : ℝ} (hG : H.IsGalerkinLevel ℓ)
    (h : ∀ y, H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 →
      ‖WithLp.toLp 2 y‖ ≤ δ * energyNorm (H.A (ℓ + 1)) y) :
    ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ δ ^ 2 := by
  have h' (y) (hy : H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0) :
      ‖WithLp.toLp 2 y‖ ≤ |δ| * energyNorm (H.A (ℓ + 1)) y :=
    (h y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self δ) (energyNorm_nonneg _ _))
  refine l2_opNorm_le_of_forall_norm_mulVec_le _ (sq_nonneg δ) fun x ↦ ?_
  refine (h' _ ?_).trans ?_
  · simpa only [mulVec_mulVec, Matrix.mul_assoc, zero_mulVec] using congrArg (· *ᵥ x.ofLp)
      (hG.toIsGalerkinProduct.restr_mul_mul_inv_sub_coarse hG.posDef_fine.isUnit)
  · rw [← sq_abs, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg δ)
    simpa only [WithLp.toLp_ofLp] using
      hG.energyNorm_inv_sub_coarse_mulVec_le (abs_nonneg δ) h' (WithLp.ofLp x)

/-- **The approximation property in the energy norm** (Brenner–Scott, Corollary 6.4.4). At a
Galerkin level, if every fine vector `y` with `r A y = 0` satisfies `‖y‖ ≤ δ ‖y‖_A` for some
`δ ≥ 0`, then the coarse-grid correction, which is the energy projection onto the complement of
the coarse space, satisfies `‖(I - p A_c⁻¹ r A) x‖_A ≤ δ ‖A x‖`. -/
theorem IsGalerkinLevel.energyNorm_coarseCorrection_mulVec_le {ℓ : ℕ} {δ : ℝ}
    (hG : H.IsGalerkinLevel ℓ) (hδ : 0 ≤ δ)
    (h : ∀ y, H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 →
      ‖WithLp.toLp 2 y‖ ≤ δ * energyNorm (H.A (ℓ + 1)) y)
    (x : Fin (H.size (ℓ + 1)) → 𝕜) :
    energyNorm (H.A (ℓ + 1)) (H.coarseCorrection ℓ *ᵥ x) ≤
      δ * ‖WithLp.toLp 2 (H.A (ℓ + 1) *ᵥ x)‖ := by
  rw [H.coarseCorrection_eq_sub_mul ℓ hG.posDef_fine.isUnit, ← mulVec_mulVec]
  exact hG.energyNorm_inv_sub_coarse_mulVec_le hδ h _

end TauCeti.LevelHierarchy
