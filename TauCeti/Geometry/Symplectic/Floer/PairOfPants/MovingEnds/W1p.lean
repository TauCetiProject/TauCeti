/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Group.NearbyNorm

/-!
# The Sobolev spaces `W^{1,p}` of a sphere with moving input ends and their Sobolev embedding

The associativity of the pair-of-pants product is proved with a family of spheres whose input
punctures move in `ℂ` while the output stays at `∞` (`TauCeti.Floer.associativityPerturbation`).
For centers `c i`, the sphere with moving input ends is the plane minus the centers, with the
conformal metric `ρ |dw|²` for the cylindrical weight `ρ(w) = ∑ i |w - c i|⁻² + (1 + |w|²)⁻¹`
(`TauCeti.Floer.movingEndsWeight`). Gluing a Floer cylinder to an end of a member of the family
corrects an approximate solution by the Newton iteration of the nonlinear Floer operator, which is
defined on increments that are continuous, so that they can be inserted into the nonlinear
coefficients `J(u)` and `X_K(u)`; its Sobolev setting is therefore `W^{1,p}` with `p > 2`.

This file proves that this weight has bounded geometry for every choice of centers
(`TauCeti.Floer.hasBoundedGeometry_movingEndsWeight`): the ball of radius `1 / (4 √(ρ z))` about a
point `z` of the plane minus the centers stays off the centers, and on it `ρ` stays within the
factor `8` of `ρ z`. Indeed `1 / √(ρ z)` is at most the distance `|w - c i|` to each center
(`TauCeti.Floer.inv_sqrt_movingEndsWeight_le_norm_sub`), so on the ball each of these distances
changes by at most half, and at most `1 + |w|` (`TauCeti.Floer.inv_sqrt_movingEndsWeight_le`), so on
the ball `1 + |w|²` changes by at most the factor `8`. Consequently the Sobolev space
`TauCeti.ConformalSobolev.W1p` of the sphere with moving input ends embeds continuously into the
bounded continuous functions for `2 < p < ∞` (`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`).

The sphere with moving input ends is the plane minus finitely many points
(`TauCeti.finite_compl_setOf_forall_equivRealProdCLM_symm_ne`), so the Newton iteration of a
conformal metric applies on it with the bound on the reference map required off the centers only
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces, and Section 3.1, on Sobolev
  spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

open Metric Set

namespace TauCeti.Floer

variable {ι : Type*} [Fintype ι]

/-- Moving `w` by at most `(1 + |w|) / 2` changes `(1 + |w|²)⁻¹` by at most the factor `8`, in
either direction. -/
private theorem inv_one_add_norm_sq_le_of_norm_sub_le {w w' : ℂ} (h : ‖w' - w‖ ≤ (1 + ‖w‖) / 2) :
    (1 + ‖w'‖ ^ 2)⁻¹ ≤ 8 * (1 + ‖w‖ ^ 2)⁻¹ ∧ (1 + ‖w‖ ^ 2)⁻¹ ≤ 8 * (1 + ‖w'‖ ^ 2)⁻¹ := by
  set a := ‖w‖
  set b := ‖w'‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hba : b ≤ a + (1 + a) / 2 := (norm_le_norm_add_norm_sub' w' w).trans (by linarith)
  have hab : a ≤ b + (1 + a) / 2 := by
    refine (norm_le_norm_add_norm_sub' w w').trans ?_
    rw [norm_sub_rev]
    linarith
  constructor <;> rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  · nlinarith [sq_nonneg (2 * b - 1)]
  · nlinarith [sq_nonneg (a - 1)]

/-- **The cylindrical weight of a sphere with moving input ends has bounded geometry**: the ball
of radius `1 / (4 √(ρ z))` about a point `z` of the plane minus the centers `c i` lies off the
centers, and on it the weight `ρ(w) = ∑ i |w - c i|⁻² + (1 + |w|²)⁻¹` stays within the factor `8` of
`ρ z`. -/
theorem hasBoundedGeometry_movingEndsWeight (c : ι → ℂ) :
    ConformalSobolev.HasBoundedGeometry {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) where
  isWeight := isWeight_movingEndsWeight c
  exists_ball := by
    refine ⟨1 / 4, by norm_num, 8, fun z hz y hy ↦ ?_⟩
    rw [movingEndsWeight_apply c y, movingEndsWeight_apply c z]
    set w := Complex.equivRealProdCLM.symm z
    set w' := Complex.equivRealProdCLM.symm y
    set r := (√(movingEndsWeight c z))⁻¹
    -- The complex distance between the two points is at most `r / 2`.
    have hd : ‖w' - w‖ ≤ r / 2 := by
      rw [← map_sub]
      refine (norm_equivRealProdCLM_symm_le_two_mul _).trans ?_
      have h := mem_ball_iff_norm.1 hy
      have h4 : (1 : ℝ) / 4 / √(movingEndsWeight c z) = r / 4 := by ring
      linarith
    -- Each term `|w - c i|⁻²` changes by at most the factor `4`.
    have hdi (i : ι) : ‖(w' - c i) - (w - c i)‖ ≤ ‖w - c i‖ / 2 := by
      rw [sub_sub_sub_cancel_right]
      linarith [inv_sqrt_movingEndsWeight_le_norm_sub (c := c) i (hz i)]
    have hS₁ : ∑ i, (‖w' - c i‖ ^ 2)⁻¹ ≤ 4 * ∑ i, (‖w - c i‖ ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half (hdi i)
    have hS₂ : 4⁻¹ * ∑ i, (‖w - c i‖ ^ 2)⁻¹ ≤ ∑ i, (‖w' - c i‖ ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half (hdi i)
    -- The term `(1 + |w|²)⁻¹` changes by at most the factor `8`.
    have hr : r ≤ 1 + ‖w‖ := inv_sqrt_movingEndsWeight_le c z
    have hT := inv_one_add_norm_sq_le_of_norm_sub_le (w := w) (w' := w') (by linarith)
    refine ⟨fun i ↦ ?_, by linarith [hT.1], by linarith [hT.2]⟩
    have hp := (half_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz i)))).trans_le
      (half_norm_le_norm_of_norm_sub_le_half (hdi i))
    exact sub_ne_zero.1 (norm_pos_iff.1 hp)

end TauCeti.Floer
