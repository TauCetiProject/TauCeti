/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Sobolev
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Group.NearbyNorm

/-!
# The Sobolev spaces `W^{1,p}` of the capped surface and their Sobolev embedding

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0` (`TauCeti.Floer.cappedExchangePerturbation`), whose domain is
the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`). Gluing a Floer cylinder to an end of
a member of this family corrects an approximate solution by the Newton iteration of the nonlinear
Floer operator, which is defined on increments that are continuous, so that they can be inserted
into the nonlinear coefficients `J(u)` and `X_K(u)`; its Sobolev setting is therefore `W^{1,p}`
with `p > 2`, in the metric `ρ |dw|²` for the cylindrical weight of the capped surface
`ρ(w) = max(|w|², 1/4)⁻¹ + |w - 1|⁻²` (`TauCeti.Floer.cappedCylindricalWeight`).

This file proves that this weight has bounded geometry
(`TauCeti.Floer.hasBoundedGeometry_cappedCylindricalWeight`): the ball of radius `1 / (4 √(ρ z))`
about a point `z` of `ℂ ∖ {1}` stays in `ℂ ∖ {1}`, and on it `ρ` stays within the factor `16` of
`ρ z`. Indeed `1 / √(ρ z)` is at most the distance `|w - 1|` from `z` to the puncture
(`TauCeti.Floer.inv_sqrt_cappedCylindricalWeight_le_norm_sub_one`), so on the ball this distance
changes by at most half, and at most `1 + |w|`
(`TauCeti.Floer.inv_sqrt_cappedCylindricalWeight_le`), so on the ball `max(|w|², 1/4)` changes by
at most the factor `16`. Consequently the Sobolev space
`TauCeti.ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p` embeds continuously into
the bounded continuous functions for `2 < p < ∞`
(`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`).

The capped surface is the plane minus one point (`TauCeti.Floer.finite_compl_cappedDomain`), so the
Newton iteration of a conformal metric applies on it with the bound on the reference map required
on `ℂ ∖ {1}` only (`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces, and Section 3.1, on Sobolev
  spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

open Metric Set

namespace TauCeti.Floer

/-- The capped surface `ℂ ∖ {1}` is the plane minus one point. -/
theorem finite_compl_cappedDomain : cappedDomainᶜ.Finite := by
  rw [show cappedDomain = {z | Complex.equivRealProdCLM.symm z ≠ 1} from
    Set.ext fun _ ↦ mem_cappedDomain]
  exact finite_compl_setOf_equivRealProdCLM_symm_ne 1

/-- Moving `w` by at most `(1 + |w|) / 2` changes `max(|w|², 1/4)⁻¹` by at most the factor `16`,
in either direction. -/
private theorem inv_max_normSq_le_of_norm_sub_le {w w' : ℂ} (h : ‖w' - w‖ ≤ (1 + ‖w‖) / 2) :
    (max (Complex.normSq w') (1 / 4))⁻¹ ≤ 16 * (max (Complex.normSq w) (1 / 4))⁻¹ ∧
      (max (Complex.normSq w) (1 / 4))⁻¹ ≤ 16 * (max (Complex.normSq w') (1 / 4))⁻¹ := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  set a := ‖w‖
  set b := ‖w'‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hba : b ≤ a + (1 + a) / 2 := (norm_le_norm_add_norm_sub' w' w).trans (by linarith)
  have hab : a ≤ b + (1 + a) / 2 := by
    refine (norm_le_norm_add_norm_sub' w w').trans ?_
    rw [norm_sub_rev]
    linarith
  set m := max (a ^ 2) (1 / 4)
  set m' := max (b ^ 2) (1 / 4)
  have hm : 0 < m := lt_max_of_lt_right (by norm_num)
  have hm' : 0 < m' := lt_max_of_lt_right (by norm_num)
  have hma : a ^ 2 ≤ m := le_max_left _ _
  have hmq : (1 : ℝ) / 4 ≤ m := le_max_right _ _
  have hmb : b ^ 2 ≤ m' := le_max_left _ _
  have hmq' : (1 : ℝ) / 4 ≤ m' := le_max_right _ _
  have hm'm : m' ≤ 16 * m := max_le (by nlinarith [sq_nonneg (a - 1)]) (by linarith)
  have hmm' : m ≤ 16 * m' := max_le (by nlinarith [sq_nonneg (2 * b - 1)]) (by linarith)
  constructor <;> rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)] <;> linarith

/-- **The cylindrical weight of the capped surface has bounded geometry**: the ball of radius
`1 / (4 √(ρ z))` about a point `z` of `ℂ ∖ {1}` lies in `ℂ ∖ {1}`, and on it the weight
`ρ(w) = max(|w|², 1/4)⁻¹ + |w - 1|⁻²` stays within the factor `16` of `ρ z`. -/
theorem hasBoundedGeometry_cappedCylindricalWeight :
    ConformalSobolev.HasBoundedGeometry cappedDomain cappedCylindricalWeight where
  isWeight := by
    rw [show cappedDomain = {z | Complex.equivRealProdCLM.symm z ≠ 1} from
      Set.ext fun _ ↦ mem_cappedDomain]
    exact isWeight_cappedCylindricalWeight
  exists_ball := by
    refine ⟨1 / 4, by norm_num, 16, fun z hz y hy ↦ ?_⟩
    have h₁ : Complex.equivRealProdCLM.symm z ≠ 1 := mem_cappedDomain.1 hz
    rw [cappedCylindricalWeight_apply y, cappedCylindricalWeight_apply z,
      Complex.normSq_eq_norm_sq (_ - 1), Complex.normSq_eq_norm_sq (_ - 1)]
    set w := Complex.equivRealProdCLM.symm z
    set w' := Complex.equivRealProdCLM.symm y
    set r := (√(cappedCylindricalWeight z))⁻¹
    -- The complex distance between the two points is at most `r / 2`.
    have hd : ‖w' - w‖ ≤ r / 2 := by
      rw [← map_sub]
      refine (norm_equivRealProdCLM_symm_le_two_mul _).trans ?_
      have h := mem_ball_iff_norm.1 hy
      have h4 : (1 : ℝ) / 4 / √(cappedCylindricalWeight z) = r / 4 := by ring
      linarith
    have hr₁ : r ≤ ‖w - 1‖ := inv_sqrt_cappedCylindricalWeight_le_norm_sub_one h₁
    have hr : r ≤ 1 + ‖w‖ := inv_sqrt_cappedCylindricalWeight_le z
    -- The term `|w - 1|⁻²` changes by at most the factor `4`.
    have hw₁ : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h₁)
    have hd₁ : ‖(w' - 1) - (w - 1)‖ ≤ ‖w - 1‖ / 2 := by rw [sub_sub_sub_cancel_right]; linarith
    have hB₁ := inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half hd₁
    have hB₂ := inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half hd₁
    have hp₁ := (half_pos hw₁).trans_le (half_norm_le_norm_of_norm_sub_le_half hd₁)
    -- The term `max(|w|², 1/4)⁻¹` changes by at most the factor `16`.
    have hA := inv_max_normSq_le_of_norm_sub_le (w := w) (w' := w') (by linarith)
    exact ⟨mem_cappedDomain.2 (sub_ne_zero.1 (norm_pos_iff.1 hp₁)), by linarith [hA.1],
      by linarith [hA.2]⟩

end TauCeti.Floer
