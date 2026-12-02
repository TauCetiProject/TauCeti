/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev

/-!
# The Sobolev spaces `W^{1,p}` of the pair of pants and their Sobolev embedding

The nonlinear Floer operator on the pair of pants `S = ℂ ∖ {0, 1}` is defined on increments of a
map that are continuous, so that they can be inserted into the nonlinear coefficients `J(u)` and
`X_K(u)`; its Sobolev setting is therefore `W^{1,p}` with `p > 2`, in the metric that is
cylindrical on the three ends. In the coordinate `w` of `ℂ` this metric is `ρ |dw|²` for the
cylindrical weight `ρ(w) = |w|⁻² + |w - 1|⁻²` (`TauCeti.Floer.cylindricalWeight`).

This file proves that this weight has bounded geometry
(`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`): the ball of radius `1 / (4 √(ρ z))` about a
point `z` of `S` stays in `S`, and on it `ρ` stays within the factor `4` of `ρ z`. Indeed
`1 / √(ρ z)` is at most the distance from `z` to each of the punctures `0` and `1`
(`TauCeti.Floer.inv_sqrt_cylindricalWeight_le_norm_sub_endCenter`), so on the ball the distances to
`0` and to `1` change by at most half. Consequently the Sobolev space
`TauCeti.ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p` of
`TauCeti.Analysis.Sobolev.Conformal.W1p` embeds continuously into the bounded continuous functions
for `2 < p < ∞`, and the value of each of its elements has the continuous representative
`TauCeti.ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight`
(`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`). This is the hypothesis under which
the quasilinear section `TauCeti.quasilinearSection` describes the Floer operator near a map of the
pair of pants.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces, and Section 3.1, on Sobolev
  spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

open Metric Set MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.Floer

/-- If `w'` is within `‖w‖ / 2` of a point `w` of positive norm, then `w'` has positive norm and the
inverse squares of the two norms are within the factor `4` of each other. -/
private theorem pos_and_inv_sq_norm_le_and_le {E : Type*} [SeminormedAddCommGroup E] {w w' : E}
    (hw : 0 < ‖w‖) (h : ‖w' - w‖ ≤ ‖w‖ / 2) :
    0 < ‖w'‖ ∧ (‖w'‖ ^ 2)⁻¹ ≤ 4 * (‖w‖ ^ 2)⁻¹ ∧ (‖w‖ ^ 2)⁻¹ ≤ 4 * (‖w'‖ ^ 2)⁻¹ := by
  have h₁ : ‖w‖ / 2 ≤ ‖w'‖ := by
    have := norm_sub_norm_le w w'
    rw [norm_sub_rev] at this
    linarith
  have h₂ : ‖w'‖ ≤ 2 * ‖w‖ := by
    have := norm_le_norm_add_norm_sub' w' w
    linarith
  have hw' : 0 < ‖w'‖ := (half_pos hw).trans_le h₁
  refine ⟨hw', ?_, ?_⟩
  · calc (‖w'‖ ^ 2)⁻¹ ≤ ((‖w‖ / 2) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h₁ 2)
      _ = 4 * (‖w‖ ^ 2)⁻¹ := by rw [div_pow, inv_div]; ring
  · calc (‖w‖ ^ 2)⁻¹ ≤ ((‖w'‖ / 2) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      _ = 4 * (‖w'‖ ^ 2)⁻¹ := by rw [div_pow, inv_div]; ring

/-- **The cylindrical weight of the pair of pants has bounded geometry**: the ball of radius
`1 / (4 √(ρ z))` about a point `z` of `S = ℂ ∖ {0, 1}` lies in `S`, and on it the weight
`ρ(w) = |w|⁻² + |w - 1|⁻²` stays within the factor `4` of `ρ z`. -/
theorem hasBoundedGeometry_cylindricalWeight :
    ConformalSobolev.HasBoundedGeometry thricePuncturedSphereReal cylindricalWeight where
  isWeight := isWeight_cylindricalWeight
  exists_ball := by
    refine ⟨1 / 4, by norm_num, 4, fun z hz y hy ↦ ?_⟩
    obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
    set w := Complex.equivRealProdCLM.symm z
    set w' := Complex.equivRealProdCLM.symm y
    -- The complex distance is at most twice the distance in the sup norm of `ℝ × ℝ`.
    have hd : ‖w' - w‖ ≤ 2 * ‖y - z‖ := by
      rw [← map_sub]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
      linarith [norm_fst_le (y - z), norm_snd_le (y - z), Real.norm_eq_abs (y - z).1,
        Real.norm_eq_abs (y - z).2]
    have hyz : 2 * ‖y - z‖ ≤ (√(cylindricalWeight z))⁻¹ / 2 := by
      have h := mem_ball_iff_norm.1 hy
      have h4 : (1 : ℝ) / 4 / √(cylindricalWeight z) = (√(cylindricalWeight z))⁻¹ / 4 := by ring
      linarith
    have hr₀ : (√(cylindricalWeight z))⁻¹ ≤ ‖w‖ := by
      simpa only [endCenter_zero, sub_zero] using
        inv_sqrt_cylindricalWeight_le_norm_sub_endCenter zero (z := z)
          (by rw [endCenter_zero]; exact h₀)
    have hr₁ : (√(cylindricalWeight z))⁻¹ ≤ ‖w - 1‖ := by
      simpa only [endCenter_one] using
        inv_sqrt_cylindricalWeight_le_norm_sub_endCenter one (z := z)
          (by rw [endCenter_one]; exact h₁)
    obtain ⟨hp₀, a₁, a₂⟩ := pos_and_inv_sq_norm_le_and_le (norm_pos_iff.2 h₀)
      (by linarith : ‖w' - w‖ ≤ ‖w‖ / 2)
    obtain ⟨hp₁, b₁, b₂⟩ := pos_and_inv_sq_norm_le_and_le (w := w - 1) (w' := w' - 1)
      (norm_pos_iff.2 (sub_ne_zero.2 h₁)) (by rw [sub_sub_sub_cancel_right]; linarith)
    refine ⟨mem_thricePuncturedSphereReal_iff.2 ⟨norm_pos_iff.1 hp₀,
      sub_ne_zero.1 (norm_pos_iff.1 hp₁)⟩, ?_, ?_⟩ <;>
    · simp only [cylindricalWeight_apply, Complex.normSq_eq_norm_sq]
      linarith

end TauCeti.Floer
