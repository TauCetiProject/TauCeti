/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Analysis.Complex.EquivRealProd

/-!
# The Sobolev spaces `W^{1,p}` of a PSS plane and their Sobolev embedding

The nonlinear Floer operator of a PSS plane is defined on increments of a map that are continuous,
so that they can be inserted into the nonlinear coefficients `J(u)` and `X_K(u)`; its Sobolev
setting is therefore `W^{1,p}` with `p > 2`, in the metric that is Euclidean near the pole and
cylindrical on the end. In the coordinate `w` of `ℂ` this metric is `ρ |dw|²` for the cylindrical
weight `ρ(w) = (1 + |w|²)⁻¹` (`TauCeti.Floer.PSSPlane.cylindricalWeight`).

This file proves that this weight has bounded geometry
(`TauCeti.Floer.PSSPlane.hasBoundedGeometry_cylindricalWeight`): on the ball of radius
`1 / (4 √(ρ z))` about any point `z`, the weight stays within the factor `4` of `ρ z`. Indeed
`1 / √(ρ z) = √(1 + |w|²)`, and moving `w` by at most half of `√(1 + |w|²)` changes `1 + |w|²` by
at most the factor `4` in either direction. Consequently the Sobolev space
`TauCeti.ConformalSobolev.W1p V univ cylindricalWeight p` of
`TauCeti.Analysis.Sobolev.Conformal.W1p` embeds continuously into the bounded continuous functions
for `2 < p < ∞`, and the value of each of its elements has the continuous representative
`TauCeti.ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight`
(`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`). This is the hypothesis under which the
Floer section of a conformal metric, `TauCeti.SymplecticForm.floerConformalSection`, describes the
Floer operator near a map of the plane, with the `W^{1,p}` realization of the linearized operator
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) as its derivative.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces, and Section 3.1, on Sobolev
  spaces on Riemann surfaces with cylindrical ends.
-/

public section

open Metric Set

namespace TauCeti.Floer.PSSPlane

/-- **The cylindrical weight of a PSS plane has bounded geometry**: on the ball of radius
`1 / (4 √(ρ z))` about any point `z` of the plane, the weight `ρ(w) = (1 + |w|²)⁻¹` stays within the
factor `4` of `ρ z`. -/
theorem hasBoundedGeometry_cylindricalWeight :
    ConformalSobolev.HasBoundedGeometry univ cylindricalWeight where
  isWeight := isWeight_cylindricalWeight
  exists_ball := by
    refine ⟨1 / 4, by norm_num, 4, fun z _ y hy ↦ ?_⟩
    set a := ‖Complex.equivRealProdCLM.symm z‖
    set b := ‖Complex.equivRealProdCLM.symm y‖
    set r := (√(cylindricalWeight z))⁻¹
    have hr : r ^ 2 = 1 + a ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (isWeight_cylindricalWeight.pos z (mem_univ z)).le,
        inv_cylindricalWeight]
    -- The complex distance between the two points is at most `r / 2`.
    have hd : ‖Complex.equivRealProdCLM.symm y - Complex.equivRealProdCLM.symm z‖ ≤ r / 2 := by
      rw [← map_sub]
      refine (norm_equivRealProdCLM_symm_le_two_mul _).trans ?_
      have h := mem_ball_iff_norm.1 hy
      have h4 : (1 : ℝ) / 4 / √(cylindricalWeight z) = r / 4 := by ring
      linarith
    have hba : b ≤ a + r / 2 :=
      (norm_le_norm_add_norm_sub' _ (Complex.equivRealProdCLM.symm z)).trans (by linarith)
    have hab : a ≤ b + r / 2 := by
      refine (norm_le_norm_add_norm_sub' _ (Complex.equivRealProdCLM.symm y)).trans ?_
      rw [norm_sub_rev]
      linarith
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hρy : cylindricalWeight y = (1 + b ^ 2)⁻¹ := cylindricalWeight_apply y
    have hρz : cylindricalWeight z = (1 + a ^ 2)⁻¹ := cylindricalWeight_apply z
    rw [hρy, hρz]
    refine ⟨mem_univ y, ?_, ?_⟩ <;>
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    · -- `a² ≤ (b + r / 2)² ≤ 2 b² + r² / 2 = 2 b² + (1 + a²) / 2`
      nlinarith [mul_self_nonneg (b - r / 2), mul_le_mul hab hab ha (by positivity)]
    · -- `b² ≤ (a + r / 2)² ≤ 2 a² + r² / 2 = 2 a² + (1 + a²) / 2`
      nlinarith [mul_self_nonneg (a - r / 2), mul_le_mul hba hba hb (by positivity)]

end TauCeti.Floer.PSSPlane
