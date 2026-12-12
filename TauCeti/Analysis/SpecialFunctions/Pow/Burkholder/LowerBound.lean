/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Zigzag
public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Lower bounds from homogeneous zigzag majorants

A positively homogeneous, separately sign-symmetric zigzag-concave majorant of
`‖y‖ ^ p - C ^ p * ‖x‖ ^ p` on a nonzero normed space forces `p - 1 ≤ C`.
The space need not be Hilbert or complete, and the scalar signs may be real or complex.
Only symmetry in the first variable is needed.

Restricting to a real unit line gives a concave function of `t` by evaluating the majorant
at `((1 - t) / 2, (1 + t) / 2)` on that line. Homogeneity and sign symmetry give its
reciprocal identity. The scalar reciprocal-majorant inequality then supplies the lower
bound, without differentiability of the majorant or contact with the obstacle.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 337–343.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
  transforms*, Ann. Probab. 12 (1984), §§14–15.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {𝕂 E : Type*} [NormedField 𝕂] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Module 𝕂 E] {U : E → E → ℝ}

private theorem reciprocal_unit_line {p : ℝ}
    (hhom : ∀ (a : ℝ), 0 ≤ a → ∀ x y, U (a • x) (a • y) = a ^ p * U x y)
    (hneg : ∀ x y, U (-x) y = U x y) (e : E) {t : ℝ} (ht : 0 < t) :
    U (((1 - t) / 2) • e) (((1 + t) / 2) • e) =
      |t| ^ p * U (((1 - t⁻¹) / 2) • e) (((1 + t⁻¹) / 2) • e) := by
  rw [abs_of_pos ht, ← hhom t ht.le, smul_smul, smul_smul]
  have hx : t * ((1 - t⁻¹) / 2) = -((1 - t) / 2) := by field_simp; ring
  have hy : t * ((1 + t⁻¹) / 2) = (1 + t) / 2 := by field_simp; ring
  rw [hx, hy, neg_smul, hneg]

/-- A positively homogeneous, first-variable sign-symmetric zigzag majorant on a nonzero
normed space forces the lower bound `p - 1 ≤ C`. Only real positive homogeneity is required,
even when zigzag concavity is tested using complex phases. No normalization at the origin,
completeness, regularity, or Hilbert-space structure is assumed. -/
theorem ZigzagConcave.sub_one_le_of_homogeneous_majorant [Nontrivial E]
    (hU : ZigzagConcave 𝕂 U) {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (hdom : ∀ x y, ‖y‖ ^ p - C ^ p * ‖x‖ ^ p ≤ U x y)
    (hhom : ∀ (a : ℝ), 0 ≤ a → ∀ x y, U (a • x) (a • y) = a ^ p * U x y)
    (hneg : ∀ x y, U (-x) y = U x y) : p - 1 ≤ C := by
  obtain ⟨e, he⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by positivity)
  let w : ℝ → ℝ := fun t ↦ U (((1 - t) / 2) • e) (((1 + t) / 2) • e)
  have hslice := (hU.concaveOn ((1 / 2 : ℝ) • e) ((1 / 2 : ℝ) • e)
    (c := (-1 : 𝕂)) (by simp)).comp_linearMap (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      ((-1 / 2 : ℝ) • e))
  have hw : ConcaveOn ℝ univ w := by
    convert hslice using 1
    · simp
    · ext t
      simp only [Function.comp_apply, LinearMap.smulRight_apply, LinearMap.id_coe,
        id_eq, smul_smul, neg_one_smul]
      dsimp [w]
      congr 1 <;> module
  apply sub_one_le_of_concaveOn_reciprocal_majorant hp hC hw (subset_univ _)
    (by simp)
  · intro t _
    simpa only [norm_smul, Real.norm_eq_abs, he, mul_one] using
      hdom (((1 - t) / 2) • e) (((1 + t) / 2) • e)
  · filter_upwards [(eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with t ht
    exact reciprocal_unit_line hhom hneg e ht

end TauCeti
