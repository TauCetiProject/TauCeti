/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Measure
public import TauCeti.Analysis.SierpinskiGasket.PiecewiseHarmonic
import Mathlib.Analysis.Convex.Integral

/-!
# The integral of a harmonic function on the Sierpiński gasket

Let `μ` be the self-similar probability measure on the gasket `K` with weights `1/3`. A function
continuous on `K` that follows the `(2/5, 2/5, 1/5)` rule has as integral against `μ` the mean of
its three corner values (`FollowsRule.integral_eq`). Indeed both quantities are the averages of
the corresponding quantities for the restrictions to the three cells of level `1`: for the
integral this is the invariance of `μ` (`integral_eq_inv_three_smul_sum_cellMap`), and for the
mean of the corner values it is the identity that the columns of `∑ᵢ Aᵢ` sum to `3`, where `Aᵢ` are
the rule matrices. The restrictions oscillate by at most `3/5` of the oscillation of the function,
so the two quantities agree.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 6.1 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  p. 1201.
-/

public section

open Finset MeasureTheory

namespace TauCeti.SierpinskiGasket

variable {K : Set Plane} {μ : Measure Plane} [IsProbabilityMeasure μ] {g : Plane → ℝ}

/-- The mean of the corner values of a function following the rule is the average of the means
of the corner values of its restrictions to the three cells of level `1`. -/
private theorem FollowsRule.sum_sum_cellMap_corner (hg : FollowsRule g) :
    ∑ i, ∑ j, g (cellMap i (corner j)) = 3 * ∑ j, g (corner j) := by
  have h (i j : Fin 3) := congrFun (hg.comp_cellMap_comp_corner i) j
  simp only [Function.comp_apply, ruleMatrix_mulVec_apply, Fin.sum_univ_three] at h
  simp only [h, Fin.sum_univ_three]
  simp
  ring

/-- The integral of a function following the rule differs from the mean of its corner values by at
most `(3/5)^n` times its oscillation on the corners, for every `n`. -/
private theorem FollowsRule.abs_integral_sub_le (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (n : ℕ) (hg : FollowsRule g)
    (hc : ContinuousOn g K) :
    |∫ x, g x ∂μ - (∑ i, g (corner i)) / 3| ≤ (3 / 5) ^ n *
      (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)) := by
  induction n generalizing g with
  | zero =>
    -- Both the integral and the mean lie between the least and the greatest corner value.
    set a := univ.inf' univ_nonempty (g ∘ corner)
    set b := univ.sup' univ_nonempty (g ∘ corner)
    have hcorner (i : Fin 3) : g (corner i) ∈ Set.Icc a b :=
      ⟨inf'_le (g ∘ corner) (mem_univ i), le_sup' (g ∘ corner) (mem_univ i)⟩
    have hmem : ∀ᵐ x ∂μ, g x ∈ Set.Icc a b := (hK.ae_mem hμ).mono fun x hx ↦
      (followsRuleFrom_zero_iff.2 hg).mapsTo_of_isAttractor hK hc (fun y hy ↦ by
        obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hy
        exact hcorner i) hx
    have h₁ := (convex_Icc a b).integral_mem isClosed_Icc hmem (hK.integrable_of_continuousOn hμ hc)
    have h₂ : (∑ i, g (corner i)) / 3 ∈ Set.Icc a b := by
      rw [Fin.sum_univ_three]
      constructor <;> linarith [(hcorner 0).1, (hcorner 0).2, (hcorner 1).1, (hcorner 1).2,
        (hcorner 2).1, (hcorner 2).2]
    simpa [Real.dist_eq] using Real.dist_le_of_mem_Icc h₁ h₂
  | succ n ih =>
    have hci (i : Fin 3) : ContinuousOn (g ∘ cellMap i) K := by
      simpa using hc.comp (sierpinskiIFS.continuous i).continuousOn (hK.mapsTo i)
    have hint : ∫ x, g x ∂μ = (∑ i, ∫ x, (g ∘ cellMap i) x ∂μ) / 3 := by
      rw [integral_eq_inv_three_smul_sum_cellMap hμ (hK.integrable_of_continuousOn hμ hc),
        smul_eq_mul, inv_mul_eq_div]
      rfl
    have hmean : ∑ i, g (corner i) = (∑ i, ∑ j, (g ∘ cellMap i) (corner j)) / 3 := by
      simp only [Function.comp_apply, hg.sum_sum_cellMap_corner]
      ring
    set D := univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner)
    have hi (i : Fin 3) : |∫ x, (g ∘ cellMap i) x ∂μ - (∑ j, (g ∘ cellMap i) (corner j)) / 3| ≤
        (3 / 5) ^ (n + 1) * D := by
      refine (ih (hg.comp_cellMap i) (hci i)).trans ?_
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Function.comp_assoc, hg.comp_cellMap_comp_corner i]
      exact sup'_sub_inf'_ruleMatrix_mulVec_le i _
    rw [hint, hmean, abs_le]
    simp only [abs_le] at hi
    simp only [Fin.sum_univ_three (fun i ↦ ∫ x, (g ∘ cellMap i) x ∂μ),
      Fin.sum_univ_three (fun i ↦ ∑ j, (g ∘ cellMap i) (corner j))]
    constructor <;> linarith [(hi 0).1, (hi 0).2, (hi 1).1, (hi 1).2, (hi 2).1, (hi 2).2]

/-- **The integral of a harmonic function is the mean of its corner values.** Here `g` is
continuous on the gasket and follows the `(2/5, 2/5, 1/5)` rule, and `μ` is the self-similar
probability measure with weights `1/3`. -/
theorem FollowsRule.integral_eq (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hg : FollowsRule g)
    (hc : ContinuousOn g K) : ∫ x, g x ∂μ = (∑ i, g (corner i)) / 3 := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 5)
    (by norm_num)).mul_const
      (univ.sup' univ_nonempty (g ∘ corner) - univ.inf' univ_nonempty (g ∘ corner))
  rw [zero_mul] at hlim
  exact sub_eq_zero.1 (abs_nonpos_iff.1
    (ge_of_tendsto' hlim fun n ↦ hg.abs_integral_sub_le hK hμ n hc))

end TauCeti.SierpinskiGasket
