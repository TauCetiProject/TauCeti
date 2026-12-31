/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AffineExponential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Analytic

/-!
# Comparison of exponentials of affine vector fields

For bounded operators `T`, `S` on a Banach space, the exponential of the affine vector field
`x ↦ b + T x` differs from that of the linear vector field `x ↦ S x` by `b`, up to an error which is
small when `T` and `S` are close to each other and `T` and `b` are small:

`‖affineExp T b a - affineExp S 0 a - b‖ ≤ C (‖T - S‖ ‖a‖ + ‖T‖ ‖b‖)`

for `T` and `S` near `0`
(`ContinuousLinearMap.exists_forall_norm_affineExp_sub_affineExp_sub_le`).
-/

public section

open Filter NormedSpace
open scoped Topology

namespace ContinuousLinearMap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Comparison of an affine and a linear flow at time one.** For operators `T` and `S` near `0`,
the exponential of the vector field `x ↦ b + T x` is that of `x ↦ S x` translated by `b`, up to an
error bounded by `‖T - S‖ ‖a‖ + ‖T‖ ‖b‖`. -/
theorem exists_forall_norm_affineExp_sub_affineExp_sub_le :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ (T S : Y →L[ℝ] Y) (b a : Y), ‖T‖ < r → ‖S‖ < r →
      ‖affineExp T b a - affineExp S 0 a - b‖ ≤ C * (‖T - S‖ * ‖a‖ + ‖T‖ * ‖b‖) := by
  let g : (Y →L[ℝ] Y) → Y →L[ℝ] Y := fun T ↦ oneSubExpNegDivSelf ℝ (-T)
  have hg : ContDiff ℝ 1 g := (contDiff_oneSubExpNegDivSelf (𝕂 := ℝ)).comp contDiff_neg
  have hg0 : g 0 = 1 := by simp [g]
  obtain ⟨K₁, t₁, ht₁, h₁⟩ := hg.contDiffAt (x := 0) |>.exists_lipschitzOnWith
  obtain ⟨K₂, t₂, ht₂, h₂⟩ :=
    (hg.mul contDiff_id).contDiffAt (x := 0) |>.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ht₁ ht₂)
  refine ⟨K₁ + K₂, r, by positivity, hr, fun T S b a hT hS ↦ ?_⟩
  have hT' := hball (mem_ball_zero_iff.2 hT)
  have hS' := hball (mem_ball_zero_iff.2 hS)
  have e₁ := h₁.norm_sub_le hT'.1 (mem_of_mem_nhds ht₁)
  have e₂ := h₂.norm_sub_le hT'.2 hS'.2
  rw [hg0, sub_zero] at e₁
  have key : affineExp T b a - affineExp S 0 a - b = (g T * id T - g S * id S) a + (g T - 1) b := by
    simp only [affineExp_eq_add, zero_add, map_add, sub_apply, mul_apply_eq_comp, id_eq,
      one_apply_eq_self, g]
    abel
  rw [key]
  calc ‖(g T * id T - g S * id S) a + (g T - 1) b‖
      ≤ K₂ * ‖T - S‖ * ‖a‖ + K₁ * ‖T‖ * ‖b‖ := (norm_add_le _ _).trans <|
        add_le_add (le_of_opNorm_le _ e₂ a) (le_of_opNorm_le _ e₁ b)
    _ ≤ (K₁ + K₂) * (‖T - S‖ * ‖a‖ + ‖T‖ * ‖b‖) := by
        have h₃ : 0 ≤ K₁ * (‖T - S‖ * ‖a‖) + K₂ * (‖T‖ * ‖b‖) := by positivity
        linarith

end ContinuousLinearMap
