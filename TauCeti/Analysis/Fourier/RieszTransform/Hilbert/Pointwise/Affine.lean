/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Affine changes of variable for the Hilbert transform

Precomposition by `t ↦ a * t + b` scales the truncation radius by `|a|` and multiplies the
transform by `Real.sign a`. For nonzero `a`, the maximal transform is unchanged apart from
the change of evaluation point.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (1.2), p. 2, and
  (4.64)-(4.75), pp. 155-156.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Definition 5.1.1, p. 314,
  and Remark 5.1.2, p. 315.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Pointwise Real ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E} {L : E} {x : ℝ}

/-- The truncations of `f (a · + b)` at `x` are those of `f` at `a x + b` with the
truncation radius scaled by `|a|`, up to the sign of `a`. -/
theorem hilbertTruncated_comp_mul_add (f : ℝ → E) (a b ε x : ℝ) :
    hilbertTruncated (fun t ↦ f (a * t + b)) ε x =
      Real.sign a • hilbertTruncated f (|a| * ε) (a * x + b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  set G : ℝ → E := {z : ℝ | |a| * ε < |a * x + b - z|}.indicator fun z ↦ (a * x + b - z)⁻¹ • f z
    with hG
  have h (y : ℝ) : {y : ℝ | ε < |x - y|}.indicator (fun y ↦ (x - y)⁻¹ • f (a * y + b)) y =
      a • G (a * y + b) := by
    have hsub : a * x + b - (a * y + b) = a * (x - y) := by ring
    simp only [hG, indicator, mem_ofPred_eq, hsub, abs_mul, mul_lt_mul_iff_right₀ (abs_pos.2 ha)]
    split_ifs
    · rw [smul_smul, mul_inv, mul_inv_cancel_left₀ ha]
    · rw [smul_zero]
  have hsign : a * |a⁻¹| = Real.sign a := by
    rcases ha.lt_or_gt with h | h
    · rw [Real.sign_of_neg h, abs_inv, abs_of_neg h, inv_neg, mul_neg, mul_inv_cancel₀ ha]
    · rw [Real.sign_of_pos h, abs_inv, abs_of_pos h, mul_inv_cancel₀ ha]
  have hind : hilbertTruncated (fun t ↦ f (a * t + b)) ε x =
      π⁻¹ • ∫ y, a • G (a * y + b) := by
    rw [hilbertTruncated_def, ← integral_indicator (Real.measurableSet_lt_abs_sub ε x),
      integral_congr_ae (.of_forall h)]
  have hsub : ∫ y, G (a * y + b) = |a⁻¹| • ∫ z, G z := by
    rw [Measure.integral_comp_mul_left (fun y ↦ G (y + b)) a, integral_add_right_eq_self]
  rw [hind, integral_smul, hsub, smul_smul a, hsign, smul_comm]
  rw [hG, integral_indicator (Real.measurableSet_lt_abs_sub _ _), hilbertTruncated_def]

/-- **Affine changes of variable.** For `a ≠ 0`, the function `f (a · + b)` has the principal value
`sign a • L` at `x` exactly when `f` has the principal value `L` at `a x + b`. -/
theorem hasHilbertTransformAt_comp_mul_add_iff {a b : ℝ} (ha : a ≠ 0) :
    HasHilbertTransformAt (fun t ↦ f (a * t + b)) (Real.sign a • L) x ↔
      HasHilbertTransformAt f L (a * x + b) := by
  have hmap : map (|a| * ·) (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := by
    have h := (Homeomorph.mulLeft₀ |a| (abs_pos.2 ha).ne').isEmbedding.map_nhdsWithin_eq (Ioi 0) 0
    simpa only [Homeomorph.coe_mulLeft₀, image_mul_left_Ioi (abs_pos.2 ha), mul_zero] using h
  have hs : Real.sign a ≠ 0 := by simpa [Real.sign_eq_zero_iff] using ha
  simp only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_comp_mul_add f]
  rw [tendsto_const_smul_iff₀ hs]
  conv_rhs => rw [← hmap, tendsto_map'_iff, Function.comp_def]

/-- The Hilbert transform of `f (a · + b)` at every point. -/
theorem hilbertTransform_comp_mul_add (f : ℝ → E) (a b x : ℝ) :
    hilbertTransform (fun t ↦ f (a * t + b)) x =
      Real.sign a • hilbertTransform f (a * x + b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hs : Real.sign a ≠ 0 := by simpa [Real.sign_eq_zero_iff] using ha
  exact hilbertTransform_eq_of_hasHilbertTransformAt_iff (Real.sign a • ·) (smul_zero _)
    (fun M ↦ ⟨(Real.sign a)⁻¹ • M, smul_inv_smul₀ hs M⟩)
    fun _ ↦ hasHilbertTransformAt_comp_mul_add_iff ha

/-- For `a ≠ 0`, the maximal Hilbert transform of `f (a · + b)` at `x` is that of `f` at
`a x + b`: the truncation radii `ε` and `|a| ε` run over the same positive reals. -/
theorem maximalHilbertTransform_comp_mul_add (f : ℝ → E) {a : ℝ} (ha : a ≠ 0) (b x : ℝ) :
    maximalHilbertTransform (fun t ↦ f (a * t + b)) x = maximalHilbertTransform f (a * x + b) := by
  have hs : ‖Real.sign a‖ₑ = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero a ha with h | h <;> simp [h]
  have h (ε : ℝ) : ‖hilbertTruncated (fun t ↦ f (a * t + b)) ε x‖ₑ =
      ‖hilbertTruncated f (|a| * ε) (a * x + b)‖ₑ := by
    rw [hilbertTruncated_comp_mul_add, eNorm_smul, hs, one_mul]
  refine le_antisymm (maximalHilbertTransform_le fun ε _ ↦ ?_)
    (maximalHilbertTransform_le fun ε _ ↦ ?_)
  · rw [h]
    exact enorm_hilbertTruncated_le_maximalHilbertTransform f _ _
  · rw [← mul_div_cancel₀ ε (abs_ne_zero.2 ha), ← h]
    exact enorm_hilbertTruncated_le_maximalHilbertTransform _ _ _

end TauCeti
