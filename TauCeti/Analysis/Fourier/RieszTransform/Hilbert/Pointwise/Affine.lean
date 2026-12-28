/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import Mathlib.Basic.Real.Sign
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Integral.Dilation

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
  have hsub (y : ℝ) : a * x + b - (b + a • y) = a * (x - y) := by
    rw [smul_eq_mul, add_comm b, add_sub_add_right_eq_sub, mul_sub]
  have hpre : (fun y : ℝ ↦ b + a • y) ⁻¹' {z | |a| * ε < |a * x + b - z|} =
      {y | ε < |x - y|} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, hsub, abs_mul, mul_lt_mul_iff_right₀ (abs_pos.2 ha)]
  have h (y : ℝ) : (x - y)⁻¹ • f (a * y + b) =
      a • ((a * x + b - (b + a • y))⁻¹ • f (b + a • y)) := by
    rw [hsub, smul_smul, mul_inv, mul_inv_cancel_left₀ ha, smul_eq_mul, add_comm b]
  have hsign : a * |a⁻¹| = Real.sign a := by
    rw [abs_inv, ← div_eq_mul_inv, div_eq_iff (abs_ne_zero.2 ha), mul_comm, Real.abs_mul_sign]
  have hchange := Measure.setIntegral_comp_add_smul volume
    (fun z ↦ (a * x + b - z)⁻¹ • f z) b a {z | |a| * ε < |a * x + b - z|}
  rw [hpre, Module.finrank_self, pow_one] at hchange
  rw [hilbertTruncated_def, hilbertTruncated_def, funext h, integral_smul, hchange,
    smul_smul a, hsign, smul_comm]

/-- **Affine changes of variable.** For `a ≠ 0`, the function `f (a · + b)` has the principal value
`sign a • L` at `x` exactly when `f` has the principal value `L` at `a x + b`. -/
theorem hasHilbertTransformAt_comp_mul_add_iff {a b : ℝ} (ha : a ≠ 0) :
    HasHilbertTransformAt (fun t ↦ f (a * t + b)) (Real.sign a • L) x ↔
      HasHilbertTransformAt f L (a * x + b) := by
  have hmap : map (|a| * ·) (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := by
    conv_lhs => rw [← comap_mulLeft_nhdsGT_zero (abs_pos.2 ha)]
    exact map_comap_of_surjective (mul_left_surjective₀ (abs_ne_zero.2 ha)) _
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
    rw [Real.eNorm_eq_ofReal_abs, Real.abs_sign_of_ne_zero ha, ENNReal.ofReal_one]
  have h (ε : ℝ) : ‖hilbertTruncated (fun t ↦ f (a * t + b)) ε x‖ₑ =
      ‖hilbertTruncated f (|a| * ε) (a * x + b)‖ₑ := by
    rw [hilbertTruncated_comp_mul_add, eNorm_smul, hs, one_mul]
  refine le_antisymm (maximalHilbertTransform_le_iff.2 fun ε _ ↦ ?_)
    (maximalHilbertTransform_le_iff.2 fun ε _ ↦ ?_)
  · rw [h]
    exact enorm_hilbertTruncated_le_maximalHilbertTransform f _ _
  · rw [← mul_div_cancel₀ ε (abs_ne_zero.2 ha), ← h]
    exact enorm_hilbertTruncated_le_maximalHilbertTransform _ _ _

end TauCeti
