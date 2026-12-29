/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Affine changes of variable for the Hilbert transform

For real `a` and `b`, the truncations of `t ↦ f (a t + b)` at `x` are `sign a` times the truncations
of `f` at `a x + b`, with the truncation radius multiplied by `|a|`. So the principal value of
`t ↦ f (a t + b)` at `x` is `sign a` times that of `f` at `a x + b`, and one exists if and only if
the other does, if `a ≠ 0`: the Hilbert transform commutes with translations and with dilations by
`a > 0`, and anticommutes with the reflection. The maximal Hilbert transform commutes with all
three.

## Main results

* `TauCeti.hilbertTruncated_const`: the truncations of a constant function are `0`.
* `TauCeti.hilbertTruncated_comp_mul_add`: the rule for the truncations.
* `TauCeti.hasHilbertTransformAt_comp_mul_add_iff`, `TauCeti.hilbertTransform_comp_mul_add`: the
  rule for the principal value.
* `TauCeti.maximalHilbertTransform_comp_mul_add`: the rule for the maximal Hilbert transform.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (1.2), p. 2, and
  (4.64)-(4.75), pp. 155-156.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Definition 5.1.1, p. 314,
  and Remark 5.1.2, p. 315.
* B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
  `SFIT/Hilbert/Basic/PrincipalValue.lean`, has the translation, the dilation by `a > 0` and the
  reflection separately, each in one direction.
-/

public section

open MeasureTheory Filter Set
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E} {L : E} {x : ℝ}

/-- The truncated Hilbert transform of a constant function is `0`. For a nonzero constant the
truncated integral does not converge absolutely, and this is the value of the Bochner integral of a
function that is not integrable. -/
@[simp]
theorem hilbertTruncated_const (c : E) (ε x : ℝ) : hilbertTruncated (fun _ ↦ c) ε x = 0 := by
  rw [hilbertTruncated_eq_integral_hilbertKernel]
  refine setIntegral_eq_zero_of_odd ?_ (.of_forall fun t ↦ ?_)
  · ext t
    rw [Set.mem_neg, mem_ofPred_eq, mem_ofPred_eq, abs_neg]
  · rw [mul_neg, inv_neg, neg_smul]

/-- The truncations of `f (a · + b)` at `x` are those of `f` at `a x + b` with the
truncation radius scaled by `|a|`, up to the sign of `a`. -/
theorem hilbertTruncated_comp_mul_add (f : ℝ → E) (a b ε x : ℝ) :
    hilbertTruncated (fun t ↦ f (a * t + b)) ε x =
      Real.sign a • hilbertTruncated f (|a| * ε) (a * x + b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_mul, zero_add, hilbertTruncated_const, Real.sign_zero, zero_smul]
  have hS (δ z : ℝ) : MeasurableSet {y : ℝ | δ < |z - y|} :=
    measurableSet_lt measurable_const (by fun_prop)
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
    rw [abs_inv, ← div_eq_mul_inv, div_eq_iff (abs_ne_zero.2 ha), mul_comm, Real.abs_mul_sign]
  have hind : hilbertTruncated (fun t ↦ f (a * t + b)) ε x =
      π⁻¹ • ∫ y, a • G (a * y + b) := by
    rw [hilbertTruncated_def, ← integral_indicator (hS ε x),
      integral_congr_ae (.of_forall h)]
  have hsub : ∫ y, G (a * y + b) = |a⁻¹| • ∫ z, G z := by
    rw [Measure.integral_comp_mul_left (fun y ↦ G (y + b)) a, integral_add_right_eq_self]
  rw [hind, integral_smul, hsub, smul_smul a, hsign, smul_comm]
  rw [hG, integral_indicator (hS _ _), hilbertTruncated_def]

/-- **Affine changes of variable.** For `a ≠ 0`, the function `f (a · + b)` has the principal value
`sign a • L` at `x` exactly when `f` has the principal value `L` at `a x + b`. -/
theorem hasHilbertTransformAt_comp_mul_add_iff {a b : ℝ} (ha : a ≠ 0) :
    HasHilbertTransformAt (fun t ↦ f (a * t + b)) (Real.sign a • L) x ↔
      HasHilbertTransformAt f L (a * x + b) := by
  have hmap : map (|a| * ·) (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := by
    conv_lhs => rw [← comap_mulLeft_nhdsGT_zero (abs_pos.2 ha)]
    exact map_comap_of_surjective (mul_left_surjective₀ (abs_ne_zero.2 ha)) _
  have hs : Real.sign a ≠ 0 := Real.sign_eq_zero_iff.not.2 ha
  simp only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_comp_mul_add f]
  rw [tendsto_const_smul_iff₀ hs]
  conv_rhs => rw [← hmap, tendsto_map'_iff, Function.comp_def]

/-- The Hilbert transform of `f (a · + b)` at every point. -/
theorem hilbertTransform_comp_mul_add (f : ℝ → E) (a b x : ℝ) :
    hilbertTransform (fun t ↦ f (a * t + b)) x =
      Real.sign a • hilbertTransform f (a * x + b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h : HasHilbertTransformAt (fun _ : ℝ ↦ f b) 0 x := by
      simp only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_const, tendsto_const_nhds]
    simpa only [zero_mul, zero_add, Real.sign_zero, zero_smul] using h.hilbertTransform_eq
  by_cases hf : ∃ L, HasHilbertTransformAt f L (a * x + b)
  · exact ((hasHilbertTransformAt_comp_mul_add_iff ha).2
      (hasHilbertTransformAt_hilbertTransform_iff.2 hf)).hilbertTransform_eq
  · have hs : Real.sign a ≠ 0 := Real.sign_eq_zero_iff.not.2 ha
    have hg : ¬∃ M, HasHilbertTransformAt (fun t ↦ f (a * t + b)) M x := fun ⟨M, hM⟩ ↦
      hf ⟨(Real.sign a)⁻¹ • M, (hasHilbertTransformAt_comp_mul_add_iff ha).1
        (by rwa [smul_inv_smul₀ hs])⟩
    rw [hilbertTransform_eq_zero_of_not_exists hf, hilbertTransform_eq_zero_of_not_exists hg,
      smul_zero]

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
