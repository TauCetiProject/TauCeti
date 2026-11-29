/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.MeasureTheory.Function.MemLpLoc.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Function.MemLpLoc.NormInv

/-!
# Planar inverse-norm local `Lᵖ` criteria

On the complex plane `ℂ`, the inverse norm `z ↦ ‖z‖⁻¹` lies in `TauCeti.MemLpLoc p U` on any
neighbourhood `U` of the origin if and only if `p < 2`
(`TauCeti.memLpLoc_complex_norm_inv_iff_lt_two`), and the two components `z ↦ z.re / ‖z‖ ^ 2` and
`z ↦ z.im / ‖z‖ ^ 2` of the gradient of `log ‖z‖` lie in `TauCeti.MemLpLoc p U` if and only if
`p < 2` (`TauCeti.memLpLoc_re_div_and_im_div_iff`).
-/

public section

open MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {p : ℝ≥0∞} {U : Set ℂ}

/-- Planar specialization of `TauCeti.memLpLoc_norm_inv_iff_lt_finrank`: `‖z‖⁻¹` is locally `Lᵖ`
near the origin in `ℂ` if and only if `p < 2`. -/
theorem memLpLoc_complex_norm_inv_iff_lt_two (hU : U ∈ 𝓝 0) :
    MemLpLoc p U (fun z : ℂ => ‖z‖⁻¹) ↔ p < 2 := by
  simpa [Complex.finrank_real_complex] using memLpLoc_norm_inv_iff_lt_finrank (p := p) hU

/-- **The components of the gradient of `log ‖z‖` are locally `Lᵖ` near the origin exactly for
`p < 2`.** These are `Re z / ‖z‖²` and `Im z / ‖z‖²`, the divergence-form data of `log ‖z‖`. -/
theorem memLpLoc_re_div_and_im_div_iff (hU : U ∈ 𝓝 0) :
    (MemLpLoc p U (fun z : ℂ => z.re / ‖z‖ ^ 2) ∧ MemLpLoc p U fun z : ℂ => z.im / ‖z‖ ^ 2) ↔
      p < 2 := by
  rw [← memLpLoc_complex_norm_inv_iff_lt_two hU]
  have hdiv (a : ℝ) (z : ℂ) (hz : |a| ≤ ‖z‖) :
      ‖a / ‖z‖ ^ 2‖ ≤ ‖‖z‖⁻¹‖ := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [norm_div, norm_pow, norm_norm, Real.norm_eq_abs,
      Real.norm_of_nonneg (inv_nonneg.2 hn.le), div_le_iff₀ (pow_pos hn 2)]
    calc |a| ≤ ‖z‖ := hz
      _ = ‖z‖⁻¹ * ‖z‖ ^ 2 := by field_simp
  constructor
  · rintro ⟨hf, hg⟩
    refine (hf.norm.add hg.norm).of_le
      (by fun_prop : Measurable fun z : ℂ => ‖z‖⁻¹).aestronglyMeasurable ?_
    filter_upwards with z
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have key : ‖z‖⁻¹ ≤ |z.re| / ‖z‖ ^ 2 + |z.im| / ‖z‖ ^ 2 := by
      rw [← add_div, le_div_iff₀ (pow_pos hn 2)]
      calc ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ := by field_simp
        _ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    rw [Real.norm_of_nonneg (inv_nonneg.2 hn.le), Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    simpa only [Real.norm_eq_abs, abs_div, abs_pow, abs_norm] using key
  · intro h
    exact ⟨h.of_le
        (by fun_prop : Measurable fun z : ℂ => z.re / ‖z‖ ^ 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => hdiv _ z (Complex.abs_re_le_norm z)),
      h.of_le
        (by fun_prop : Measurable fun z : ℂ => z.im / ‖z‖ ^ 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => hdiv _ z (Complex.abs_im_le_norm z))⟩

end TauCeti
