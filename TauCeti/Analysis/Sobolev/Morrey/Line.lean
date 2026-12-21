/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# The supremum bound of `W^{1,q}` on the line

A `C¹` function `f` on the real line is bounded by its `W^{1,q}` norm, with constant one:

`‖f t‖ ≤ ‖f‖_{L^q} + ‖f'‖_{L^q}`

for every `t` and every `1 ≤ q ≤ ∞` (`TauCeti.enorm_le_eLpNorm_add_eLpNorm_deriv`). Only the
regularity of `f` on the unit interval `[t, t + 1]` is used.

This is the one-dimensional case of Morrey's supremum bound
(`TauCeti.exists_enorm_le_mul_eLpNorm_add_eLpNorm_fderiv`), which in general needs `q` larger
than the dimension, a finite-dimensional target and an unspecified constant. On the line the
proof is elementary: by the fundamental theorem of calculus,
`‖f t‖ ≤ ‖f s‖ + ∫_{[t, t + 1]} ‖f'‖` for every `s ∈ [t, t + 1]`; averaging over `s` gives
`‖f t‖ ≤ ∫_{[t, t + 1]} ‖f‖ + ∫_{[t, t + 1]} ‖f'‖`, and on an interval of length one the `L¹`
norm is at most the `L^q` norm.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The supremum bound of `W^{1,q}` on the line.** A function `C¹` on `[t, t + 1]` satisfies
`‖f t‖ ≤ ‖f‖_{L^q} + ‖f'‖_{L^q}` for every `1 ≤ q`, the norms taken over the whole line. -/
theorem enorm_le_eLpNorm_add_eLpNorm_deriv {f : ℝ → E} {t : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc t (t + 1))) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ‖f t‖ₑ ≤ eLpNorm f q volume + eLpNorm (deriv f) q volume := by
  set I := Icc t (t + 1)
  have : IsProbabilityMeasure (volume.restrict I) := ⟨by simp [I]⟩
  -- The fundamental theorem of calculus from `t` to any `s ∈ I`.
  have hpt : ∀ s ∈ I, ‖f t‖ₑ ≤ ‖f s‖ₑ + ∫⁻ x in I, ‖deriv f x‖ₑ := fun s hs ↦ by
    calc ‖f t‖ₑ = ‖f s - (f s - f t)‖ₑ := by rw [sub_sub_cancel]
      _ ≤ ‖f s‖ₑ + ‖f s - f t‖ₑ := eNorm_sub_le
      _ ≤ ‖f s‖ₑ + ∫⁻ x in Icc t s, ‖deriv f x‖ₑ := by
          gcongr
          exact eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
            (hf.mono (Icc_subset_Icc_right hs.2)) hs.1
      _ ≤ ‖f s‖ₑ + ∫⁻ x in I, ‖deriv f x‖ₑ := by
          gcongr
          exact Icc_subset_Icc_right hs.2
  -- On `I`, which has measure one, the `L¹` norm is at most the `L^q` norm. A function that is not
  -- almost everywhere strongly measurable has infinite `L^q` norm.
  have hL1 (g : ℝ → E) : ∫⁻ x in I, ‖g x‖ₑ ≤ eLpNorm g q volume := by
    by_cases hg : AEStronglyMeasurable g (volume.restrict I)
    · rw [← eLpNorm_one_eq_lintegral_eNorm hg]
      exact (eLpNorm_le_eLpNorm_of_exponent_le hq).trans (eLpNorm_restrict_le _ _ _ _)
    · rw [eLpNorm_of_not_aestronglyMeasurable fun h ↦ hg h.restrict]
      exact le_top
  -- Averaging over `s ∈ I`.
  calc ‖f t‖ₑ = ∫⁻ _ in I, ‖f t‖ₑ := by simp [I]
    _ ≤ ∫⁻ s in I, (‖f s‖ₑ + ∫⁻ x in I, ‖deriv f x‖ₑ) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hpt))
    _ = (∫⁻ s in I, ‖f s‖ₑ) + ∫⁻ x in I, ‖deriv f x‖ₑ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ eLpNorm f q volume + eLpNorm (deriv f) q volume := add_le_add (hL1 f) (hL1 (deriv f))

end TauCeti
