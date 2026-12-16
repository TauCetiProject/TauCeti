/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Group.Indicator

/-!
# Set integrals over sets with a small symmetric difference

The integrals of a function over two measurable sets differ by at most the integral of its norm
over their symmetric difference. Thus `A ↦ ∫_A f dμ` is Lipschitz for the pseudo-distance
`(A, B) ↦ ∫⁻_{A ∆ B} ‖f‖ₑ dμ`, which is how setwise limits of integrals are controlled by
approximating measurable sets. Bounding `‖f‖ₑ` by a density `g` turns this pseudo-distance into
the measure with density `g` of the symmetric difference.
-/

public section

open MeasureTheory Set
open scoped ENNReal symmDiff

namespace TauCeti

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The integrals of `f` over two measurable sets differ by at most the integral of `‖f‖ₑ` over
their symmetric difference. -/
theorem edist_setIntegral_le_setLIntegral_symmDiff {f : α → E} {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hfs : IntegrableOn f s μ)
    (hft : IntegrableOn f t μ) :
    edist (∫ x in s, f x ∂μ) (∫ x in t, f x ∂μ) ≤ ∫⁻ x in s ∆ t, ‖f x‖ₑ ∂μ := by
  rw [eDist_eq_eNorm_sub, ← integral_indicator hs, ← integral_indicator ht,
    ← integral_sub (hfs.integrable_indicator hs) (hft.integrable_indicator ht),
    ← lintegral_indicator (hs.symmDiff ht)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun x => ?_)
  rw [← apply_indicator_symmDiff eNorm_neg, eNorm_indicator_eq_indicator_eNorm]

/-- If `‖f‖ₑ ≤ g` almost everywhere, then the integrals of `f` over two measurable sets differ by
at most the measure with density `g` of their symmetric difference. -/
theorem edist_setIntegral_le_withDensity_symmDiff {f : α → E} {g : α → ℝ≥0∞} {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hfs : IntegrableOn f s μ)
    (hft : IntegrableOn f t μ) (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ g x) :
    edist (∫ x in s, f x ∂μ) (∫ x in t, f x ∂μ) ≤ μ.withDensity g (s ∆ t) := by
  rw [withDensity_apply _ (hs.symmDiff ht)]
  exact (edist_setIntegral_le_setLIntegral_symmDiff hs ht hfs hft).trans
    (lintegral_mono_ae (ae_restrict_of_ae hfg))

end TauCeti
