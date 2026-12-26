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
the measure with density `g` of the symmetric difference. Hölder's inequality bounds it by the
product of the `L^p` seminorm of `f` on the symmetric difference and a power of the measure of the
symmetric difference (`TauCeti.edist_setIntegral_le_eLpNorm_symmDiff_mul`). For Lebesgue measure on
the line, this gives the Hölder continuity in the endpoints of the integrals over intervals of a
function in `L^p`, `p > 1`.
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

/-- **Hölder's inequality for the difference of two set integrals.** For `1 ≤ p ≤ ∞`, the integrals
of `f` over two measurable sets differ by at most the `L^p` seminorm of `f` on their symmetric
difference, times the measure of the symmetric difference to the power `1 - 1 / p`. No
integrability is assumed: if `f` is not integrable on the symmetric difference, the bound is `∞`,
and if it is, but not on the two sets, then both integrals are `0` by convention. -/
theorem edist_setIntegral_le_eLpNorm_symmDiff_mul {f : α → E} {p : ℝ≥0∞} (hp : 1 ≤ p) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    edist (∫ x in s, f x ∂μ) (∫ x in t, f x ∂μ) ≤
      eLpNorm f p (μ.restrict (s ∆ t)) * μ (s ∆ t) ^ (1 - 1 / p.toReal) := by
  have hle : eLpNorm f 1 (μ.restrict (s ∆ t)) ≤
      eLpNorm f p (μ.restrict (s ∆ t)) * μ (s ∆ t) ^ (1 - 1 / p.toReal) := by
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ.restrict (s ∆ t)) (f := f)
      hp one_pos
  refine le_trans ?_ hle
  by_cases hf : IntegrableOn f (s ∆ t) μ
  swap
  · rw [IntegrableOn, ← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
      not_lt, top_le_iff] at hf
    exact hf ▸ le_top
  by_cases hfs : IntegrableOn f s μ
  · exact (edist_setIntegral_le_setLIntegral_symmDiff hs ht hfs
      ((hf.union hfs).mono_set (le_symmDiff_sup_left s t))).trans lintegral_eNorm_le_eLpNorm_one
  · have hft : ¬IntegrableOn f t μ := fun hft ↦
      hfs ((hf.union hft).mono_set (le_symmDiff_sup_right s t))
    simp [integral_undef hfs, integral_undef hft]

end TauCeti
