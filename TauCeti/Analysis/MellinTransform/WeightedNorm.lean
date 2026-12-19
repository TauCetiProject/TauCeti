/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform

/-!
# The weighted norm of the Mellin spaces `X_c`

The Mellin transform is Mathlib's `mellin f s = ∫₀^∞ x^{s-1} f(x) dx`, with the convergence
predicate `MellinConvergent f s` (absolute integrability of the integrand on `(0, ∞)`). The space
`X_c` consists of the functions with `∫₀^∞ x^{c-1} ‖f(x)‖ dx < ∞`; its norm is recorded as the
extended-valued `mellinWeightedENorm c f`, which for an a.e.-strongly measurable `f` is `⊤` exactly
when `f ∉ X_c`, so it takes no junk value.

The definition and the two characterizations are adapted from B. Braams, `lean-SFIT`,
`SFIT/Mellin/Basic/WeightedNorm.lean` (<https://github.com/bjbraams/lean-SFIT>). Reference:
C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis and Its Basic
Associated Metric*, Definition 6.1 and Remark 6.2, p. 125, and Lemma 6.3, p. 126.

## Main results

* `TauCeti.mellinWeightedENorm`: the norm `‖f‖_{X_c} = ∫₀^∞ x^{c-1} ‖f(x)‖ dx` in `ℝ≥0∞`.
* `TauCeti.mellinWeightedENorm_eq_lintegral_eNorm`: `‖f‖_{X_{Re s}}` is the lower integral of the
  extended norm of the Mellin integrand at `s`.
* `MellinConvergent.aestronglyMeasurable`: a function whose Mellin transform converges absolutely
  somewhere is a.e.-strongly measurable on `(0, ∞)`.
* `TauCeti.mellinConvergent_iff_mellinWeightedENorm_lt_top`: for a.e.-strongly measurable `f`,
  `f ∈ X_{Re s}` iff the norm is finite.
* `TauCeti.eNorm_mellin_le_mellinWeightedENorm`: `‖𝓜f(s)‖ ≤ ‖f‖_{X_{Re s}}` for all `f` and `s`.
-/

public section

open Set MeasureTheory Complex
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E]

namespace TauCeti

/-- The weighted norm `‖f‖_{X_c} = ∫₀^∞ x^{c-1} ‖f(x)‖ dx` of the Mellin space `X_c`, as an
extended nonnegative real. For an a.e.-strongly measurable `f` it is `⊤` exactly when `f ∉ X_c`
(`TauCeti.mellinConvergent_iff_mellinWeightedENorm_lt_top`). -/
noncomputable def mellinWeightedENorm (c : ℝ) (f : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (c - 1)) * ‖f x‖ₑ

/-- Unfolding lemma for `TauCeti.mellinWeightedENorm`. -/
theorem mellinWeightedENorm_def (c : ℝ) (f : ℝ → E) :
    mellinWeightedENorm c f = ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (c - 1)) * ‖f x‖ₑ :=
  (rfl)

variable [NormedSpace ℂ E]

/-- The weighted norm on the line `Re s` is the lower integral of the extended norm of the Mellin
integrand `x ↦ x^{s-1} f(x)` over `(0, ∞)`. -/
theorem mellinWeightedENorm_eq_lintegral_eNorm (f : ℝ → E) (s : ℂ) :
    mellinWeightedENorm s.re f = ∫⁻ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1) • f x‖ₑ := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [eNorm_smul, ← ofReal_norm ((x : ℂ) ^ (s - 1)), norm_cpow_eq_rpow_re_of_pos hx, sub_re,
    one_re]

end TauCeti

/-- If the Mellin transform of `f` converges absolutely at some `s`, then `f` is a.e.-strongly
measurable on `(0, ∞)`: the weight `x^{s-1}` vanishes nowhere there. -/
theorem MellinConvergent.aestronglyMeasurable [NormedSpace ℂ E] {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f s) : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  refine (aestronglyMeasurable_fun_smul_iff₀ (by fun_prop : Measurable fun x : ℝ ↦
    (x : ℂ) ^ (s - 1)).aestronglyMeasurable ?_).mp hf.1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (ne_of_gt hx)))

namespace TauCeti

variable [NormedSpace ℂ E]

/-- For a.e.-strongly measurable `f`, the Mellin transform converges absolutely at `s` exactly
when the weighted norm `‖f‖_{X_{Re s}}` is finite. -/
theorem mellinConvergent_iff_mellinWeightedENorm_lt_top {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (s : ℂ) :
    MellinConvergent f s ↔ mellinWeightedENorm s.re f < ⊤ := by
  rw [mellinWeightedENorm_eq_lintegral_eNorm]
  refine ⟨fun h ↦ h.hasFiniteIntegral, fun h ↦ ⟨?_, h⟩⟩
  refine AEStronglyMeasurable.smul ?_ hf
  exact (by fun_prop : Measurable fun x : ℝ ↦ (x : ℂ) ^ (s - 1)).aestronglyMeasurable

/-- The Mellin transform is bounded by the weighted norm on its line:
`‖𝓜f(s)‖ ≤ ‖f‖_{X_{Re s}}`. No convergence hypothesis is needed: off `X_{Re s}` the transform
is `0`. -/
theorem eNorm_mellin_le_mellinWeightedENorm (f : ℝ → E) (s : ℂ) :
    ‖mellin f s‖ₑ ≤ mellinWeightedENorm s.re f := by
  rw [mellinWeightedENorm_eq_lintegral_eNorm, mellin]
  exact eNorm_integral_le_lintegral_eNorm _

end TauCeti
