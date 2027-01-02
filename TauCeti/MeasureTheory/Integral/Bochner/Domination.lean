/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Bounds for integrals under domination

If `u` and `v` are almost everywhere strongly measurable and `‖u - v‖ ≤ g` almost everywhere with
`g` integrable, then `‖∫ u - ∫ v‖ ≤ ∫ g`. Only the difference is dominated: `u` and `v` need not be
integrable.

If a function of two variables is bounded, for the first variable in a set `S` of finite measure, by
an integrable function of the second variable, then its integral over `S` is an integrable function
of the second variable as soon as it is almost everywhere strongly measurable.

If `‖u‖ ≤ M` almost everywhere for a measure of mass `0` or `1`, then `‖∫ u‖ ≤ |M|`.

## Main results

* `MeasureTheory.AEStronglyMeasurable.norm_integral_sub_integral_le_of_norm_sub_le`: the bound
  above.
* `MeasureTheory.integrable_setIntegral_of_forall_norm_le`: integrability of a dominated parametric
  integral over a set of finite measure.
* `MeasureTheory.norm_integral_le_abs_of_norm_le_const`: the bound for a measure of mass `0` or `1`.
-/

public section

namespace MeasureTheory

/-- If the difference of two almost everywhere strongly measurable functions is dominated almost
everywhere by an integrable function `g`, then their integrals differ by at most `∫ g`. The two
functions need not be integrable: they are either both integrable or both not, and in the latter
case both integrals are `0` by convention. -/
theorem AEStronglyMeasurable.norm_integral_sub_integral_le_of_norm_sub_le {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : α → E}
    {g : α → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, ‖u x - v x‖ ≤ g x) :
    ‖∫ x, u x ∂μ - ∫ x, v x ∂μ‖ ≤ ∫ x, g x ∂μ := by
  have hg0 : 0 ≤ᵐ[μ] g := h.mono fun x hx ↦ (norm_nonneg _).trans hx
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hg0), ofReal_norm,
    ofReal_integral_eq_lintegral_ofReal hg hg0]
  refine (TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub hu hv).trans
    (lintegral_mono_ae (h.mono fun x hx ↦ ?_))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

/-- For a measure of mass `0` or `1`, the integral of a function bounded almost everywhere by `M` is
bounded by `|M|`. The absolute value is needed for the zero measure, where `M` can be negative. -/
theorem norm_integral_le_abs_of_norm_le_const {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsZeroOrProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {M : ℝ}
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) : ‖∫ x, f x ∂μ‖ ≤ |M| :=
  (norm_integral_le_of_norm_le_const (hf.mono fun _ h ↦ h.trans (le_abs_self M))).trans
    (mul_le_of_le_one_right (abs_nonneg M) measureReal_le_one)

/-- Let `H s ω` depend on a parameter `ω`, and be bounded for `s` in a set `S` of finite measure by
an integrable function of `ω`. Then the integral of `H` over `S` is an integrable function of `ω`,
provided it is almost everywhere strongly measurable. -/
theorem integrable_setIntegral_of_forall_norm_le {ι Ω E : Type*} [MeasurableSpace ι]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {μ : Measure ι}
    {H : ι → Ω → E} {S : Set ι} (hS : μ S ≠ ⊤) {D : Ω → ℝ} (hD : Integrable D P)
    (hHD : ∀ᵐ ω ∂P, ∀ s ∈ S, ‖H s ω‖ ≤ D ω)
    (hm : AEStronglyMeasurable (fun ω ↦ ∫ s in S, H s ω ∂μ) P) :
    Integrable (fun ω ↦ ∫ s in S, H s ω ∂μ) P :=
  (hD.mul_const (μ.real S)).mono' hm
    (hHD.mono fun _ h ↦ norm_setIntegral_le_of_norm_le_const hS.lt_top h)

end MeasureTheory
