/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A weighted mean bound from the mass of a set

Let `w ≥ 0` be a weight that is at least `1` on a set `s`, and let `g ≥ 0` vanish on `s` and be at
most `B` off `s`. Then the ratio `∫ g dμ / ∫ w dμ` is at most `B μ(sᶜ) / μ(s)`.

With `g x = |x - lam| w x` and `s = {lam}`, the ratio is the distance from `lam` to the mean of `x`
for the weight `w`, when `lam` is an endpoint of an interval carrying `μ`. A weight that equals `1`
at `lam` and is small elsewhere shows that this mean is close to `lam`.
-/

public section

open MeasureTheory

namespace TauCeti

/-- Let `w ≥ 0` be at least `1` on `s`, and let `g ≥ 0` be nonpositive on `s` and at most `B` off
`s`. Any `δ` with `δ ∫ w dμ ≤ ∫ g dμ` is at most `B` times the ratio of the mass of the
complement of `s` to the mass of `s`. -/
theorem le_mul_measureReal_compl_div_of_mul_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) (hμs : 0 < μ.real s)
    {w g : α → ℝ} {B δ : ℝ} (hw : Integrable w μ) (hw0 : 0 ≤ᵐ[μ] w) (hws : ∀ x ∈ s, 1 ≤ w x)
    (hg0 : 0 ≤ᵐ[μ] g) (hgs : ∀ x ∈ s, g x ≤ 0) (hgB : ∀ᵐ x ∂μ, x ∉ s → g x ≤ B)
    (h : δ * ∫ x, w x ∂μ ≤ ∫ x, g x ∂μ) :
    δ ≤ B * (μ.real sᶜ / μ.real s) := by
  have hle : ∫ x, g x ∂μ ≤ B * μ.real sᶜ := by
    have hi : ∫ x, sᶜ.indicator (fun _ ↦ B) x ∂μ = B * μ.real sᶜ := by
      rw [integral_indicator_const _ hs.compl, smul_eq_mul, mul_comm]
    rw [← hi]
    refine integral_mono_of_nonneg hg0 ((integrable_const B).indicator hs.compl) ?_
    filter_upwards [hgB] with x hx
    by_cases hxs : x ∈ s
    · simpa [hxs] using hgs x hxs
    · simpa [hxs] using hx hxs
  have hge : μ.real s ≤ ∫ x, w x ∂μ := by
    have h1 := setIntegral_ge_of_const_le_real hs (measure_ne_top μ s) hws hw.integrableOn
    rw [one_mul] at h1
    exact h1.trans (setIntegral_le_integral hw hw0)
  rw [← mul_div_assoc, le_div_iff₀ hμs]
  rcases le_total δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ hμs.le).trans ((integral_nonneg_of_ae hg0).trans hle)
  · exact (mul_le_mul_of_nonneg_left hge hδ).trans (h.trans hle)

end TauCeti
