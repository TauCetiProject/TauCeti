/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Successive densities, the first one not measurable

Mathlib's `MeasureTheory.withDensity_mul₀` says that two successive densities multiply when both are
almost everywhere measurable. Here the first density is arbitrary, and the second one is almost
everywhere measurable and finite: `μ.withDensity (f * g) = (μ.withDensity f).withDensity g`.

## Main results

* `MeasureTheory.lintegral_withDensity_le_lintegral_mul'`: `∫⁻ g d(f μ) ≤ ∫⁻ f g dμ` for arbitrary
  `f` and `g`.
* `MeasureTheory.withDensity_mul_of_ae_ne_top`: successive densities multiply, without measurability
  of the first one.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The integral of `g` against the measure with density `f` is at most the integral of
`f * g`. This is `MeasureTheory.lintegral_withDensity_le_lintegral_mul` without measurability of the
density. -/
theorem lintegral_withDensity_le_lintegral_mul' (μ : Measure α) (f g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂μ.withDensity f ≤ ∫⁻ x, f x * g x ∂μ := by
  have hsimple (φ : SimpleFunc α ℝ≥0∞) : ∫⁻ x, φ x ∂μ.withDensity f ≤ ∫⁻ x, f x * φ x ∂μ := by
    classical
    induction φ using SimpleFunc.induction with
    | @const c s hs =>
      have hs₁ (x : α) : (SimpleFunc.piecewise s hs (.const α c) (.const α 0)) x =
          s.indicator (fun _ ↦ c) x := by
        rw [SimpleFunc.piecewise_apply, SimpleFunc.const_apply, SimpleFunc.const_apply,
          Set.indicator_apply]
      have hs₂ (x : α) : f x * s.indicator (fun _ ↦ c) x = s.indicator (fun x ↦ c * f x) x := by
        by_cases hx : x ∈ s <;> simp [hx, mul_comm]
      simp only [hs₁, hs₂]
      rw [lintegral_indicator_const hs, withDensity_apply _ hs, lintegral_indicator hs]
      exact lintegral_const_mul_le _ _
    | add _ hφ hψ =>
      simp only [add_apply, mul_add]
      rw [lintegral_add_left (SimpleFunc.measurable _)]
      exact (add_le_add hφ hψ).trans (le_lintegral_add _ _)
  rw [lintegral_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  rw [← SimpleFunc.lintegral_eq_lintegral]
  exact (hsimple φ).trans (lintegral_mono fun x ↦ mul_le_mul_right (hφ x) _)

/-- **Successive densities multiply**, for an arbitrary first density `f` and a second density `g`
that is almost everywhere measurable and finite. If both densities are almost everywhere measurable,
`g` may take the value `∞`: see `MeasureTheory.withDensity_mul₀`. -/
theorem withDensity_mul_of_ae_ne_top (f : α → ℝ≥0∞) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ)
    (hfin : ∀ᵐ x ∂μ, g x ≠ ∞) :
    μ.withDensity (fun x ↦ f x * g x) = (μ.withDensity f).withDensity g := by
  wlog hgm : Measurable g generalizing g
  · have h := hg.ae_eq_mk
    rw [withDensity_congr_ae (h.mono fun x hx ↦ congrArg (f x * ·) hx),
      withDensity_congr_ae ((withDensity_absolutelyContinuous μ f).ae_le h)]
    exact this hg.measurable_mk.aemeasurable
      (by filter_upwards [h, hfin] with x hx hx' using hx ▸ hx') hg.measurable_mk
  ext t ht
  rw [withDensity_apply _ ht, withDensity_apply _ ht, restrict_withDensity ht]
  refine le_antisymm ?_ (lintegral_withDensity_le_lintegral_mul' _ f g)
  obtain ⟨k, hk, hkle, hkeq⟩ :=
    exists_measurable_le_lintegral_eq (μ.restrict t) fun x ↦ f x * g x
  have hkg : k =ᵐ[μ.restrict t] (k / g) * g := by
    filter_upwards [ae_restrict_of_ae hfin] with x hx
    rcases eq_or_ne (g x) 0 with h0 | h0
    · have h := hkle x
      simp_all
    · exact (ENNReal.div_mul_cancel h0 hx).symm
  rw [hkeq, lintegral_congr_ae hkg, ← lintegral_withDensity_eq_lintegral_mul _ (hk.div hgm) hgm]
  exact lintegral_mono' (withDensity_mono (.of_forall fun x ↦ ENNReal.div_le_of_le_mul (hkle x)))
    le_rfl

end MeasureTheory
