/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals of spliced curves

A function spliced at `τ` can be integrated on either side without a matching condition at `τ`.
For integrands that agree outside an interval, the difference of their integrals is controlled
by the two integrals on that interval.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {F₁ F₂ : ℝ → E} {t τ T : ℝ}

/-- An interval integral ending at the splice uses only the first integrand. -/
theorem integral_piecewise_Iio_left [NormedSpace ℝ E] (htτ : t ≤ τ) :
    ∫ s in t..τ, (Iio τ).piecewise F₁ F₂ s = ∫ s in t..τ, F₁ s :=
  intervalIntegral.integral_congr_Ioo_of_le htτ fun _ hr ↦ piecewise_eq_of_mem _ _ _ hr.2

/-- An interval integral starting at the splice uses only the second integrand. -/
theorem integral_piecewise_Iio_right [NormedSpace ℝ E] (hτT : τ ≤ T) :
    ∫ s in τ..T, (Iio τ).piecewise F₁ F₂ s = ∫ s in τ..T, F₂ s :=
  intervalIntegral.integral_congr_Ioo_of_le hτT fun _ hr ↦
    piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hr.1.le)

/-- Splicing integrable functions at `τ` preserves integrability on `[t, T]`. -/
theorem integrableOn_piecewise_Iio {μ : Measure ℝ} (h₁ : IntegrableOn F₁ (Icc t T) μ)
    (h₂ : IntegrableOn F₂ (Icc τ T) μ) : IntegrableOn ((Iio τ).piecewise F₁ F₂) (Icc t T) μ := by
  apply Integrable.piecewise measurableSet_Iio.nullMeasurableSet
  · rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio]
    exact h₁.mono_set inter_subset_right
  · rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio.compl]
    exact h₂.mono_set fun r hr ↦ ⟨notMem_Iio.1 hr.1, hr.2.2⟩

/-- If a measure has no mass at points, replacing an integrand on a subinterval preserves
integrability when the replacement is integrable there. The difference of the full integrals
is bounded by the norm of the replacement integral plus the integral of the norm of the
original integrand on that subinterval. -/
theorem intervalIntegrable_and_norm_integral_sub_le_of_eqOn_Ioo [NormedSpace ℝ E] {μ : Measure ℝ}
    [NullSingletonClass μ] {f g : ℝ → E} {a t u b : ℝ} (hat : a ≤ t) (htu : t ≤ u)
    (hub : u ≤ b) (hf : IntervalIntegrable f μ a b) (hg : IntervalIntegrable g μ t u)
    (hleft : EqOn g f (Ioo a t)) (hright : EqOn g f (Ioo u b)) :
    IntervalIntegrable g μ a b ∧
      ‖(∫ s in a..b, g s ∂μ) - ∫ s in a..b, f s ∂μ‖ ≤
        ‖∫ s in t..u, g s ∂μ‖ + ∫ s in t..u, ‖f s‖ ∂μ := by
  have hab := hat.trans (htu.trans hub)
  have hrestrict {x y : ℝ} (hxy : x ≤ y) (hax : a ≤ x) (hyb : y ≤ b) :
      IntervalIntegrable f μ x y :=
    hf.mono_set (by simpa only [uIcc_of_le hab, uIcc_of_le hxy] using Icc_subset_Icc hax hyb)
  have hfl := hrestrict hat le_rfl (htu.trans hub)
  have hfm := hrestrict htu hat hub
  have hfr := hrestrict hub (hat.trans htu) le_rfl
  have hgl := hfl.congr_uIoo (uIoo_of_le hat ▸ hleft.symm)
  have hgr := hfr.congr_uIoo (uIoo_of_le hub ▸ hright.symm)
  have hgall := (hgl.trans hg).trans hgr
  have hzero {x y : ℝ} (hxy : x ≤ y) (h : EqOn g f (Ioo x y)) :
      (∫ s in x..y, g s - f s ∂μ) = 0 := by
    calc
      _ = ∫ _ in x..y, (0 : E) ∂μ :=
        intervalIntegral.integral_congr_Ioo_of_le hxy fun s hs ↦ sub_eq_zero.mpr (h hs)
      _ = 0 := intervalIntegral.integral_zero
  have hm : (∫ s in a..b, g s - f s ∂μ) = ∫ s in t..u, g s - f s ∂μ := by
    have hl := hgl.sub hfl
    have hm := hg.sub hfm
    have hr := hgr.sub hfr
    calc
      _ = ((∫ s in a..t, g s - f s ∂μ) + (∫ s in t..u, g s - f s ∂μ)) +
          ∫ s in u..b, g s - f s ∂μ := by
        rw [intervalIntegral.integral_add_adjacent_intervals hl hm,
          intervalIntegral.integral_add_adjacent_intervals (hl.trans hm) hr]
      _ = _ := by rw [hzero hat hleft, hzero hub hright, zero_add, add_zero]
  refine ⟨hgall, ?_⟩
  rw [← intervalIntegral.integral_sub hgall hf, hm, intervalIntegral.integral_sub hg hfm]
  have hold := intervalIntegral.norm_integral_le_integral_norm (μ := μ) (f := f) htu
  exact (norm_sub_le _ _).trans (add_le_add_right hold _)

end TauCeti
