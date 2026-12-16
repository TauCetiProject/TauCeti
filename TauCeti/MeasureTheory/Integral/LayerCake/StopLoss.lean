/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.LayerCake.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stop-loss comparison of measures on the real line

For two measures `μ, ν` on `ℝ`, domination of the stop-loss transforms `∫⁻ (x - t)⁺` of `μ` by
those of `ν` for every `t ≥ a` gives domination of the integrals of `φ (max x a) - φ a` for every
nondecreasing convex `φ`. The function `φ (max x a) - φ a` is the integral from `0` to `(x - a)⁺`
of the right derivative `g` of `φ` shifted by `a`, so by the layer-cake formula its integral is
`∫⁻_(0,∞) μ(x > a + t) g(t) dt`. Since `g` is nondecreasing, a second layer-cake formula, in `g`,
reduces this to integrals of `t ↦ μ(x > a + t)` over half-lines, which are stop-loss transforms.

## Main results

* `TauCeti.lintegral_comp_max_sub_le_of_lintegral_max_sub_le`: comparison of the stop-loss
  transforms at every `t ≥ a`, in `ℝ≥0∞`, implies comparison of `∫⁻ (φ (max x a) - φ a)` for every
  nondecreasing convex `φ`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- If the stop-loss transforms of `μ` are dominated by those of `ν` from `a` on, then so are the
tail integrals `∫⁻_(0,∞) μ(x > a + t) g(t) dt` against a nondecreasing weight `g`: the layer-cake
formula in `g` reduces them to integrals over half-lines. -/
private theorem setLIntegral_measure_Ioi_mul_le {μ ν : Measure ℝ} {a : ℝ}
    (h : ∀ t ≥ a,
      ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν)
    {g : ℝ → ℝ} (hg : Monotone g) :
    ∫⁻ t in Ioi 0, μ (Ioi (a + t)) * ENNReal.ofReal (g t) ≤
      ∫⁻ t in Ioi 0, ν (Ioi (a + t)) * ENNReal.ofReal (g t) := by
  have hshift (ρ : Measure ℝ) (c : ℝ) : ∫⁻ t in Ioi c, ρ (Ioi (a + t)) =
      ∫⁻ x, ENNReal.ofReal (max (x - (a + c)) 0) ∂ρ := by
    rw [lintegral_max_sub_zero_eq_lintegral_measure_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self _ c]
    refine lintegral_congr fun s ↦ ?_
    simp only [indicator, mem_Ioi, lt_add_iff_pos_right, add_assoc]
  have hm (ρ : Measure ℝ) : Measurable fun t ↦ ρ (Ioi (a + t)) :=
    Antitone.measurable fun x y hxy ↦ measure_mono (Ioi_subset_Ioi (by linarith))
  have hgm : Measurable fun t ↦ max (g t) 0 := hg.measurable.max measurable_const
  -- Each superlevel set of `g` in `(0, ∞)` is an upper set, hence a half-line up to a point.
  have key (r : ℝ) : ∫⁻ t in {t | r < max (g t) 0} ∩ Ioi 0, μ (Ioi (a + t)) ≤
      ∫⁻ t in {t | r < max (g t) 0} ∩ Ioi 0, ν (Ioi (a + t)) := by
    set V := {t | r < max (g t) 0} ∩ Ioi 0
    have hV : IsUpperSet V := fun x y hxy hx ↦
      ⟨hx.1.trans_le (max_le_max (hg hxy) le_rfl), hx.2.trans_le hxy⟩
    rcases V.eq_empty_or_nonempty with hV0 | hne
    · simp [hV0]
    have hbdd : BddBelow V := ⟨0, fun x hx ↦ hx.2.le⟩
    have h0 : 0 ≤ sInf V := le_csInf hne fun x hx ↦ hx.2.le
    have h₁ : Ioi (sInf V) ⊆ V := fun x hx ↦
      let ⟨_, hv, hvx⟩ := exists_lt_of_csInf_lt hne hx; hV hvx.le hv
    have hIci : volume.restrict (Ici (sInf V)) = volume.restrict (Ioi (sInf V)) :=
      (Measure.restrict_congr_set (Ioi_ae_eq_Ici' Real.volume_singleton)).symm
    calc ∫⁻ t in V, μ (Ioi (a + t)) ≤ ∫⁻ t in Ici (sInf V), μ (Ioi (a + t)) :=
          lintegral_mono_set fun x hx ↦ csInf_le hbdd hx
      _ ≤ ∫⁻ t in Ioi (sInf V), ν (Ioi (a + t)) := by
          rw [hIci, hshift, hshift]
          exact h _ (le_add_of_nonneg_right h0)
      _ ≤ ∫⁻ t in V, ν (Ioi (a + t)) := lintegral_mono_set h₁
  have hlc (ρ : Measure ℝ) : ∫⁻ t in Ioi 0, ρ (Ioi (a + t)) * ENNReal.ofReal (g t) =
      ∫⁻ r in Ioi 0, ∫⁻ t in {t | r < max (g t) 0} ∩ Ioi 0, ρ (Ioi (a + t)) := by
    calc _ = ∫⁻ t, ENNReal.ofReal (max (g t) 0) ∂(volume.restrict (Ioi 0)).withDensity
          fun t ↦ ρ (Ioi (a + t)) := by
          have hgm' : Measurable fun t ↦ ENNReal.ofReal (max (g t) 0) :=
            ENNReal.measurable_ofReal.comp hgm
          rw [lintegral_withDensity_eq_lintegral_mul _ (hm ρ) hgm']
          simp only [Pi.mul_apply, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]
      _ = _ := by
        rw [lintegral_eq_lintegral_meas_lt (f := fun t ↦ max (g t) 0) _
          (ae_of_all _ fun _ ↦ le_max_right _ _) hgm.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [withDensity_apply _ (measurableSet_lt measurable_const hgm),
          Measure.restrict_restrict (measurableSet_lt measurable_const hgm)]
  rw [hlc, hlc]
  exact lintegral_mono fun r ↦ key r

/-- **Stop-loss comparison for nondecreasing convex functions**, in `ℝ≥0∞`. If the stop-loss
transforms `∫⁻ (x - t)⁺` of `μ` are dominated by those of `ν` for every `t ≥ a`, then
`∫⁻ (φ (max x a) - φ a) dμ ≤ ∫⁻ (φ (max x a) - φ a) dν` for every nondecreasing convex `φ`. No
finiteness or integrability is assumed. -/
theorem lintegral_comp_max_sub_le_of_lintegral_max_sub_le {μ ν : Measure ℝ} {a : ℝ}
    (h : ∀ t ≥ a,
      ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ν)
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hφc : ConvexOn ℝ univ φ) :
    ∫⁻ x, ENNReal.ofReal (φ (max x a) - φ a) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (φ (max x a) - φ a) ∂ν := by
  -- `g` is the right derivative of `φ`, shifted by `a`.
  set g : ℝ → ℝ := fun t ↦ derivWithin φ (Ioi (a + t)) (a + t)
  have hD : Monotone fun x ↦ derivWithin φ (Ioi x) x := by
    have := hφc.monotoneOn_rightDeriv
    rw [interior_univ] at this
    exact monotoneOn_univ.1 this
  have hg : Monotone g := fun s t hst ↦ hD ((add_le_add_iff_left a).2 hst)
  have hgi (t : ℝ) : IntervalIntegrable g volume 0 t := hg.intervalIntegrable
  have hcont : Continuous φ := by
    have := hφc.continuousOn_interior
    rw [interior_univ] at this
    exact continuousOn_univ.1 this
  -- `φ (max x a) - φ a = ∫ t in 0..(x - a)⁺, g t`.
  have hrep (x : ℝ) : φ (max x a) - φ a = ∫ t in 0..max (x - a) 0, g t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun t ↦ φ (a + t))
      (le_max_right _ _) (hcont.comp (continuous_const.add continuous_id)).continuousOn
      (fun t _ ↦ ?_) (hgi _), ← max_add_add_left, add_sub_cancel, add_zero]
    have := (hφc.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)).comp t
      ((hasDerivAt_id t).const_add a).hasDerivWithinAt (s := Ioi t) fun s hs ↦ by
        simp only [id, mem_Ioi] at hs ⊢
        linarith
    simp only [id, mul_one] at this
    -- `φ ∘ (a + ·)` is `fun t ↦ φ (a + t)` and the derivative is `g t`, by definition.
    exact this
  have hfm : Measurable fun x : ℝ ↦ max (x - a) 0 :=
    (measurable_id.sub_const a).max measurable_const
  have hlc (ρ : Measure ℝ) : ∫⁻ x, ENNReal.ofReal (φ (max x a) - φ a) ∂ρ =
      ∫⁻ t in Ioi 0, ρ (Ioi (a + t)) * ENNReal.ofReal (g t) := by
    simp_rw [hrep]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul (f := fun x ↦ max (x - a) 0) (g := g) ρ
      (ae_of_all _ fun _ ↦ le_max_right _ _)
      hfm.aemeasurable (fun t _ ↦ hgi t)
      (ae_of_all _ fun _ ↦ (hφ.monotoneOn _).derivWithin_nonneg)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [setOf_lt_max_sub_zero ht.le]
  rw [hlc, hlc]
  exact setLIntegral_measure_Ioi_mul_le h hg

end TauCeti
