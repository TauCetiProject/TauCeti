/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Powers of prefix integrals against `dr / r`

For a function `ψ ≥ 0` on the positive reals, almost everywhere measurable on `(0, s]` for the
multiplicative Haar measure `dr / r` (`TauCeti.multHaar`), whose prefix integral
`a(s) = ∫₀ˢ ψ(r) dr / r` is finite, and a real `q ≥ 0`, the fundamental theorem of calculus for
the absolutely continuous function `a ^ (q + 1)` gives
`a(s) ^ (q + 1) = (q + 1) ∫₀ˢ a(r) ^ q ψ(r) dr / r`
(`TauCeti.setLIntegral_Ioc_multHaar_rpow_add_one`). The values are in `ℝ≥0∞`, and no
integrability of `ψ` beyond the finiteness of `a(s)` is needed.

## Main results

* `TauCeti.setLIntegral_Ioc_multHaar_rpow_add_one`: `a(s) ^ (q + 1) = (q + 1) ∫₀ˢ a ^ q ψ dr / r`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- **Powers of a prefix integral.** For `q ≥ 0` and a function `ψ ≥ 0`, almost everywhere
measurable on `(0, s]` for `dr / r`, whose prefix integral `a(s) = ∫₀ˢ ψ(r) dr / r` is finite,
`a(s) ^ (q + 1) = (q + 1) ∫₀ˢ a(r) ^ q ψ(r) dr / r`. -/
theorem setLIntegral_Ioc_multHaar_rpow_add_one {ψ : ℝ → ℝ≥0∞} {q s : ℝ}
    (hψ : AEMeasurable ψ (multHaar.restrict (Ioc 0 s))) (hq : 0 ≤ q)
    (hs : ∫⁻ r in Ioc 0 s, ψ r ∂multHaar ≠ ∞) :
    (∫⁻ r in Ioc 0 s, ψ r ∂multHaar) ^ (q + 1) =
      ENNReal.ofReal (q + 1) *
        ∫⁻ r in Ioc 0 s, (∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ q * ψ r ∂multHaar := by
  -- The fundamental theorem of calculus for the absolutely continuous function `a ^ (q + 1)`,
  -- whose derivative is `(q + 1) a ^ q ψ(r) / r` at almost every `r`.
  have hq1 : 0 < q + 1 := by linarith
  rcases le_or_gt s 0 with hs0 | hs0
  · simp [Ioc_eq_empty_of_le hs0, ENNReal.zero_rpow_of_pos hq1]
  -- Pass to Lebesgue measure: `a(r) = ∫₀ʳ f` with `f(r) = r⁻¹ ψ(r)`.
  set f : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal r⁻¹ * ψ r
  have hprefix (r : ℝ) : ∫⁻ v in Ioc 0 r, ψ v ∂multHaar = ∫⁻ v in Ioc 0 r, f v := by
    rw [setLIntegral_multHaar_eq_setLIntegral measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
  have hac : volume.restrict (Ioc 0 s) ≪ multHaar.restrict (Ioc 0 s) := by
    have := volume_Ioi_absolutelyContinuous_multHaar.restrict (Ioc 0 s)
    rwa [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self] at this
  have hf : AEMeasurable f (volume.restrict (Ioc 0 s)) :=
    measurable_inv.ennreal_ofReal.aemeasurable.mul (hψ.mono_ac hac)
  have hfin : ∫⁻ v in Ioc 0 s, f v ≠ ∞ := hprefix s ▸ hs
  set g : ℝ → ℝ := fun r ↦ (f r).toReal
  have hg : IntegrableOn g (Ioc 0 s) := integrable_toReal_of_lintegral_ne_top hf hfin
  have hfg : ∀ᵐ r ∂volume.restrict (Ioc 0 s), ENNReal.ofReal (g r) = f r :=
    (ae_lt_top' hf hfin).mono fun r hr ↦ ENNReal.ofReal_toReal hr.ne
  set G : ℝ → ℝ := fun r ↦ ∫ v in 0..r, g v
  have hGnonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ G r :=
    intervalIntegral.integral_nonneg_of_forall hr fun _ ↦ ENNReal.toReal_nonneg
  have hGeq {r : ℝ} (hr : r ∈ Icc 0 s) : ∫⁻ v in Ioc 0 r, f v = ENNReal.ofReal (G r) := by
    have hsub : Ioc 0 r ⊆ Ioc 0 s := Ioc_subset_Ioc_right hr.2
    simp only [G]
    rw [intervalIntegral.integral_of_le hr.1, ofReal_integral_eq_lintegral_ofReal (hg.mono_set hsub)
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    exact (setLIntegral_congr_fun_ae measurableSet_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).1 (ae_restrict_of_ae_restrict_of_subset hsub hfg))
      ).symm
  have hgi : IntervalIntegrable g volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le).2 hg
  -- The integrand `g * G ^ q` is integrable on `(0, s]`, since `G` is continuous on `[0, s]`.
  have hGcont : ContinuousOn G (uIcc 0 s) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le hs0.le]; exact integrableOn_Icc_iff_integrableOn_Ioc (by simp) |>.2 hg)
  have hint : IntegrableOn (fun r ↦ g r * G r ^ q) (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le).1
      (hgi.mul_continuousOn (hGcont.rpow_const fun _ _ ↦ Or.inr hq))
  have hkey : G s ^ (q + 1) = (q + 1) * ∫ r in Ioc 0 s, g r * G r ^ q := by
    rw [← intervalIntegral.integral_of_le hs0.le, hgi.integral_mul_rpow_integral hq]
    simp only [G]
    field_simp
  have hrhs : ∫⁻ r in Ioc 0 s, (∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ q * ψ r ∂multHaar =
      ENNReal.ofReal (∫ r in Ioc 0 s, g r * G r ^ q) := by
    rw [setLIntegral_multHaar_eq_setLIntegral measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioc).2
        (ae_of_all _ fun r hr ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (hGnonneg hr.1.le) q)))]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hfg] with r hfr hr
    rw [hprefix, hGeq (Ioc_subset_Icc_self hr), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_rpow_of_nonneg (hGnonneg hr.1.le) hq, hfr hr]
    ring
  rw [hprefix, hGeq (right_mem_Icc.2 hs0.le), ENNReal.ofReal_rpow_of_nonneg (hGnonneg hs0.le)
    hq1.le, hkey, ENNReal.ofReal_mul hq1.le, hrhs]

end TauCeti
