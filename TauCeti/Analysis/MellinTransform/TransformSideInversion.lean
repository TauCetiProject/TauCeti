/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.Complex.VerticalStrip.Line.Basic
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.LineShift

/-!
# Inversion of the Mellin transform on an open strip

A holomorphic function on a vertical strip, integrable on each vertical line and tending to zero
uniformly on closed substrips, is the Mellin transform of its inverse integral throughout the
strip. The inverse is independent of the integration line. Shifting that line to either side
of a given real part supplies power bounds at zero and infinity, ensuring absolute convergence
of the direct transform.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, §4-3, p. 273.
* J. Bertrand, P. Bertrand, J.-P. Ovarlez, *The Mellin transform*, in A. D. Poularikas (ed.),
  *Transforms and Applications Handbook*, CRC Press, 2019, Chapter 12, Theorem 12.1
  (under a quadratic decay bound).
-/

public section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology Real

namespace TauCeti

/-- **Mellin inversion from the transform side.** If `F` is holomorphic on `a < Re s < b`,
integrable on each vertical line there, and tends to zero as the height tends to either infinity
uniformly on closed substrips, then `mellinInv c F x` is independent of the line `c` for `x > 0`.
Its Mellin transform converges absolutely and equals `F s` throughout the strip. -/
theorem hasMellin_mellinInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {a b c : ℝ} (hc : c ∈ Ioo a b)
    (hF : DifferentiableOn ℂ F {s | s.re ∈ Ioo a b})
    (hdecay : ∀ α β, Icc α β ⊆ Ioo a b →
      TendstoUniformlyOn (fun (t σ : ℝ) ↦ F (σ + t * I)) 0 (cocompact ℝ) (Icc α β))
    (hint : ∀ σ ∈ Ioo a b, VerticalIntegrable F σ) :
    (∀ c' ∈ Ioo a b, ∀ x : ℝ, 0 < x → mellinInv c' F x = mellinInv c F x) ∧
      ∀ s : ℂ, s.re ∈ Ioo a b → HasMellin (mellinInv c F) s (F s) := by
  have hd (z : ℂ) (hz : z.re ∈ Ioo a b) : DifferentiableAt ℂ F z :=
    hF.differentiableAt ((isOpen_Ioo.preimage continuous_re).mem_nhds hz)
  have hshift {l r : ℝ} (hl : l ∈ Ioo a b) (hr : r ∈ Ioo a b) (hlr : l ≤ r)
      {x : ℝ} (hx : 0 < x) : mellinInv r F x = mellinInv l F x := by
    have hsub := Icc_subset_Ioo hl.1 hr.2
    refine mellinInv_eq_mellinInv_of_differentiableOn hlr hx.le
      (fun z hz ↦ (hd z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hd z (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
      (hint r hr) (hint l hl) ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    apply eventually_prod_principal_iff.mpr
    simpa only [Pi.zero_apply, dist_comm (0 : E)] using
      (Metric.tendstoUniformlyOn_iff.mp (hdecay l r hsub) ε hε)
  have heq {l r : ℝ} (hl : l ∈ Ioo a b) (hr : r ∈ Ioo a b) {x : ℝ} (hx : 0 < x) :
      mellinInv l F x = mellinInv r F x := by
    rcases le_total l r with h | h
    · exact (hshift hl hr h hx).symm
    · exact hshift hr hl h hx
  refine ⟨fun c' hc' x hx ↦ heq hc' hc hx, ?_⟩
  intro s hs
  obtain ⟨l, hal, hls⟩ := exists_between hs.1
  obtain ⟨r, hsr, hrb⟩ := exists_between hs.2
  have hl : l ∈ Ioo a b := ⟨hal, hls.trans hs.2⟩
  have hr : r ∈ Ioo a b := ⟨hs.1.trans hsr, hrb⟩
  -- Shift to the left near zero and to the right near infinity to obtain absolute convergence.
  have hconv (d : ℝ) (hd' : d ∈ Ioo a b) (z : ℂ) (hz : l < z.re ∧ z.re < r) :
      MellinConvergent (mellinInv d F) z := by
    refine mellinConvergent_of_isBigO_rpow
      ((continuousOn_mellinInv (hint d hd')).locallyIntegrableOn measurableSet_Ioi)
      ((mellinInv_isLittleO_atTop F r).isBigO.congr' ?_ EventuallyEq.rfl) hz.2
      ((mellinInv_isLittleO_nhdsGT_zero F l).isBigO.congr' ?_ EventuallyEq.rfl) hz.1
    · exact (eventually_gt_atTop 0).mono fun x hx ↦ heq hr hd' hx
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact heq hl hd' hx
  refine ⟨hconv c hc s ⟨hls, hsr⟩, ?_⟩
  have hcont : ContinuousAt (fun t : ℝ ↦ F (s.re + t * I)) s.im :=
    (continuous_comp_ofReal_add_mul_I (σ := s.re) fun y ↦
      (hd (s.re + y * I) (by simpa using hs)).continuousAt).continuousAt
  have hval := mellin_mellinInv_eq (s := s) rfl (hint s.re hs) hcont
    (hconv s.re hs (s.re : ℂ) (by simpa using And.intro hls hsr))
  rw [← hval, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [heq hc hs hx]

end TauCeti
