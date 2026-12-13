/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative

/-!
# Powers of prefix integrals against `dr / r`

For a function `ψ ≥ 0` on the positive reals, almost everywhere measurable on `(0, s]` for the
multiplicative Haar measure `dr / r` (`TauCeti.multHaar`), whose prefix integral
`a(s) = ∫₀ˢ ψ(r) dr / r` is finite, and a real `q ≥ 0`, the fundamental theorem of calculus for
the absolutely continuous function `a ^ (q + 1)` gives
`a(s) ^ (q + 1) = (q + 1) ∫₀ˢ a(r) ^ q ψ(r) dr / r`
(`TauCeti.setLIntegral_Ioc_multHaar_rpow_add_one`). The values are in `ℝ≥0∞`, and no
integrability of `ψ` beyond the finiteness of `a(s)` is needed.

Applied at the right endpoint of a set of scales, this formula turns a bound `k ≤ 2 a(s)`, valid
at the scales `s` where a decreasing function `t b` falls below `a`, into a bound for `k ^ P` by an
integral of `a ^ (P - 1) ψ` over the scales where `a < t b`
(`TauCeti.rpow_le_mul_setLIntegral_of_le_two_mul`).

## Main results

* `TauCeti.setLIntegral_Ioc_multHaar_rpow_add_one`: `a(s) ^ (q + 1) = (q + 1) ∫₀ˢ a ^ q ψ dr / r`.
* `TauCeti.rpow_le_mul_setLIntegral_of_le_two_mul`: if `k ≤ 2 a(s)` whenever `t b(s) ≤ a(s)`, for an
  antitone `b` tending to `0`, then `k ^ P ≤ 2 ^ P P ∫ a ^ (P - 1) ψ dr / r` over the `r > 0` with
  `a(r) < t b(r)`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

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

/-- **Balancing the split.** Let `P ≥ 1`, let `a(s) = ∫₀ˢ ψ(r) dr / r`, and let `b` be antitone.
Assume there is a positive `s` with `a(s)` finite and `t b(s) ≤ a(s)`. If `k ≤ 2 a(s)` for every
`s > 0` with `t b(s) ≤ a(s)`, then `k ^ P ≤ 2 ^ P P ∫ a ^ (P - 1) ψ dr / r`, integrated over the
`r > 0` with `a(r) < t b(r)`. -/
theorem rpow_le_mul_setLIntegral_of_le_two_mul {ψ : ℝ → ℝ≥0∞}
    (hψ : AEMeasurable ψ multHaar) {b : ℝ → ℝ≥0∞} (hb : Antitone b)
    {P t : ℝ} (hP : 1 ≤ P)
    (hs : ∃ s > 0, (∫⁻ r in Ioc 0 s, ψ r ∂multHaar) ≠ ⊤ ∧
      ENNReal.ofReal t * b s ≤ ∫⁻ r in Ioc 0 s, ψ r ∂multHaar) {k : ℝ≥0∞}
    (hk : ∀ s, 0 < s → ENNReal.ofReal t * b s ≤ ∫⁻ r in Ioc 0 s, ψ r ∂multHaar →
      k ≤ 2 * ∫⁻ r in Ioc 0 s, ψ r ∂multHaar) :
    k ^ P ≤ 2 ^ P * ENNReal.ofReal P * ∫⁻ r in {r | 0 < r ∧
        ∫⁻ v in Ioc 0 r, ψ v ∂multHaar < ENNReal.ofReal t * b r},
      (∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (P - 1) * ψ r ∂multHaar := by
  -- Take `s` just above the supremum `s'` of the integration set `E`, use the right-continuity
  -- of `a` at `s'`, and write `a(s') ^ P = P ∫₀^{s'} a ^ (P - 1) ψ dr / r`.
  set a : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ r in Ioc 0 s, ψ r ∂multHaar
  have ha_mono : Monotone a := monotone_setLIntegral_Ioc ψ 0
  set E : Set ℝ := {r | 0 < r ∧ a r < ENNReal.ofReal t * b r}
  obtain ⟨S, hS0, hSfin, hS⟩ := hs
  have hE_bdd : BddAbove E := by
    refine ⟨S, fun r hr ↦ le_of_not_gt fun hSr ↦ ?_⟩
    exact hr.2.not_ge ((mul_le_mul_right (hb hSr.le) _).trans
      (hS.trans (ha_mono hSr.le)))
  set s' := sSup E with hs'def
  have hs'0 : 0 ≤ s' := Real.sSup_nonneg fun r hr ↦ hr.1.le
  -- Above `s'` the hypothesis applies, and `a` is right-continuous at `s'`.
  have hs'S : s' ≤ S := by
    rcases E.eq_empty_or_nonempty with hE | hE
    · simpa only [hs'def, hE, Real.sSup_empty] using hS0.le
    · exact csSup_le hE (fun r hr ↦ le_of_not_gt fun hSr ↦ hr.2.not_ge
        ((mul_le_mul_right (hb hSr.le) _).trans (hS.trans (ha_mono hSr.le))))
  have hfin : a s' ≠ ⊤ := ne_top_of_le_ne_top hSfin (ha_mono hs'S)
  have hKs : k ≤ 2 * a s' := by
    rcases lt_or_ge s' S with hlt | hle
    · refine ge_of_tendsto (ENNReal.Tendsto.const_mul
        (tendsto_setLIntegral_Ioc_nhdsGT multHaar ψ 0 ⟨S, hlt, hSfin⟩)
        (Or.inr ENNReal.ofNat_ne_top))
        (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      have hs0 : 0 < s := hs'0.trans_lt hs
      have hnot := notMem_of_csSup_lt hs hE_bdd
      simp only [E, mem_ofPred_eq, not_and, not_lt] at hnot
      exact hk s hs0 (hnot hs0)
    · exact (hk S hS0 hS).trans (mul_le_mul_right (ha_mono hle) _)
  have hpow : a s' ^ P = ENNReal.ofReal P *
      ∫⁻ r in Ioc 0 s', a r ^ (P - 1) * ψ r ∂multHaar := by
    have := setLIntegral_Ioc_multHaar_rpow_add_one hψ.restrict (q := P - 1) (by linarith) hfin
    rwa [sub_add_cancel] at this
  -- Below `s'` every `r > 0` lies in `E`, and `s'` itself is null.
  have hsub : Ioo 0 s' ⊆ E := by
    intro r hr
    have hne : E.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hs'def, hne, Real.sSup_empty] at hr
      exact absurd hr.1 (not_lt.2 hr.2.le)
    obtain ⟨e, he, hre⟩ := exists_lt_of_lt_csSup hne hr.2
    exact ⟨hr.1, (ha_mono hre.le).trans_lt (he.2.trans_le (mul_le_mul_right (hb hre.le) _))⟩
  calc k ^ P ≤ (2 * a s') ^ P := ENNReal.rpow_le_rpow hKs (by linarith)
    _ = 2 ^ P * (ENNReal.ofReal P * ∫⁻ r in Ioo 0 s', a r ^ (P - 1) * ψ r ∂multHaar) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), hpow,
          setLIntegral_congr Ioo_ae_eq_Ioc]
    _ ≤ 2 ^ P * (ENNReal.ofReal P * ∫⁻ r in E, a r ^ (P - 1) * ψ r ∂multHaar) :=
        mul_le_mul_right (mul_le_mul_right (lintegral_mono_set hsub) _) _
    _ = _ := by ring

end TauCeti
