/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Basic
-- Reuse the private Heine base and square-root estimates from SecondKind.
import all TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Argument derivative and boundary flux of the Legendre function of the second kind

For complex degree `ν` with `-1 < re ν`, Heine's integral defines `Q_ν(t)` on the real
interval `1 < t`. Its argument derivative is expressed in terms of `Q_ν` and `Q_{ν+1}`.
We use this formula to prove that `(1 - t²) Q_ν'(t) → 1` as `t → 1⁺`. For the radial Green
function `g_s(r) = -2 Q_{s-1}(cosh r)`, this gives the limiting outward flux
`2π sinh(r) g_s'(r) → 4π` around the pole.

## References

* B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Chapter II, §2.
* NIST Digital Library of Mathematical Functions, §§14.2, 14.10.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

private abbrev heineBase (t u : ℝ) := t + √(t ^ 2 - 1) * Real.cosh u

private abbrev heineKernel (ν : ℂ) (t u : ℝ) := (heineBase t u : ℂ) ^ (-(ν + 1))

private lemma norm_heineKernel_antitone {ν : ℂ} (hν : -1 ≤ ν.re) {a x : ℝ} (ha : 1 < a)
    (hax : a ≤ x) (u : ℝ) : ‖heineKernel ν x u‖ ≤ ‖heineKernel ν a u‖ := by
  have hbase : heineBase a u ≤ heineBase x u := by
    exact add_le_add hax (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith))
      (Real.cosh_pos u).le)
  simp only [heineKernel, heineBase, norm_cpow_base (ha.trans_le hax), norm_cpow_base ha,
    neg_re, add_re, one_re]
  exact Real.rpow_le_rpow_of_nonpos (base_pos ha u) hbase (by linarith)

private lemma hasDerivAt_heineKernel (ν : ℂ) {t : ℝ} (ht : 1 < t) (u : ℝ) :
    HasDerivAt (fun x ↦ heineKernel ν x u)
      ((ν + 1) / ((t : ℂ) ^ 2 - 1) * (heineKernel (ν + 1) t u - t * heineKernel ν t u)) t := by
  have hpos : 0 < t ^ 2 - 1 := by nlinarith
  have hb := base_pos ht u
  have hbase : HasDerivAt (heineBase · u)
      (1 + t / √(t ^ 2 - 1) * Real.cosh u) t := by
    refine ((hasDerivAt_id' t).add
      ((((hasDerivAt_pow 2 t).sub_const 1).sqrt hpos.ne').mul_const _)).congr_deriv ?_
    field_simp
    ring
  have hd := (hasStrictDerivAt_cpow_const (c := -(ν + 1))
    (ofReal_mem_slitPlane.mpr hb)).hasDerivAt.comp t hbase.ofReal_comp
  refine hd.congr_deriv ?_
  have hpow : heineKernel ν t u = (heineBase t u : ℂ) * heineKernel (ν + 1) t u := by
    calc
      _ = (heineBase t u : ℂ) ^ (1 + -(ν + 1 + 1)) := by
        unfold heineKernel
        congr 1
        ring
      _ = _ := by rw [cpow_add _ _ (ofReal_ne_zero.mpr hb.ne'), cpow_one]
  rw [hpow, ← neg_add', ← heineKernel]
  generalize heineKernel (ν + 1) t u = P
  have hr2 : (↑√(t ^ 2 - 1) : ℂ) ^ 2 = (t : ℂ) ^ 2 - 1 := by
    exact_mod_cast sq_sqrt_sq_sub_one ht
  have hr0 : (↑√(t ^ 2 - 1) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sqrt_sq_sub_one_pos ht).ne'
  have ht0 : (t : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp
  linear_combination (ν + 1) * P * (t : ℂ) * cosh u * hr2

/-- The argument derivative of Heine's `Q_ν` on `(1, ∞)` for `-1 < ν.re`.
This is DLMF 14.10.4 with `μ = 0`. The paragraph after 14.10.7 extends the identity to
the associated Legendre function of the second kind. -/
theorem hasDerivAt_legendreQ_right {ν : ℂ} (hν : -1 < ν.re) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (legendreQ ν)
      ((ν + 1) / ((t : ℂ) ^ 2 - 1) * (legendreQ (ν + 1) t - t * legendreQ ν t)) t := by
  obtain ⟨a, ha, hat⟩ := exists_between ht
  have hν' : -1 < (ν + 1).re := by rw [add_re, one_re]; linarith
  let D (x : ℝ) (u : ℝ) := (ν + 1) / ((x : ℂ) ^ 2 - 1) *
    (heineKernel (ν + 1) x u - x * heineKernel ν x u)
  let B (u : ℝ) := ‖ν + 1‖ / (a ^ 2 - 1) *
    (‖heineKernel (ν + 1) a u‖ + (t + 1) * ‖heineKernel ν a u‖)
  have hInt {μ : ℂ} (hμ : -1 < μ.re) {x : ℝ} (hx : 1 < x) :
      IntegrableOn (heineKernel μ x) (Ioi 0) := integrableOn_legendreQ_integrand hμ hx
  have hDom : ∀ u x, x ∈ Ioo a (t + 1) → ‖D x u‖ ≤ B u := by
    intro u x hx
    have hd : 0 < a ^ 2 - 1 := by nlinarith
    have hdx : a ^ 2 - 1 ≤ x ^ 2 - 1 := by nlinarith [hx.1]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hnorm : ‖(x : ℂ) ^ 2 - 1‖ = x ^ 2 - 1 := by
      exact_mod_cast Real.norm_of_nonneg (hd.le.trans hdx)
    dsimp only [D, B]
    rw [norm_mul, norm_div, hnorm]
    apply mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) hd hdx) _ (norm_nonneg _)
      (by positivity)
    refine (norm_sub_le _ _).trans (add_le_add (norm_heineKernel_antitone hν'.le ha hx.1.le u) ?_)
    rw [norm_mul, Complex.norm_of_nonneg hx0]
    exact mul_le_mul hx.2.le (norm_heineKernel_antitone hν.le ha hx.1.le u)
      (norm_nonneg _) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := heineKernel ν) (F' := D)
    (μ := volume.restrict (Ioi 0)) (bound := B) (Ioo_mem_nhds hat (lt_add_one t))
    ((lt_mem_nhds ht).mono fun x hx ↦ (hInt hν hx).aestronglyMeasurable) (hInt hν ht)
    ((((hInt hν' ht).sub ((hInt hν ht).const_mul (t : ℂ))).const_mul _).aestronglyMeasurable)
    (ae_of_all _ hDom)
    (((hInt hν' ha).norm.add ((hInt hν ha).norm.const_mul _)).const_mul _)
    (ae_of_all _ fun u _ hx ↦ hasDerivAt_heineKernel ν (ha.trans hx.1) u)
  -- Identify the named kernel with Heine's integrand once, for both degrees.
  have hQ (μ : ℂ) : legendreQ μ = fun x ↦ ∫ u in Ioi (0 : ℝ), heineKernel μ x u :=
    funext (legendreQ_def μ)
  simpa only [hQ, D, integral_const_mul, integral_sub (hInt hν' ht) ((hInt hν ht).const_mul _)]
    using h.2

/-- The weighted argument derivative of `Q_ν` tends to one at its logarithmic singularity. -/
theorem tendsto_one_sub_sq_mul_deriv_legendreQ_nhdsGT_one {ν : ℂ} (hν : -1 < ν.re) :
    Tendsto (fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) * deriv (legendreQ ν) t) (𝓝[>] 1) (𝓝 1) := by
  have hs : 0 < (ν + 1).re := by rw [add_re, one_re]; linarith
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  -- Subtract Q₀ at both degrees and use Q₁ = t Q₀ - 1 to cancel the logarithms.
  have hν₀ := tendsto_legendreQ_sub_legendreQ_zero_nhdsGT_one hν
  have hs₀ := tendsto_legendreQ_sub_legendreQ_zero_nhdsGT_one (neg_one_lt_zero.trans hs)
  have h₁ := tendsto_legendreQ_sub_legendreQ_zero_nhdsGT_one (ν := 1) (by norm_num)
  have h : Tendsto (fun t : ℝ ↦ t * legendreQ ν t - legendreQ (ν + 1) t)
      (𝓝[>] 1) (𝓝 (ν + 1)⁻¹) := by
    have hlim := (((ht.mul hν₀).sub hs₀).add h₁).add_const 1
    rw [digamma_apply_add_one _ (ne_neg_natCast_of_re_pos hs),
      digamma_apply_add_one 1 (ne_neg_natCast_of_re_pos (by norm_num)), inv_one] at hlim
    convert hlim.congr' ?_ using 2
    · ring
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      rw [legendreQ_one ht']
      ring
  have hlim := h.const_mul (ν + 1)
  rw [mul_inv_cancel₀ (ne_zero_of_re_pos hs)] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [mem_Ioi] at ht'
  have ht0 : (t : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast (by nlinarith : t ^ 2 - 1 ≠ 0)
  rw [(hasDerivAt_legendreQ_right hν ht').deriv]
  field_simp
  ring

end Complex
