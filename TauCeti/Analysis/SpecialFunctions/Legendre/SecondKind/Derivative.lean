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

Away from `t = 1` the same formula, together with Legendre's equation for `Q_ν''`, shows that each
derivative gains one order of decay: on `[t₀, ∞)` with `1 < t₀`,
`Q_ν = O(t^{-(re ν + 1)})`, `Q_ν' = O(t^{-(re ν + 2)})` and `Q_ν'' = O(t^{-(re ν + 3)})`
uniformly (`Complex.isBigO_legendreQ_rpow_Ici`, `Complex.isBigO_deriv_legendreQ_rpow_Ici`,
`Complex.isBigO_iterate_deriv_two_legendreQ_rpow_Ici`). These bounds let series of point-pair
invariants `g_s` be differentiated term by term.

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

/-! ### Decay of the derivatives -/

section Decay

variable {ν : ℂ} {t₀ : ℝ}

/-- On `[t₀, ∞)` with `1 ≤ t₀`, a smaller power of `t` is dominated by a larger one. -/
private lemma isBigO_rpow_rpow_Ici {a b : ℝ} (hab : a ≤ b) (ht₀ : 1 ≤ t₀) :
    (fun t : ℝ ↦ t ^ a) =O[𝓟 (Ici t₀)] fun t ↦ t ^ b := by
  refine Asymptotics.IsBigO.of_bound 1 (eventually_principal.2 fun t ht ↦ ?_)
  have ht1 : 1 ≤ t := ht₀.trans ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le ht1 hab

/-- On `[t₀, ∞)` with `1 < t₀`, the factor `t² - 1` is comparable to `t²`. -/
private lemma mul_sq_le_sq_sub_one (ht₀ : 1 < t₀) {t : ℝ} (ht : t₀ ≤ t) :
    (1 - (t₀ ^ 2)⁻¹) * t ^ 2 ≤ t ^ 2 - 1 := by
  have h0 : 0 < t₀ ^ 2 := by positivity
  have h : t₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht 2
  have h' : 1 ≤ t ^ 2 * (t₀ ^ 2)⁻¹ := by rwa [le_mul_inv_iff₀ h0, one_mul]
  nlinarith

/-- On `[t₀, ∞)` with `1 < t₀`, `(t² - 1)⁻¹ = O(t⁻²)`. -/
private lemma isBigO_inv_sq_sub_one_Ici (ht₀ : 1 < t₀) :
    (fun t : ℝ ↦ ((t : ℂ) ^ 2 - 1)⁻¹) =O[𝓟 (Ici t₀)] fun t ↦ t ^ (-2 : ℝ) := by
  have hk : 0 < 1 - (t₀ ^ 2)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht₀ two_ne_zero))
  refine Asymptotics.IsBigO.of_bound (1 - (t₀ ^ 2)⁻¹)⁻¹ (eventually_principal.2 fun t ht ↦ ?_)
  have ht0 : 0 < t := by linarith [ht.out]
  have hle := mul_sq_le_sq_sub_one ht₀ ht.out
  have hpos : 0 < t ^ 2 - 1 := lt_of_lt_of_le (by positivity) hle
  have hn : ‖((t : ℂ) ^ 2 - 1)⁻¹‖ = (t ^ 2 - 1)⁻¹ := by
    rw [norm_inv, show (t : ℂ) ^ 2 - 1 = ((t ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg hpos.le]
  rw [hn, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_neg ht0.le,
    Real.rpow_two, ← mul_inv]
  exact inv_anti₀ (by positivity) hle

/-- **Uniform decay of `Q_ν` away from `t = 1`**: for `-1 < re ν` and `1 < t₀`,
`Q_ν(t) = O(t ^ (-(re ν + 1)))` uniformly on `[t₀, ∞)`. This strengthens
`Complex.isBigO_legendreQ_rpow_atTop` from a neighbourhood of `∞` to the whole half-line. -/
theorem isBigO_legendreQ_rpow_Ici (hν : -1 < ν.re) (ht₀ : 1 < t₀) :
    legendreQ ν =O[𝓟 (Ici t₀)] fun t ↦ t ^ (-(ν.re + 1)) := by
  have hσ : 0 < ν.re + 1 := by linarith
  set k := 1 - (t₀ ^ 2)⁻¹
  have hk : 0 < k := sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht₀ two_ne_zero))
  refine Asymptotics.IsBigO.of_bound ((2 / √k) ^ (ν.re + 1) / (ν.re + 1))
    (eventually_principal.2 fun t ht ↦ ?_)
  have ht0 : 0 < t := by linarith [ht.out]
  have hs : √k * t ≤ √(t ^ 2 - 1) :=
    calc √k * t = √(k * t ^ 2) := by rw [Real.sqrt_mul hk.le, Real.sqrt_sq ht0.le]
      _ ≤ √(t ^ 2 - 1) := Real.sqrt_le_sqrt (mul_sq_le_sq_sub_one ht₀ ht.out)
  have hkey : (2 / √(t ^ 2 - 1)) ^ (ν.re + 1) ≤ (2 / √k) ^ (ν.re + 1) * t ^ (-(ν.re + 1)) := by
    rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le, ← Real.mul_rpow (by positivity)
      (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hσ.le
    rw [← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity) hs
  calc ‖legendreQ ν t‖ ≤ (2 / √(t ^ 2 - 1)) ^ (ν.re + 1) / (ν.re + 1) :=
        norm_legendreQ_le hν (ht₀.trans_le ht.out)
    _ ≤ (2 / √k) ^ (ν.re + 1) * t ^ (-(ν.re + 1)) / (ν.re + 1) := by gcongr
    _ = (2 / √k) ^ (ν.re + 1) / (ν.re + 1) * ‖t ^ (-(ν.re + 1))‖ := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
        ring

/-- **Uniform decay of `Q_ν'`**: for `-1 < re ν` and `1 < t₀`,
`Q_ν'(t) = O(t ^ (-(re ν + 2)))` uniformly on `[t₀, ∞)`. -/
theorem isBigO_deriv_legendreQ_rpow_Ici (hν : -1 < ν.re) (ht₀ : 1 < t₀) :
    deriv (legendreQ ν) =O[𝓟 (Ici t₀)] fun t ↦ t ^ (-(ν.re + 2)) := by
  have hν' : -1 < (ν + 1).re := by rw [add_re, one_re]; linarith
  have h1 : 1 ≤ t₀ := ht₀.le
  -- `Q_ν' = (ν + 1) (t² - 1)⁻¹ (Q_{ν+1} - t Q_ν)`
  have he : deriv (legendreQ ν) =ᶠ[𝓟 (Ici t₀)]
      fun t ↦ (ν + 1) * (((t : ℂ) ^ 2 - 1)⁻¹ * (legendreQ (ν + 1) t - t * legendreQ ν t)) :=
    eventually_principal.2 fun t ht ↦ by
      rw [(hasDerivAt_legendreQ_right hν (ht₀.trans_le ht)).deriv, div_eq_mul_inv, mul_assoc]
  have hQ₁ : legendreQ (ν + 1) =O[𝓟 (Ici t₀)] fun t ↦ t ^ (-ν.re) :=
    (isBigO_legendreQ_rpow_Ici hν' ht₀).trans
      (isBigO_rpow_rpow_Ici (by rw [add_re, one_re]; linarith) h1)
  have ht : (fun t : ℝ ↦ (t : ℂ)) =O[𝓟 (Ici t₀)] fun t ↦ t :=
    Asymptotics.isBigO_of_le _ fun t ↦ by rw [norm_real]
  have htQ : (fun t ↦ (t : ℂ) * legendreQ ν t) =O[𝓟 (Ici t₀)] fun t ↦ t ^ (-ν.re) :=
    (ht.mul (isBigO_legendreQ_rpow_Ici hν ht₀)).congr' (.refl _ _)
      (eventually_principal.2 fun t ht ↦ by
        have ht0 : 0 < t := by linarith [ht.out]
        dsimp only
        rw [show -ν.re = 1 + -(ν.re + 1) by ring, Real.rpow_add ht0, Real.rpow_one])
  refine (((isBigO_inv_sq_sub_one_Ici ht₀).mul (hQ₁.sub htQ)).const_mul_left _).congr'
    he.symm (eventually_principal.2 fun t ht ↦ ?_)
  have ht0 : 0 < t := by linarith [ht.out]
  dsimp only
  rw [← Real.rpow_add ht0]
  ring_nf

/-- **Uniform decay of `Q_ν''`**: for `-1 < re ν` and `1 < t₀`,
`Q_ν''(t) = O(t ^ (-(re ν + 3)))` uniformly on `[t₀, ∞)`. -/
theorem isBigO_iterate_deriv_two_legendreQ_rpow_Ici (hν : -1 < ν.re) (ht₀ : 1 < t₀) :
    deriv^[2] (legendreQ ν) =O[𝓟 (Ici t₀)] fun t ↦ t ^ (-(ν.re + 3)) := by
  -- Legendre's equation gives `Q_ν'' = (t² - 1)⁻¹ (ν (ν + 1) Q_ν - 2 t Q_ν')`.
  have he : deriv^[2] (legendreQ ν) =ᶠ[𝓟 (Ici t₀)] fun t ↦ ((t : ℂ) ^ 2 - 1)⁻¹ *
      (ν * (ν + 1) * legendreQ ν t - 2 * (t * deriv (legendreQ ν) t)) :=
    eventually_principal.2 fun t ht ↦ by
      have ht1 : 1 < t := ht₀.trans_le ht
      have hne : (t : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast (by nlinarith : t ^ 2 - 1 ≠ 0)
      rw [eq_inv_mul_iff_mul_eq₀ hne]
      linear_combination (-1 : ℂ) * legendreQ_ode hν ht1
  have ht : (fun t : ℝ ↦ (t : ℂ)) =O[𝓟 (Ici t₀)] fun t ↦ t :=
    Asymptotics.isBigO_of_le _ fun t ↦ by rw [norm_real]
  have htQ' : (fun t ↦ (t : ℂ) * deriv (legendreQ ν) t) =O[𝓟 (Ici t₀)]
      fun t ↦ t ^ (-(ν.re + 1)) :=
    (ht.mul (isBigO_deriv_legendreQ_rpow_Ici hν ht₀)).congr' (.refl _ _)
      (eventually_principal.2 fun t ht ↦ by
        have ht0 : 0 < t := by linarith [ht.out]
        dsimp only
        rw [show -(ν.re + 1) = 1 + -(ν.re + 2) by ring, Real.rpow_add ht0, Real.rpow_one])
  refine ((isBigO_inv_sq_sub_one_Ici ht₀).mul
    (((isBigO_legendreQ_rpow_Ici hν ht₀).const_mul_left _).sub
      (htQ'.const_mul_left _))).congr' he.symm (eventually_principal.2 fun t ht ↦ ?_)
  have ht0 : 0 < t := by linarith [ht.out]
  dsimp only
  rw [← Real.rpow_add ht0]
  ring_nf

end Decay

end Complex
