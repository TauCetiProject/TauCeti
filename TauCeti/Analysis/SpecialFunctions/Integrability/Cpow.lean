/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex powers on finite intervals

The weight `(1 - t) ^ s` is integrable up to one when `-1 < s.re`. On a positive interval
`[ρ, 1]`, multiplying by an arbitrary complex power of `t` and a continuous kernel preserves
integrability.

The product `u^s h(u)` is not integrable at zero when `Re s ≤ -1` and `h` has a nonzero right
limit at zero.

A continuous multiplier times a principal power of a continuous nonvanishing base is
integrable on a compact interval, including when the base crosses the branch cut.

For `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, the weight `t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ e`
times a function continuous on `[0, 1]` is integrable on `[0, 1]`, by comparison with the Beta
integral.

Two complex power singularities `(p - t) ^ r (q - t) ^ s` with `-1 < Re r`, `-1 < Re s` times a
function continuous on `[p, q]` are integrable between `p` and `q`, also when a base lies on the
branch cut: the norm is dominated by a multiple of `|t - p| ^ Re r |t - q| ^ Re s`. In particular,
for real `a > 0`, `Re δ > 0` and `Re ε > 0`, the weight `t ^ p (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)`
times a function continuous on `[1, a]` is integrable between `1` and `a`.
-/

public section

open Complex MeasureTheory Set
open scoped Interval Real

namespace TauCeti

/-- A complex power truncated to `(0, r)` is integrable when the real part of `s` exceeds `-1`. -/
theorem integrable_indicator_Ioo_ofReal_cpow {s : ℂ} (hs : -1 < s.re) (r : ℝ) :
    Integrable ((Ioo 0 r).indicator fun t : ℝ ↦ (t : ℂ) ^ s) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
  exact (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := r) hs).1.mono_set
    Ioo_subset_Ioc_self

/-- The right endpoint weight `(1 - t) ^ s` is integrable when `-1 < s.re`. -/
theorem intervalIntegrable_one_sub_ofReal_cpow {s : ℂ} (hs : -1 < s.re) (ρ : ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ)) ^ s) volume ρ 1 := by
  simpa only [ofReal_sub, ofReal_one, sub_zero, sub_sub_cancel] using
    ((intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1 - ρ) hs).comp_sub_left 1).symm

/-- Between `ρ > 0` and `1`, a complex power of `t` times a continuous kernel preserves
integrability of the endpoint weight `(1 - t) ^ s` when `-1 < s.re`. -/
theorem intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul {p s : ℂ} {K : ℝ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hs : -1 < s.re) (hK : ContinuousOn K (uIcc ρ 1)) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ p * (1 - (t : ℂ)) ^ s * K t) volume ρ 1 := by
  have hpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ p) (uIcc ρ 1) := by
    exact continuousOn_of_forall_continuousAt fun t ht =>
      continuous_ofReal.continuousAt.cpow continuousAt_const
        (ofReal_mem_slitPlane.mpr ((lt_min hρ zero_lt_one).trans_le ht.1))
  simpa only [Pi.mul_apply, mul_left_comm, mul_comm, mul_assoc] using
    (intervalIntegrable_one_sub_ofReal_cpow hs ρ).mul_continuousOn (hpow.mul hK)

/-- On a compact interval, a continuous multiplier times a principal power of a continuous
nonvanishing base is interval-integrable for any locally finite measure. -/
theorem intervalIntegrable_mul_cpow_of_ne_zero {h g : ℝ → ℂ} {α β : ℝ}
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hh : ContinuousOn h (uIcc α β)) (hg : ContinuousOn g (uIcc α β))
    (hg0 : ∀ x ∈ uIcc α β, g x ≠ 0) (e : ℂ) :
    IntervalIntegrable (fun x => h x * g x ^ e) μ α β := by
  have hg_meas := (hg.mono uIoc_subset_uIcc).aemeasurable (μ := μ) measurableSet_uIoc
  have hdom : ContinuousOn (fun x => ‖h x‖ * (‖g x‖ ^ e.re * Real.exp (Real.pi * |e.im|)))
      (uIcc α β) :=
    hh.norm.mul ((hg.norm.rpow_const
      (fun x hx => Or.inl (norm_ne_zero_iff.mpr (hg0 x hx)))).mul continuousOn_const)
  exact hdom.intervalIntegrable.mono_fun'
    (((hh.mono uIoc_subset_uIcc).aemeasurable measurableSet_uIoc).mul
      (hg_meas.pow_const e)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_cpow_le_mul_exp _ _) (norm_nonneg _))

/-- For `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, the weight
`t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ e` times a function continuous on `[0, 1]` is integrable on
`[0, 1]`, for every exponent `e`: its singular part is that of the Beta integral. -/
theorem intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul {a γ δ : ℂ}
    (hγ : 0 < γ.re) (hδ : 0 < δ.re) (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) (e : ℂ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ e * g t)
      volume 0 1 := by
  simpa only [mul_assoc] using (Complex.betaIntegral_convergent hγ hδ).mul_continuousOn
    (g := fun t : ℝ ↦ (a - t) ^ e * g t) (by
      rw [uIcc_of_le zero_le_one]
      exact ContinuousOn.mul (f := fun t : ℝ ↦ (a - t) ^ e) (fun t ht ↦
        (Complex.continuousAt_const_sub_ofReal_cpow_const (ha t ht) _).continuousWithinAt) hg)

/-- Two complex power singularities at the ends of a segment: for `-1 < Re r` and `-1 < Re s`,
`(p - t) ^ r (q - t) ^ s g t` is integrable between `p` and `q` for every `g` continuous on
`[p, q]`, whether or not a base lies on the branch cut: its norm is at most a multiple of
`|t - p| ^ Re r |t - q| ^ Re s ‖g t‖`. -/
theorem intervalIntegrable_sub_ofReal_cpow_mul_sub_ofReal_cpow_mul {p q : ℝ} {r s : ℂ}
    (hr : -1 < r.re) (hs : -1 < s.re) {g : ℝ → ℂ} (hg : ContinuousOn g (uIcc p q)) :
    IntervalIntegrable (fun t : ℝ ↦ ((p : ℂ) - t) ^ r * ((q : ℂ) - t) ^ s * g t) volume p q := by
  -- The dominating function `|t - p| ^ Re r |t - q| ^ Re s C ‖g t‖`.
  have hdom := (intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := p) (q := q) hr hs
    ).mul_continuousOn
    (continuousOn_const (c := Real.exp (π * |r.im|) * Real.exp (π * |s.im|)) |>.mul hg.norm)
  refine hdom.mono_fun' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact ((((measurable_const.sub measurable_ofReal).pow_const _).mul
      ((measurable_const.sub measurable_ofReal).pow_const _)).aestronglyMeasurable).mul
      ((hg.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
  · have hn (x : ℝ) : ‖(x : ℂ) - t‖ = |t - x| := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hb₁ := norm_cpow_le_mul_exp ((p : ℂ) - t) r
    have hb₂ := norm_cpow_le_mul_exp ((q : ℂ) - t) s
    rw [hn] at hb₁ hb₂
    simp only [norm_mul, Pi.mul_apply]
    calc ‖((p : ℂ) - t) ^ r‖ * ‖((q : ℂ) - t) ^ s‖ * ‖g t‖
        ≤ (|t - p| ^ r.re * Real.exp (π * |r.im|)) * (|t - q| ^ s.re * Real.exp (π * |s.im|)) *
            ‖g t‖ := by gcongr
      _ = _ := by ring

/-- For real `a > 0`, `Re δ > 0` and `Re ε > 0`, the weight
`t ^ p (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)` times a function continuous on `[1, a]` is integrable
between `1` and `a`, for every exponent `p`: the case `[1, a]` of
`intervalIntegrable_sub_ofReal_cpow_mul_sub_ofReal_cpow_mul`. -/
theorem intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_one_a {a : ℝ}
    {δ ε : ℂ} (ha : 0 < a) (hδ : 0 < δ.re) (hε : 0 < ε.re) (p : ℂ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (uIcc 1 a)) :
    IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ p * (1 - t) ^ (δ - 1) * ((a : ℂ) - t) ^ (ε - 1) *
      g t) volume 1 a := by
  have hpg : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ p * g t) (uIcc 1 a) :=
    ContinuousOn.mul (fun t ht ↦ (continuous_ofReal.continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.2 ((lt_min zero_lt_one ha).trans_le ht.1))).continuousWithinAt) hg
  refine (intervalIntegrable_sub_ofReal_cpow_mul_sub_ofReal_cpow_mul (p := 1) (q := a)
    (by simp only [sub_re, one_re]; linarith : -1 < (δ - 1).re)
    (by simp only [sub_re, one_re]; linarith : -1 < (ε - 1).re) hpg).congr fun t _ ↦ ?_
  simp only [ofReal_one]
  ring

/-- The integrand `e^{sit} (t + z)^{a−1}` is integrable on `[0, R]` for
`0 ≤ R` and `z ∈ slitPlane`. -/
theorem intervalIntegrable_exp_mul_add_cpow (s : ℝ) (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun t : ℝ ↦ cexp (s * I * t) * (t + z) ^ (a - 1)) volume 0 R := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.mul (by fun_prop) (ContinuousAt.cpow (by fun_prop) continuousAt_const
    (ofReal_add_mem_slitPlane hz ((uIcc_of_le hR).le ht).1))

open Filter Topology

/-- For `Re s ≤ -1`, the product `u^s h(u)` diverges in absolute integral at zero
if `h` has a nonzero right limit there. -/
theorem not_integrableOn_Ioo_cpow_mul {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : s.re ≤ -1)
    {h : ℝ → ℂ} {c : ℂ} (hc : Tendsto h (𝓝[>] 0) (𝓝 c)) (h₀ : c ≠ 0) :
    ¬ IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ s * h u) (Ioo 0 δ) := by
  intro hint
  have hp := norm_pos_iff.mpr h₀
  obtain ⟨b, hb, hbound⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (hc.norm.eventually (lt_mem_nhds (half_lt_self hp)))
  have hi := hint.mono_set (Ioo_subset_Ioo_right (min_le_right b δ))
  refine not_integrableOn_Ioo_of_rpow_le_mul (C := (‖c‖ / 2)⁻¹) hs (lt_min hb hδ) ?_ hi.norm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu.1, ← div_eq_inv_mul, le_div_iff₀ (half_pos hp)]
  exact mul_le_mul_of_nonneg_left (@hbound u ⟨hu.1, (lt_min_iff.mp hu.2).1⟩).le
    (Real.rpow_nonneg hu.1.le _)

end TauCeti
