/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MellinTransform

/-!
# Exponential damping of half-line integrals

Damping an integrand on a half-line `u ≥ a` by `exp (-u (sigma - 1))` leaves the integral of an
integrable function unchanged in the limit `sigma → 1⁺`: the damping factor is bounded on the
half-line uniformly in `sigma ∈ [1, 2]`, so dominated convergence applies.

This is the Abelian step of a Tauberian argument, where a Dirichlet series is tested on a vertical
line `Re s = sigma` inside its half-plane of convergence and the line is pushed to the boundary;
`TauCeti.LSeries.tsum_term_mul_fourier_sub_pole_eq_integral_boundary` uses it for the simple-pole
term of the Wiener--Ikehara identity.

Separately, increasing the damping rate from `σ` to `x ≥ σ` multiplies the integrand by
`e^{-(x-σ)t}`, which is at most `1` for `t ≥ 0` and at most `e^{-(x-σ)δ}` for `t ≥ δ`
(`TauCeti.exp_neg_sub_mul_le_of_le`). This preserves integrability for any measure carried by
`[0, ∞)`, and on `(δ, ∞)` it gains the factor `e^{-(x-σ)δ}`: this bounds the tail of a Laplace
integral.

## Main results

* `TauCeti.tendsto_setIntegral_exp_smul`: the damped integral converges to the undamped one as
  `sigma` decreases to `1`.
* `MeasureTheory.IntegrableOn.tendsto_setIntegral_Ioi_exp_neg_mul_smul`: on an open
  half-line the same limit holds for the damping rate decreasing to zero.
* `IntervalIntegrable.tendsto_intervalIntegral_exp_neg_mul_smul`: the same limit for the integral
  over a bounded interval.
* `TauCeti.integrable_exp_neg_mul_smul_of_le`: if `e^{-σt} G(t)` is integrable for a measure
  carried by `[0, ∞)`, so is the more strongly damped `e^{-xt} G(t)` for every `x ≥ σ`.
* `TauCeti.norm_setIntegral_Ioi_exp_neg_mul_smul_le`: on `(δ, ∞)` the extra damping
  `e^{-(x-σ)t}` is at most `e^{-(x-σ)δ}`, which bounds the tail of a Laplace integral.

* `TauCeti.integrableOn_exp_neg_mul_rpow_smul_of_isBigO`: local integrability and power growth
  at zero, together with stretched-exponential growth at infinity, give weighted integrability.
* `MeasureTheory.IntegrableOn.exp_neg_mul_rpow_smul_of_le`: increasing a stretched-exponential
  damping rate preserves integrability on `(0, ∞)`.

The stretched-exponential criteria are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMFMathlib/Analysis/Asymptotics/WatsonKernel.lean`
(`integrableOn_exp_neg_mul_rpow_mul_of_isBigO`, `IntegrableOn.exp_neg_mul_rpow_mul_of_le`).
-/

public section

namespace TauCeti

open Filter MeasureTheory Set Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {f : ℝ → E}
  {a : ℝ}

/-- As `sigma` decreases to `1`, the one-sided Laplace transform
`∫ u in Ici a, exp (-u (sigma - 1)) • f u` of a function integrable on the half-line `u ≥ a`
converges to its undamped integral. -/
theorem tendsto_setIntegral_exp_smul (hf : IntegrableOn f (Ici a) μ) :
    Tendsto (fun sigma : ℝ ↦ ∫ u in Ici a, Real.exp (-u * (sigma - 1)) • f u ∂μ)
      (𝓝[≥] 1) (𝓝 (∫ u in Ici a, f u ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ Real.exp (max 0 (-a)) * ‖f u‖)
    (.of_forall fun sigma ↦ (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.1) ?_
    (hf.norm.const_mul _) (.of_forall fun u ↦ ?_)
  · filter_upwards [Icc_mem_nhdsGE (by norm_num : (1 : ℝ) < 2)] with sigma ⟨h1, h2⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u (hu : a ≤ u)
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    gcongr
    rcases le_total 0 u with h | h <;> nlinarith [le_max_left 0 (-a), le_max_right 0 (-a)]
  · have hexp : Tendsto (fun sigma : ℝ ↦ Real.exp (-u * (sigma - 1))) (𝓝 1) (𝓝 1) :=
      (by fun_prop : Continuous fun sigma : ℝ ↦ Real.exp (-u * (sigma - 1))).tendsto' 1 1 (by simp)
    simpa using (hexp.mono_left nhdsWithin_le_nhds).smul_const (f u)

/-- For a function integrable on `(a, ∞)`, the damped integral with factor `exp (-ε * t)`
converges to the undamped integral as `ε` tends to zero from above. -/
theorem _root_.MeasureTheory.IntegrableOn.tendsto_setIntegral_Ioi_exp_neg_mul_smul
    (hf : IntegrableOn f (Ioi a) μ) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Ioi a, Real.exp (-ε * t) • f t ∂μ)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi a, f t ∂μ)) := by
  -- Apply the limit at rate `sigma - 1` to the measure restricted to the open half-line.
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hmap : Tendsto (fun ε : ℝ ↦ ε + 1) (𝓝[>] 0) (𝓝[≥] (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ)) |>.add_const 1).mono_left nhdsWithin_le_nhds)
      (hε.mono fun ε h ↦ by simpa using h.le)
  have hrestrict : (μ.restrict (Ioi a)).restrict (Ici a) = μ.restrict (Ioi a) := by
    rw [Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr Ioi_subset_Ici_self]
  have hf' : IntegrableOn f (Ici a) (μ.restrict (Ioi a)) := by
    rw [IntegrableOn, hrestrict]
    exact hf.integrable
  have hexp (ε t : ℝ) : -t * ((ε + 1) - 1) = -ε * t := by ring
  simpa only [Function.comp_def, hrestrict, hexp] using
    (tendsto_setIntegral_exp_smul hf').comp hmap

/-- **Abelian limit over a bounded interval.** If `f` is interval integrable between `a` and `b`
with respect to `μ`, then `∫ t in a..b, exp (-(x * t)) • f t ∂μ → ∫ t in a..b, f t ∂μ` as
`x → 0⁺`. -/
theorem _root_.IntervalIntegrable.tendsto_intervalIntegral_exp_neg_mul_smul {b : ℝ}
    (hf : IntervalIntegrable f μ a b) :
    Tendsto (fun x : ℝ ↦ ∫ t in a..b, Real.exp (-(x * t)) • f t ∂μ) (𝓝[>] 0)
      (𝓝 (∫ t in a..b, f t ∂μ)) := by
  have hIoc {c d : ℝ} (hcd : IntegrableOn f (Ioc c d) μ) :
      Tendsto (fun x : ℝ ↦ ∫ t in Ioc c d, Real.exp (-(x * t)) • f t ∂μ) (𝓝[>] 0)
        (𝓝 (∫ t in Ioc c d, f t ∂μ)) := by
    have hr : (μ.restrict (Iic d)).restrict (Ioi c) = μ.restrict (Ioc c d) := by
      rw [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Iic]
    have h : IntegrableOn f (Ioi c) (μ.restrict (Iic d)) := by rwa [IntegrableOn, hr]
    simpa only [hr, neg_mul] using h.tendsto_setIntegral_Ioi_exp_neg_mul_smul
  exact (hIoc hf.1).sub (hIoc hf.2)

/-- If `t ↦ e^{-σt} G(t)` is integrable for a measure `μ` carried by `[0, ∞)`, then so is
`t ↦ e^{-xt} G(t)` for every `x ≥ σ`. -/
theorem integrable_exp_neg_mul_smul_of_le {G : ℝ → E} {σ x : ℝ}
    (hint : Integrable (fun t => Real.exp (-σ * t) • G t) μ) (hμ : ∀ᵐ t ∂μ, 0 ≤ t)
    (hx : σ ≤ x) : Integrable (fun t => Real.exp (-x * t) • G t) μ := by
  have h := hint.bdd_smul 1 (φ := fun t => Real.exp (-(x - σ) * t))
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-(x - σ) * t)).aestronglyMeasurable
    (by
      filter_upwards [hμ] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using exp_neg_sub_mul_le_of_le hx ht)
  refine h.congr (.of_forall fun t => ?_)
  simp only [Pi.smul_apply', smul_smul, ← Real.exp_add]
  ring_nf

/-- The part of a Laplace integral beyond `δ`: if `t ↦ e^{-σt} G(t)` is integrable on `(δ, ∞)`
for a measure `μ` and `x ≥ σ`, then
`‖∫_δ^∞ e^{-xt} G(t) dμ(t)‖ ≤ e^{-(x-σ)δ} ∫_δ^∞ ‖e^{-σt} G(t)‖ dμ(t)`. -/
theorem norm_setIntegral_Ioi_exp_neg_mul_smul_le {G : ℝ → E} {σ x δ : ℝ}
    (hint : IntegrableOn (fun t => Real.exp (-σ * t) • G t) (Ioi δ) μ) (hx : σ ≤ x) :
    ‖∫ t in Ioi δ, Real.exp (-x * t) • G t ∂μ‖ ≤
      Real.exp (-(x - σ) * δ) * ∫ t in Ioi δ, ‖Real.exp (-σ * t) • G t‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : δ < t)
  have hsplit : Real.exp (-x * t) = Real.exp (-(x - σ) * t) * Real.exp (-σ * t) := by
    rw [← Real.exp_add]
    ring_nf
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, hsplit, mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_neg_sub_mul_le_of_le hx ht.le) (by positivity)

/-- A function `G` valued in a normed real vector space and locally integrable on `(0, ∞)`,
with `G(t) = O(t^{s-1})` as `t → 0+` for some
`s > 0` and `G(t) = O(e^{b t^κ})` as `t → +∞` with `κ > 0`, is integrable on `(0, ∞)` against
`e^{-c t^κ}` for every `c > b`. -/
theorem integrableOn_exp_neg_mul_rpow_smul_of_isBigO {G : ℝ → E} {κ b c s : ℝ}
    (hκ : 0 < κ) (hbc : b < c) (hs : 0 < s) (hGi : LocallyIntegrableOn G (Ioi 0))
    (hG0 : G =O[𝓝[>] 0] fun t => t ^ (s - 1))
    (hGtop : G =O[atTop] fun t => Real.exp (b * t ^ κ)) :
    IntegrableOn (fun t => Real.exp (-c * t ^ κ) • G t) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-c * t ^ κ)) (Ioi 0) := fun t _ =>
    (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const t κ (Or.inr hκ.le)))).continuousWithinAt
  have hloc := hGi.norm.continuousOn_mul hcont isOpen_Ioi.isLocallyClosed
  -- at `+∞` the product is `O(e^{-(c-b) t^κ}) = O(t^{-2})`
  have htop : (fun t : ℝ => Real.exp (-c * t ^ κ) * ‖G t‖) =O[atTop] fun t : ℝ => t ^ (-2 : ℝ) := by
    have h := (isBigO_refl (fun t : ℝ => Real.exp (-c * t ^ κ)) atTop).mul hGtop.norm_left
    have he : (fun t : ℝ => Real.exp (-c * t ^ κ) * Real.exp (b * t ^ κ)) =
        fun t => Real.exp (-(c - b) * t ^ κ) := by
      ext t
      rw [← Real.exp_add]
      ring_nf
    rw [he] at h
    exact h.trans (isLittleO_exp_neg_mul_rpow_rpow_atTop (sub_pos.2 hbc) hκ (-2)).isBigO
  -- at `0+` the factor `e^{-c t^κ}` tends to `1`
  have hzero : (fun t : ℝ => Real.exp (-c * t ^ κ) * ‖G t‖) =O[𝓝[>] 0]
      fun t : ℝ => t ^ (s - 1) := by
    have he : Tendsto (fun t : ℝ => Real.exp (-c * t ^ κ)) (𝓝[>] 0) (𝓝 1) := by
      have hpow := tendsto_rpow_nhdsGT_zero hκ
      simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp (hpow.const_mul (-c))
    simpa only [one_mul] using (isBigO_const_of_tendsto he one_ne_zero).mul hG0.norm_left
  have hint : IntegrableOn (fun t => Real.exp (-c * t ^ κ) * ‖G t‖) (Ioi 0) := by
    simpa only [sub_self, Real.rpow_zero, one_mul] using
      mellin_convergent_of_isBigO_scalar (s := 1) (a := 2) (b := 1 - s) hloc htop
        (by norm_num) (by simpa using hzero) (by linarith)
  exact (integrable_norm_iff
    ((by fun_prop : Measurable fun t : ℝ => Real.exp (-c * t ^ κ)).aestronglyMeasurable.smul
      hGi.aestronglyMeasurable)).1 (by
        simpa only [IntegrableOn, Pi.smul_apply', norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le] using hint)

/-- For a function valued in a normed real vector space, integrability against a stretched
exponential `e^{-c t^κ}` on `(0, ∞)` passes to every larger rate `z ≥ c`. -/
theorem _root_.MeasureTheory.IntegrableOn.exp_neg_mul_rpow_smul_of_le {g : ℝ → E} {κ c z : ℝ}
    (hint : IntegrableOn (fun t => Real.exp (-c * t ^ κ) • g t) (Ioi 0)) (hcz : c ≤ z) :
    IntegrableOn (fun t => Real.exp (-z * t ^ κ) • g t) (Ioi 0) := by
  have h := hint.bdd_smul 1
    (φ := fun t => Real.exp (-(z - c) * t ^ κ))
    (by fun_prop : Measurable fun t : ℝ => Real.exp (-(z - c) * t ^ κ)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using exp_neg_sub_mul_le_of_le hcz (Real.rpow_nonneg ht.le κ))
  refine h.congr (.of_forall fun t => ?_)
  simp only [Pi.smul_apply', smul_smul, ← Real.exp_add]
  ring_nf

end TauCeti
