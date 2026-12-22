/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Exp.Damped
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The remainder bound of Watson's lemma

If `G : ℝ → E`, with values in a real normed space, is `O(t^{s-1})` as `t → 0+`, then its
Laplace integral `∫₀^∞ e^{-xt} G(t) dt` is `O(x^{-s})` as `x → +∞`, and for `G` with values in a
complex normed space, `∫₀^∞ e^{-zt} G(t) dt` is `O((re z)^{-s})` as `re z → +∞`. One splits
the integral at a small `δ`: near `0` the bound on `G` gives `O(x^{-s})` through the Gamma
integral, and beyond `δ` the factor `e^{-xt}` contributes `O(e^{-δx})`, which is smaller than
every power of `x`. This is the estimate behind Watson's lemma,
`Asymptotics.hasAsymptoticExpansion_laplace` and `Asymptotics.hasAsymptoticExpansion_laplace_sector`
of `TauCeti.Analysis.LaplaceTransform.Watson.Basic`; it is kept apart from that file so that the
real estimate does not need the complex expansion, and apart from
`TauCeti.MeasureTheory.Integral.RpowLaplace` so that its importers do not need
`TauCeti.MeasureTheory.Integral.Exp.Damped`.

## Main results

* `TauCeti.isBigO_integral_exp_neg_mul_smul`: Watson's remainder bound. If `G(t) = O(t^{s-1})`
  as `t → 0+`, then `∫₀^∞ e^{-xt} G(t) dt = O(x^{-s})` as `x → +∞`. Near `0` it uses
  `TauCeti.norm_setIntegral_Ioc_exp_neg_mul_smul_le` of
  `TauCeti.MeasureTheory.Integral.RpowLaplace`, and beyond a small `δ` the tail bound
  `TauCeti.norm_setIntegral_Ioi_exp_neg_mul_smul_le` of
  `TauCeti.MeasureTheory.Integral.Exp.Damped`, which is `O(e^{-δx})`.
* `TauCeti.isBigO_integral_exp_neg_mul_rpow_smul`: the stretched-exponential version,
  `∫₀^∞ e^{-z t^κ} G(t) dt = O(z^{-s/κ})` for `κ ≥ 0`, by the substitution `u = t^κ`.
* `TauCeti.isBigO_integral_cexp_neg_mul_smul`: the same bound at a complex rate. If
  `G(t) = O(t^{s-1})` as `t → 0+`, then `∫₀^∞ e^{-zt} G(t) dt = O((re z)^{-s})` along every filter
  on `ℂ` along which `re z → +∞`, such as `z → ∞` in a closed sector `|arg z| ≤ θ < π/2`. The
  norm of the integral is at most the real Laplace integral of `‖G‖` at `re z`.

The proofs are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
files `DLMFMathlib/Analysis/Asymptotics/Watson.lean` and
`DLMFMathlib/Analysis/Asymptotics/WatsonKernel.lean`
(`isBigO_integral_exp_neg_mul_rpow_mul` for the stretched-exponential estimate).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set Asymptotics Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `isBigO_integral_exp_neg_mul_smul` when `t ↦ e^{-σt} G(t)` is integrable on `(0, ∞)`. -/
private theorem isBigO_integral_exp_neg_mul_smul_of_integrableOn {G : ℝ → E} {s σ : ℝ}
    (hint : IntegrableOn (fun t => Real.exp (-σ * t) • G t) (Ioi 0))
    (hG : G =O[𝓝[>] 0] fun t => t ^ (s - 1)) :
    (fun x : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) • G t) =O[atTop] fun x => x ^ (-s) := by
  set A := ∫ t in Ioi (0 : ℝ), ‖Real.exp (-σ * t) • G t‖
  rcases le_or_gt s 0 with hs | hs
  · -- for `s ≤ 0` the integral is at most `A ≤ A x^{-s}`
    refine IsBigO.of_bound A ?_
    filter_upwards [eventually_ge_atTop σ, eventually_ge_atTop 1] with x hxσ hx1
    have h := norm_setIntegral_Ioi_exp_neg_mul_smul_le hint hxσ
    rw [mul_zero, Real.exp_zero, one_mul] at h
    refine h.trans (le_mul_of_one_le_right (integral_nonneg fun _ => norm_nonneg _) ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.one_le_rpow hx1 (neg_nonneg.mpr hs)
  -- the bound `‖G t‖ ≤ K t^{s-1}` on `(0, δ]`
  obtain ⟨K, hK0, hK⟩ := hG.exists_pos
  obtain ⟨δ, hδ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hK.bound
  have hδ0 : 0 < δ := hδ0
  have hGb (t : ℝ) (ht : t ∈ Ioc 0 δ) : ‖G t‖ ≤ K * t ^ (s - 1) := by
    simpa [abs_of_nonneg (Real.rpow_nonneg ht.1.le _)] using hδ ht
  have hAle : ∫ t in Ioi δ, ‖Real.exp (-σ * t) • G t‖ ≤ A :=
    setIntegral_mono_set hint.norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall (Ioi_subset_Ioi hδ0.le))
  -- `e^{-δx}` is eventually smaller than `x^{-s}`
  have hexp : ∀ᶠ x in atTop, Real.exp (-δ * x) ≤ x ^ (-s) := by
    filter_upwards [(isLittleO_exp_neg_mul_rpow_atTop hδ0 (-s)).bound one_pos,
      eventually_gt_atTop 0] with x hx hx0
    rwa [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  refine IsBigO.of_bound (K * Real.Gamma s + Real.exp (σ * δ) * A) ?_
  filter_upwards [hexp, eventually_ge_atTop σ, eventually_gt_atTop 0] with x hxe hxσ hx0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), add_mul]
  have hI : IntegrableOn (fun t => Real.exp (-x * t) • G t) (Ioi 0) :=
    integrable_exp_neg_mul_smul_of_le hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => le_of_lt ht) hxσ
  rw [← intervalIntegral.integral_interval_add_Ioi hI (hI.mono_set (Ioi_subset_Ioi hδ0.le)),
    intervalIntegral.integral_of_le hδ0.le]
  refine (norm_add_le _ _).trans
    (add_le_add (norm_setIntegral_Ioc_exp_neg_mul_smul_le hs hx0 hK0.le hGb) ?_)
  -- the tail: `e^{-(x-σ)δ} = e^{σδ} e^{-δx}`
  refine (norm_setIntegral_Ioi_exp_neg_mul_smul_le
    (hint.mono_set (Ioi_subset_Ioi hδ0.le)) hxσ).trans ?_
  have hsplit : -(x - σ) * δ = σ * δ + -δ * x := by ring
  rw [hsplit, Real.exp_add, mul_right_comm]
  gcongr

/-- **Watson's remainder bound.** If `G(t) = O(t^{s-1})` as `t → 0+`, then
`∫₀^∞ e^{-xt} G(t) dt = O(x^{-s})` as `x → +∞`. If `t ↦ e^{-xt} G(t)` is integrable on `(0, ∞)`
for no `x`, every integral is `0` and the bound holds trivially. -/
theorem isBigO_integral_exp_neg_mul_smul {G : ℝ → E} {s : ℝ}
    (hG : G =O[𝓝[>] 0] fun t => t ^ (s - 1)) :
    (fun x : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) • G t) =O[atTop] fun x => x ^ (-s) := by
  by_cases hex : ∃ σ, IntegrableOn (fun t => Real.exp (-σ * t) • G t) (Ioi 0)
  · obtain ⟨σ, hint⟩ := hex
    exact isBigO_integral_exp_neg_mul_smul_of_integrableOn hint hG
  · simp only [not_exists] at hex
    have h0 : (fun x : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) • G t) = 0 :=
      funext fun x => integral_undef (hex x)
    rw [h0]
    exact isBigO_zero _ _

/-- **Watson's remainder bound for stretched exponentials.** If `G(t) = O(t^{s-1})` as `t → 0+`
and `κ ≥ 0`, then `∫₀^∞ e^{-z t^κ} G(t) dt = O(z^{-s/κ})` as `z → +∞`. For `κ > 0` the
substitution `u = t^κ` reduces it to `TauCeti.isBigO_integral_exp_neg_mul_smul`; for `κ = 0`,
where `s / κ = 0`, the integral is `e^{-z} ∫₀^∞ G`, which is bounded. -/
theorem isBigO_integral_exp_neg_mul_rpow_smul {G : ℝ → E} {κ s : ℝ} (hκ : 0 ≤ κ)
    (hG : G =O[𝓝[>] 0] fun t => t ^ (s - 1)) :
    (fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-z * t ^ κ) • G t) =O[atTop]
      fun z => z ^ (-(s / κ)) := by
  rcases hκ.eq_or_lt with rfl | hκ
  · simp only [Real.rpow_zero, mul_one, div_zero, neg_zero, integral_smul]
    refine IsBigO.of_bound ‖∫ t in Ioi (0 : ℝ), G t‖ ?_
    filter_upwards [eventually_ge_atTop 0] with z hz
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
  have hp : 0 < κ⁻¹ := inv_pos.2 hκ
  -- the substitution `t = u^{1/κ}`, with its Jacobian
  have hsub (z : ℝ) : ∫ t in Ioi (0 : ℝ), Real.exp (-z * t ^ κ) • G t =
      ∫ u in Ioi (0 : ℝ), Real.exp (-z * u) • ((κ⁻¹ * u ^ (κ⁻¹ - 1)) • G (u ^ κ⁻¹)) := by
    rw [← integral_comp_rpow_Ioi_of_pos hp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [← Real.rpow_mul (le_of_lt hu), inv_mul_cancel₀ hκ.ne', Real.rpow_one, smul_comm]
  -- the transformed function is `O(u^{s/κ - 1})` as `u → 0+`
  have hmaps : Tendsto (fun u : ℝ => u ^ κ⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu =>
      Real.rpow_pos_of_pos hu _⟩
    exact tendsto_rpow_nhdsGT_zero hp
  have hJ : (fun u : ℝ => (κ⁻¹ * u ^ (κ⁻¹ - 1)) • G (u ^ κ⁻¹)) =O[𝓝[>] 0]
      fun u => u ^ (s / κ - 1) := by
    refine IsBigO.of_const_mul_right (c := κ⁻¹) <|
      ((isBigO_refl (fun u : ℝ => κ⁻¹ * u ^ (κ⁻¹ - 1)) _).smul (hG.comp_tendsto hmaps)).congr'
        EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [Function.comp_apply, smul_eq_mul, ← Real.rpow_mul hu.le, mul_assoc, ← Real.rpow_add hu]
    ring_nf
  simpa only [hsub] using isBigO_integral_exp_neg_mul_smul hJ

/-- **Watson's remainder bound at a complex rate.** If `G(t) = O(t^{s-1})` as `t → 0+`, then
`∫₀^∞ e^{-zt} G(t) dt = O((re z)^{-s})` along every filter `l` on `ℂ` along which `re z → +∞`.
The integral is at most the real Laplace integral of `‖G‖` at `re z`, which
`isBigO_integral_exp_neg_mul_smul` bounds. -/
theorem isBigO_integral_cexp_neg_mul_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : ℝ → F} {s : ℝ} {l : Filter ℂ} (hl : Tendsto Complex.re l atTop)
    (hG : G =O[𝓝[>] 0] fun t => t ^ (s - 1)) :
    (fun z : ℂ => ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) • G t) =O[l]
      fun z => z.re ^ (-s) := by
  -- the real Laplace integral of `‖G‖`, which dominates the norm of the complex one
  have hH := (isBigO_integral_exp_neg_mul_smul hG.norm_left).comp_tendsto hl
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)) hH
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm (t : ℝ) : ‖Complex.exp (-(z * t)) • G t‖ = Real.exp (-z.re * t) • ‖G t‖ := by
    rw [norm_smul, Complex.norm_exp, smul_eq_mul]
    simp
  simp only [hnorm, Function.comp_apply, one_mul]
  exact le_abs_self _

end TauCeti
