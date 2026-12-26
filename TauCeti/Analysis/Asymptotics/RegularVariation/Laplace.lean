/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Laplace integrals of regularly varying functions

Let `U` be measurable, regularly varying at `∞` with index `ρ > -1`, and integrable on every
interval `(0, x]`. Then the Laplace integral of `U` at a small parameter `1 / x` is asymptotic to
`Γ(ρ + 1) x U(x)`:
`(∫₀^∞ U(v) e^{-v/x} dv) / (x U(x)) → Γ(ρ + 1)` as `x → ∞`.
This is the Abelian half of Karamata's Tauberian theorem for a measure with a regularly varying
density; for `U = x ↦ P(X > x)` it gives the behaviour `1 - E e^{-sX} ∼ Γ(1 - α) P(X > 1/s)`
of the Laplace transform of a law with a tail regularly varying of index `-α`, `0 ≤ α < 1`.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_integral_mul_exp_neg_div_div_mul`: the asymptotic above.

## Implementation notes

After the substitution `v = x u`, the part of the integral over `(x₀, ∞)` becomes
`x U(x) ∫_{x₀/x}^∞ (U(x u) / U(x)) e^{-u} du`. On that range Potter's bound dominates the
integrand by `2 (u^{(3ρ + 1)/2} + u^{(ρ - 1)/2}) e^{-u}`, which is integrable because both
exponents exceed `-1`, so dominated convergence gives the limit `∫₀^∞ u^ρ e^{-u} du = Γ(ρ + 1)`.
The remaining part over `(0, x₀]` is bounded by `∫₀^{x₀} |U|`, and `x U(x) → ∞` since
`x ↦ x U(x)` is regularly varying with the positive index `ρ + 1`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §1.7.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, volume II,
  second edition, Wiley, 1971, §XIII.5.
-/

public section

open Filter Set MeasureTheory Topology Real

namespace TauCeti

variable {ρ : ℝ} {U : ℝ → ℝ}

/-- The integrable function `2 (u^{(3ρ + 1)/2} + u^{(ρ - 1)/2}) e^{-u}` on `(0, ∞)`, extended by
zero, which dominates the rescaled integrands. -/
private noncomputable def potterBound (ρ : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator fun u ↦ 2 * (exp (-u) * u ^ (ρ + (ρ + 1) / 2) +
    exp (-u) * u ^ (ρ - (ρ + 1) / 2))

/-- Both exponents of `potterBound ρ` exceed `-1`, so it is integrable. -/
private theorem integrable_potterBound (hρ : -1 < ρ) : Integrable (potterBound ρ) := by
  have hint (c : ℝ) (hc : -1 < c) : IntegrableOn (fun u ↦ exp (-u) * u ^ c) (Ioi 0) := by
    simpa using GammaIntegral_convergent (s := c + 1) (by linarith)
  rw [potterBound, integrable_indicator_iff measurableSet_Ioi]
  exact ((hint _ (by linarith)).add (hint _ (by linarith))).const_mul 2

/-- On `(x₀ / x, ∞)`, Potter's bound with threshold `x₀` dominates `U (x * u) / U x * e^{-u}`
by `potterBound ρ`, as soon as `x ≥ x₀`. -/
private theorem norm_indicator_le_potterBound {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (hpos : ∀ y ≥ x₀, 0 < U y)
    (hpot : ∀ y z, x₀ ≤ y → x₀ ≤ z →
      U z / U y ≤ 2 * max ((z / y) ^ (ρ + (ρ + 1) / 2)) ((z / y) ^ (ρ - (ρ + 1) / 2)))
    (u : ℝ) :
    ‖(Ioi (x₀ / x)).indicator (fun u ↦ U (x * u) / U x * exp (-u)) u‖ ≤ potterBound ρ u := by
  have hx0 : 0 < x := hx₀.trans_le hx
  by_cases hu : u ∈ Ioi (x₀ / x)
  · have hu0 : 0 < u := (div_pos hx₀ hx0).trans hu
    have hxu : x₀ ≤ x * u := by
      have := (div_lt_iff₀ hx0).1 hu
      linarith
    have hq := hpot x (x * u) hx hxu
    rw [mul_div_cancel_left₀ u hx0.ne'] at hq
    rw [indicator_of_mem hu, potterBound, indicator_of_mem (show u ∈ Ioi 0 from hu0),
      Real.norm_of_nonneg (mul_nonneg (div_pos (hpos _ hxu) (hpos _ hx)).le (exp_pos _).le)]
    have hmax := max_le_add_of_nonneg (rpow_nonneg hu0.le (ρ + (ρ + 1) / 2))
      (rpow_nonneg hu0.le (ρ - (ρ + 1) / 2))
    calc U (x * u) / U x * exp (-u)
        ≤ 2 * max (u ^ (ρ + (ρ + 1) / 2)) (u ^ (ρ - (ρ + 1) / 2)) * exp (-u) := by gcongr
      _ ≤ 2 * (u ^ (ρ + (ρ + 1) / 2) + u ^ (ρ - (ρ + 1) / 2)) * exp (-u) := by gcongr
      _ = _ := by ring
  · rw [indicator_of_notMem hu, norm_zero, potterBound]
    exact indicator_nonneg (fun u (hu : 0 < u) ↦ by positivity) u

/-- Dominated convergence for the rescaled integrals over `(x₀ / x, ∞)`. -/
private theorem tendsto_integral_Ioi_div_mul_exp (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    (hρ : -1 < ρ) {x₀ : ℝ} (hx₀ : 0 < x₀) (hpos : ∀ y ≥ x₀, 0 < U y)
    (hpot : ∀ y z, x₀ ≤ y → x₀ ≤ z →
      U z / U y ≤ 2 * max ((z / y) ^ (ρ + (ρ + 1) / 2)) ((z / y) ^ (ρ - (ρ + 1) / 2))) :
    Tendsto (fun x ↦ ∫ u in Ioi (x₀ / x), U (x * u) / U x * exp (-u)) atTop
      (𝓝 (Gamma (ρ + 1))) := by
  have key : Tendsto
      (fun x ↦ ∫ u, (Ioi (x₀ / x)).indicator (fun u ↦ U (x * u) / U x * exp (-u)) u) atTop
      (𝓝 (∫ u, (Ioi 0).indicator (fun u ↦ exp (-u) * u ^ ρ) u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (potterBound ρ)
      (.of_forall fun x ↦ ?_) ?_ (integrable_potterBound hρ) (.of_forall fun u ↦ ?_)
    · exact ((((hU.comp (measurable_const_mul x)).div_const _).mul
        measurable_neg.exp).indicator measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop x₀] with x hx
      exact .of_forall (norm_indicator_le_potterBound hx₀ hx hpos hpot)
    · by_cases hu : 0 < u
      · rw [indicator_of_mem (show u ∈ Ioi 0 from hu), mul_comm]
        have hev : ∀ᶠ x in atTop, x₀ / x < u :=
          (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hu)
        refine ((h.tendsto_div u hu).mul_const _).congr' ?_
        filter_upwards [hev] with x hx
        rw [indicator_of_mem (show u ∈ Ioi (x₀ / x) from hx)]
      · rw [indicator_of_notMem (show u ∉ Ioi 0 from hu)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [indicator_of_notMem]
        exact not_lt.2 ((not_lt.1 hu).trans (div_pos hx₀ hx).le)
  have hG : Gamma (ρ + 1) = ∫ u in Ioi 0, exp (-u) * u ^ ρ := by
    rw [Gamma_eq_integral (by linarith), add_sub_cancel_right]
  simp_rw [integral_indicator measurableSet_Ioi] at key
  rwa [← hG] at key

/-- On `(0, ∞)`, the factor `e^{-v/x}` does not increase the norm, for `x > 0`. -/
private theorem norm_mul_exp_neg_div_le {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    ‖U v * exp (-(v / x))‖ ≤ ‖U v‖ := by
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (exp_le_one_iff.2 (neg_nonpos.2 (div_pos hv hx).le))

/-- **The Abelian theorem for Laplace integrals of regularly varying functions.** If `U` is
measurable, regularly varying with index `ρ > -1` and integrable on every `(0, x]`, then
`(∫₀^∞ U(v) e^{-v/x} dv) / (x U(x)) → Γ(ρ + 1)` as `x → ∞`. -/
theorem IsRegularlyVarying.tendsto_integral_mul_exp_neg_div_div_mul (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) (hint : ∀ x, IntegrableOn U (Ioc 0 x)) (hρ : -1 < ρ) :
    Tendsto (fun x ↦ (∫ v in Ioi 0, U v * exp (-(v / x))) / (x * U x)) atTop
      (𝓝 (Gamma (ρ + 1))) := by
  obtain ⟨x₀, hx₀, hpos, hpot⟩ :=
    h.potter_bound hU (ε := (ρ + 1) / 2) (by linarith) one_lt_two
  -- `x ↦ x U(x)` is regularly varying with index `ρ + 1 > 0`, so it tends to `∞`.
  have hxU : Tendsto (fun x ↦ x * U x) atTop atTop :=
    (((isRegularlyVarying_rpow 1).mul h).congr (.of_forall fun x ↦ by simp)).tendsto_atTop
      (measurable_id.mul hU) (by linarith)
  -- The part of the integral over `(0, x₀]` is bounded, hence negligible.
  have hnear : Tendsto (fun x ↦ (∫ v in Ioc 0 x₀, U v * exp (-(v / x))) / (x * U x)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := ∫ v in Ioc 0 x₀, ‖U v‖)).div_atTop hxU)
    filter_upwards [eventually_gt_atTop 0, hxU.eventually_gt_atTop 0] with x hx hxUx
    rw [norm_div, Real.norm_of_nonneg hxUx.le]
    gcongr
    exact norm_integral_le_of_norm_le (hint x₀).norm
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ norm_mul_exp_neg_div_le hx hv.1)
  have hsum := hnear.add (tendsto_integral_Ioi_div_mul_exp h hU hρ hx₀ hpos hpot)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hx0 : 0 < x := hx₀.trans_le hx
  have hUx : 0 < U x := hpos x hx
  -- The substitution `v = x u` on `(x₀, ∞)`.
  have hsub (g : ℝ → ℝ) : ∫ v in Ioi x₀, g v = x * ∫ u in Ioi (x₀ / x), g (x * u) := by
    rw [integral_comp_mul_left_Ioi g _ hx0, mul_div_cancel₀ _ hx0.ne', smul_eq_mul,
      mul_inv_cancel_left₀ hx0.ne']
  have hcomp (u : ℝ) : U (x * u) * exp (-(x * u / x)) = U x * (U (x * u) / U x * exp (-u)) := by
    rw [mul_div_cancel_left₀ u hx0.ne']
    field_simp
  have hfar : IntegrableOn (fun v ↦ U v * exp (-(v / x))) (Ioi x₀) := by
    have hJ : Integrable ((Ioi (x₀ / x)).indicator fun u ↦ U (x * u) / U x * exp (-u)) :=
      (integrable_potterBound hρ).mono' (((((hU.comp (measurable_const_mul x)).div_const _).mul
        measurable_neg.exp).indicator measurableSet_Ioi).aestronglyMeasurable)
        (.of_forall (norm_indicator_le_potterBound hx₀ hx hpos hpot))
    rw [integrable_indicator_iff measurableSet_Ioi] at hJ
    have := (integrableOn_Ioi_comp_mul_left_iff (fun v ↦ U v * exp (-(v / x))) (x₀ / x) hx0).1
      (IntegrableOn.congr_fun (hJ.const_mul (U x)) (fun u _ ↦ (hcomp u).symm) measurableSet_Ioi)
    rwa [mul_div_cancel₀ _ hx0.ne'] at this
  have hclose : IntegrableOn (fun v ↦ U v * exp (-(v / x))) (Ioc 0 x₀) :=
    (hint x₀).norm.mono' ((hU.mul (measurable_id.div_const x).neg.exp).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ norm_mul_exp_neg_div_le hx0 hv.1)
  rw [← Ioc_union_Ioi_eq_Ioi hx₀.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hclose hfar, hsub, add_div]
  simp_rw [hcomp]
  rw [integral_const_mul, mul_div_mul_comm, div_self hx0.ne', one_mul, mul_div_cancel_left₀ _
    hUx.ne']

end TauCeti
