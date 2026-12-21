/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Integrability.Cpow
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The Abelian estimate for Beta-type integrals

Let `μ` be a complex exponent with `Re μ > -1`, and let `g : ℝ → ℂ` be integrable on `(0, 1)` with
a limit `L` as `x → 1-`. For real `σ ≥ 0` the integral

`I(σ) = ∫₀¹ x^σ (1 - x)^μ g(x) dx`

exists, and as `σ → +∞` the weight `x^σ` concentrates at `x = 1`:

`σ^(μ+1) I(σ) → Γ(μ + 1) L`,

so `I(σ) ∼ Γ(μ + 1) L σ^(-(μ+1))` when `L ≠ 0`. At `g = 1` this is the asymptotics
`σ^(μ+1) B(σ + 1, μ + 1) → Γ(μ + 1)` of Euler's Beta function. All powers are principal powers of
nonnegative real bases.

Estimates of this kind identify the growth of a Mellin-type integral `∫₀¹ x^σ f(x) dx` from the
behaviour of `f` at the endpoint `1`, as in the evaluation of Barnes' integral of
`x^σ (1 - x²)^(μ/2)` times the Ferrers function of the first kind of order `-μ` over `(0, 1)`
(DLMF 14.17.5), where both sides of the identity are compared through their growth as `σ → +∞`.

The proof splits `g` at a point `c < 1` beyond which `g` is bounded. The part of `g` on `(0, c]` is
weighted by `x^σ ≤ c^σ`, which decays exponentially. For the bounded part, the substitution
`x = 1 - u/σ` turns `σ^(μ+1) I(σ)` into `∫₀^σ (1 - u/σ)^σ u^μ g(1 - u/σ) du`, which tends to
`∫₀^∞ e^(-u) u^μ L du = Γ(μ + 1) L` by dominated convergence, with the Gamma integrand as the
dominating function; this is the argument of Mathlib's
`Complex.approx_Gamma_integral_tendsto_Gamma_integral`, with a real parameter `σ` and a weight `g`.

## Main results

* `TauCeti.intervalIntegrable_cpow_mul_one_sub_cpow_mul`: for `σ ≥ 0` and `Re μ > -1`, the
  integrand `x^σ (1 - x)^μ g(x)` is integrable on `[0, 1]` when `g` is integrable on `(0, 1)` and
  bounded near `1`.
* `TauCeti.intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul`: for
  `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, the integrand `x^(γ-1) (1 - x)^(δ-1) (a - x)^e g(x)` is
  integrable on `[0, 1]` when `g` is continuous on `[0, 1]`.
* `TauCeti.tendsto_cpow_mul_integral_cpow_mul_one_sub_cpow_mul`: the Abelian estimate
  `σ^(μ+1) I(σ) → Γ(μ + 1) L` as `σ → +∞`.
* `TauCeti.isEquivalent_integral_cpow_mul_one_sub_cpow_mul`: `I(σ) ∼ Γ(μ + 1) L σ^(-(μ+1))` for
  `L ≠ 0`.

## References

* DLMF 14.17.5, <https://dlmf.nist.gov/14.17>.
-/

public section

open Filter MeasureTheory Set Topology Asymptotics

namespace TauCeti

/-- **Integrability of the Beta-type integrand.** For `σ ≥ 0` and `Re μ > -1`, if `g` is
integrable on `(0, 1)` and bounded near `1` from the left, then `x^σ (1 - x)^μ g(x)` is integrable
on `[0, 1]`. -/
theorem intervalIntegrable_cpow_mul_one_sub_cpow_mul {g : ℝ → ℂ} {σ : ℝ} {μ : ℂ}
    (hσ : 0 ≤ σ) (hμ : -1 < μ.re) (hg : IntegrableOn g (Ioo 0 1))
    (hg₁ : IsBoundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ)) fun x => ‖g x‖) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g x) volume 0 1 := by
  obtain ⟨M, hM⟩ := hg₁
  obtain ⟨b, hb₁, hbM⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (eventually_map.1 hM)
  set c := max b (1 / 2)
  have hc₀ : 0 < c := lt_max_of_lt_right (by norm_num)
  have hc₁ : c < 1 := max_lt hb₁ (by norm_num)
  have hmeas : Measurable fun x : ℝ => (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ := by fun_prop
  -- On `(0, c]` the factor `x^σ (1 - x)^μ` is bounded and `g` is integrable.
  have h₁ : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g x)
      (Ioc 0 c) := by
    refine (hg.mono_set (Ioc_subset_Ioo_right hc₁)).bdd_mul (c := 1 * max 1 ((1 - c) ^ μ.re))
      hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_mul (Complex.norm_ofReal_cpow_ofReal_le hx.1.le (hx.2.trans hc₁.le) hσ
      |>.trans_eq (Real.one_rpow σ)) (Complex.norm_one_sub_ofReal_cpow_le_max μ hx.1.le hx.2 hc₁)
      (norm_nonneg _) zero_le_one
  -- On `(c, 1)` the factor `x^σ g(x)` is bounded and `(1 - x)^μ` is integrable.
  have hpow : IntegrableOn (fun x : ℝ => (1 - (x : ℂ)) ^ μ) (Ioo c 1) :=
    (intervalIntegrable_one_sub_ofReal_cpow hμ c).1.mono_set Ioo_subset_Ioc_self
  have h₂ : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g x)
      (Ioo c 1) := by
    refine (hpow.bdd_mul (c := 1 * M) ((by fun_prop : Measurable fun x : ℝ =>
        (x : ℂ) ^ (σ : ℂ)).aestronglyMeasurable.mul
        (hg.mono_set (Ioo_subset_Ioo_left hc₀.le)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (Complex.norm_ofReal_cpow_ofReal_le (hc₀.trans hx.1).le hx.2.le hσ |>.trans_eq
      (Real.one_rpow σ)) (hbM ⟨(le_max_left b _).trans_lt hx.1, hx.2⟩) (norm_nonneg _)
      zero_le_one
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 <|
    (h₁.union h₂).mono_set fun x hx => ?_
  rcases le_or_gt x c with hxc | hxc
  · exact Or.inl ⟨hx.1, hxc⟩
  · exact Or.inr ⟨hxc, hx.2⟩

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

/-- The substitution `x = 1 - u/σ` in an integral over `[0, 1]`, written as an integral over
`(0, ∞)`. -/
private lemma cpow_mul_integral_eq_integral_indicator (h : ℝ → ℂ) {σ : ℝ} (hσ : 0 < σ) (μ : ℂ) :
    (σ : ℂ) ^ (μ + 1) * ∫ x in (0 : ℝ)..1, h x =
      ∫ u in Ioi (0 : ℝ), (Ioo 0 σ).indicator (fun u => (σ : ℂ) ^ μ * h (1 - σ⁻¹ * u)) u := by
  have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  have hsub : ∫ x in (0 : ℝ)..1, h x = (σ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..σ, h (1 - σ⁻¹ * u) := by
    rw [intervalIntegral.integral_comp_mul_left (fun y => h (1 - y)) (inv_ne_zero hσ.ne'),
      intervalIntegral.integral_comp_sub_left h 1]
    simp [hσ.ne', hσ']
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hσ.le,
    intervalIntegral.integral_const_mul, hsub, Complex.cpow_add _ _ hσ', Complex.cpow_one]
  field_simp

/-- The integrand after the substitution `x = 1 - u/σ`: for `u ≤ σ`,
`σ^μ h(1 - u/σ) = (1 - u/σ)^σ u^μ g(1 - u/σ)` with `h(x) = x^σ (1 - x)^μ g(x)`. -/
private lemma cpow_mul_integrand_comp_eq {g : ℝ → ℂ} {σ u : ℝ} (μ : ℂ) (hσ : 0 < σ)
    (hu : u ≤ σ) :
    (σ : ℂ) ^ μ * (((1 - σ⁻¹ * u : ℝ) : ℂ) ^ (σ : ℂ) * (1 - ((1 - σ⁻¹ * u : ℝ) : ℂ)) ^ μ *
      g (1 - σ⁻¹ * u)) = (((1 - σ⁻¹ * u) ^ σ : ℝ) : ℂ) * (u : ℂ) ^ μ * g (1 - σ⁻¹ * u) := by
  have h0 : 0 ≤ 1 - σ⁻¹ * u := by
    rw [sub_nonneg, inv_mul_le_iff₀ hσ, mul_one]
    exact hu
  have hu' : (1 : ℂ) - ((1 - σ⁻¹ * u : ℝ) : ℂ) = ((σ⁻¹ * u : ℝ) : ℂ) := by push_cast; ring
  rw [hu', Complex.ofReal_cpow h0, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (inv_nonneg.2 hσ.le), Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hσ.le]; exact Real.pi_ne_zero.symm)]
  field_simp [Complex.cpow_ne_zero_iff_of_exponent_ne_zero, Complex.ofReal_ne_zero.2 hσ.ne']

/-- The integrand after the substitution `x = 1 - u/σ` is dominated by `M e^(-u) u^(Re μ)`, the
Gamma integrand, when `‖g‖ ≤ M` on `(0, 1)`. -/
private lemma norm_indicator_integrand_comp_le {g : ℝ → ℂ} {μ : ℂ} {M σ u : ℝ}
    (hM : ∀ x ∈ Ioo (0 : ℝ) 1, ‖g x‖ ≤ M) (hM₀ : 0 ≤ M) (hσ : 0 < σ) (hu : 0 < u) :
    ‖(Ioo 0 σ).indicator (fun u =>
      (((1 - σ⁻¹ * u) ^ σ : ℝ) : ℂ) * (u : ℂ) ^ μ * g (1 - σ⁻¹ * u)) u‖ ≤
      M * (Real.exp (-u) * u ^ μ.re) := by
  by_cases hmem : u ∈ Ioo 0 σ
  · have hlt : σ⁻¹ * u < 1 := by rw [inv_mul_lt_iff₀ hσ, mul_one]; exact hmem.2
    have hx : 1 - σ⁻¹ * u ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [mul_pos (inv_pos.2 hσ) hu]⟩
    have hexp : (1 - σ⁻¹ * u) ^ σ ≤ Real.exp (-u) := by
      refine (Real.rpow_le_exp_neg_mul hx.1.le (t := σ⁻¹ * u) ?_ hσ.le).trans_eq ?_
      · linarith [Real.add_one_le_exp (-(σ⁻¹ * u))]
      · rw [mul_inv_cancel_left₀ hσ.ne']
    rw [indicator_of_mem hmem, norm_mul, norm_mul,
      Complex.norm_of_nonneg (Real.rpow_nonneg hx.1.le σ), Complex.norm_cpow_eq_rpow_re_of_pos hu]
    calc (1 - σ⁻¹ * u) ^ σ * u ^ μ.re * ‖g (1 - σ⁻¹ * u)‖
        ≤ Real.exp (-u) * u ^ μ.re * M := by gcongr; exact hM _ hx
      _ = M * (Real.exp (-u) * u ^ μ.re) := by ring
  · rw [indicator_of_notMem hmem, norm_zero]
    positivity

/-- For fixed `u > 0`, the integrand after the substitution `x = 1 - u/σ` tends to
`e^(-u) u^μ L` as `σ → ∞`. -/
private lemma tendsto_indicator_integrand_comp {g : ℝ → ℂ} {μ L : ℂ} {u : ℝ}
    (hgL : Tendsto g (𝓝[<] 1) (𝓝 L)) (hu : 0 < u) :
    Tendsto (fun σ : ℝ => (Ioo 0 σ).indicator (fun u =>
      (((1 - σ⁻¹ * u) ^ σ : ℝ) : ℂ) * (u : ℂ) ^ μ * g (1 - σ⁻¹ * u)) u) atTop
      (𝓝 ((Real.exp (-u) : ℂ) * (u : ℂ) ^ μ * L)) := by
  have hexp : Tendsto (fun σ : ℝ => (1 - σ⁻¹ * u) ^ σ) atTop (𝓝 (Real.exp (-u))) :=
    (Real.tendsto_one_add_div_rpow_exp (-u)).congr fun σ => by
      rw [neg_div, ← sub_eq_add_neg, div_eq_inv_mul]
  have harg : Tendsto (fun σ : ℝ => 1 - σ⁻¹ * u) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_inv_atTop_zero.mul_const u).const_sub (1 : ℝ)
    · filter_upwards [eventually_gt_atTop 0] with σ hσ
      simpa using mul_pos (inv_pos.2 hσ) hu
  refine Tendsto.congr' ?_ (((Complex.continuous_ofReal.tendsto _).comp hexp).mul_const
    ((u : ℂ) ^ μ) |>.mul (hgL.comp harg))
  filter_upwards [eventually_gt_atTop u] with σ hσ
  rw [indicator_of_mem (show u ∈ Ioo 0 σ from ⟨hu, hσ⟩), Function.comp_apply,
    Function.comp_apply]

/-- The Abelian estimate for a weight `g` that is bounded on `(0, 1)`, by dominated convergence
after the substitution `x = 1 - u/σ`. -/
private lemma tendsto_cpow_mul_integral_of_norm_le {g : ℝ → ℂ} {μ L : ℂ} {M : ℝ}
    (hμ : -1 < μ.re) (hg : IntegrableOn g (Ioo 0 1)) (hM : ∀ x ∈ Ioo (0 : ℝ) 1, ‖g x‖ ≤ M)
    (hgL : Tendsto g (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun σ : ℝ => (σ : ℂ) ^ (μ + 1) *
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g x) atTop
      (𝓝 (Complex.Gamma (μ + 1) * L)) := by
  set h : ℝ → ℝ → ℂ := fun σ x => (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g x
  set F : ℝ → ℝ → ℂ := fun σ => (Ioo 0 σ).indicator fun u =>
    (((1 - σ⁻¹ * u) ^ σ : ℝ) : ℂ) * (u : ℂ) ^ μ * g (1 - σ⁻¹ * u)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM (1 / 2) ⟨by norm_num, by norm_num⟩)
  -- After the substitution, the integral is that of `F σ` over `(0, ∞)`.
  have hF : ∀ σ : ℝ, 0 < σ →
      (Ioo 0 σ).indicator (fun u => (σ : ℂ) ^ μ * h σ (1 - σ⁻¹ * u)) = F σ :=
    fun σ hσ => indicator_congr fun u hu => cpow_mul_integrand_comp_eq μ hσ hu.2.le
  have heq : ∀ᶠ σ in atTop, ∫ u in Ioi (0 : ℝ), F σ u =
      (σ : ℂ) ^ (μ + 1) * ∫ x in (0 : ℝ)..1, h σ x := by
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    rw [cpow_mul_integral_eq_integral_indicator (h σ) hσ, hF σ hσ]
  refine Tendsto.congr' heq ?_
  have hlim : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ μ * L =
      Complex.Gamma (μ + 1) * L := by
    rw [integral_mul_const, Complex.Gamma_eq_integral (by simp; linarith), Complex.GammaIntegral,
      add_sub_cancel_right]
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => M * (Real.exp (-u) * u ^ (μ.re + 1 - 1))) ?_ ?_
    ((Real.GammaIntegral_convergent (by linarith : 0 < μ.re + 1)).const_mul M)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu =>
      tendsto_indicator_integrand_comp hgL hu)
  · -- measurability, from the integrability of `x ↦ h σ x` on `[0, 1]`
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    have hint := intervalIntegrable_cpow_mul_one_sub_cpow_mul hσ.le hμ hg
      (isBoundedUnder_of_eventually_le (a := M) (mem_of_superset (Ioo_mem_nhdsLT one_pos) hM))
    have hcomp := ((hint.comp_sub_left 1).comp_mul_left (c := σ⁻¹)).symm.const_mul
      ((σ : ℂ) ^ μ)
    simp only [sub_zero, sub_self, zero_mul, div_inv_eq_mul, one_mul] at hcomp
    rw [← hF σ hσ]
    exact ((hcomp.1.mono_set Ioo_subset_Ioc_self).integrable_indicator
      measurableSet_Ioo).integrableOn.aestronglyMeasurable
  · -- the Gamma integrand dominates
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => ?_
    rw [add_sub_cancel_right]
    exact norm_indicator_integrand_comp_le hM hM₀ hσ hu

/-- The part of the integral away from `x = 1` is negligible: if `g` vanishes on `(b, ∞)` with
`b < 1`, then `σ^(μ+1) ∫₀¹ x^σ (1 - x)^μ g(x) dx → 0`, because `x^σ ≤ b^σ` where `g ≠ 0`. -/
private lemma tendsto_cpow_mul_integral_of_eq_zero {g : ℝ → ℂ} {μ : ℂ} {b : ℝ} (hb₀ : 0 < b)
    (hb₁ : b < 1) (hg : IntegrableOn g (Ioo 0 1)) (hgb : ∀ x, b < x → g x = 0) :
    Tendsto (fun σ : ℝ => (σ : ℂ) ^ (μ + 1) *
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g x) atTop (𝓝 0) := by
  set C := max 1 ((1 - b) ^ μ.re)
  set G := ∫ x in (0 : ℝ)..1, ‖g x‖
  have hgI : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hg
  have hlim : Tendsto (fun σ : ℝ => σ ^ (μ.re + 1) * (b ^ σ * C * G)) atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (μ.re + 1) (-Real.log b)
      (neg_pos.2 (Real.log_neg hb₀ hb₁))).mul_const (C * G)
    rw [zero_mul] at this
    refine this.congr fun σ => ?_
    rw [Real.rpow_def_of_pos hb₀, neg_neg]
    ring_nf
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hσ, Complex.add_re, Complex.one_re]
  gcongr
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun x hx => ?_) (hgI.norm.const_mul _)
  rcases le_or_gt x b with hxb | hxb
  · rw [norm_mul, norm_mul]
    gcongr
    · exact Complex.norm_ofReal_cpow_ofReal_le hx.1.le hxb hσ.le
    · exact Complex.norm_one_sub_ofReal_cpow_le_max μ hx.1.le hxb hb₁
  · simp [hgb x hxb]

/-- **The Abelian estimate.** Let `Re μ > -1`, and let `g : ℝ → ℂ` be integrable on `(0, 1)` with
`g(x) → L` as `x → 1-`. Then, as `σ → +∞`,
`σ^(μ+1) ∫₀¹ x^σ (1 - x)^μ g(x) dx → Γ(μ + 1) L`. -/
theorem tendsto_cpow_mul_integral_cpow_mul_one_sub_cpow_mul {g : ℝ → ℂ} {μ L : ℂ}
    (hμ : -1 < μ.re) (hg : IntegrableOn g (Ioo 0 1)) (hgL : Tendsto g (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun σ : ℝ => (σ : ℂ) ^ (μ + 1) *
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g x) atTop
      (𝓝 (Complex.Gamma (μ + 1) * L)) := by
  -- Split `g` at a point `c < 1` beyond which `‖g‖ ≤ ‖L‖ + 1`.
  obtain ⟨b, hb₁, hbM⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (hgL.norm.eventually (eventually_le_nhds (lt_add_one ‖L‖)))
  set c := max b (1 / 2)
  have hc₀ : 0 < c := lt_max_of_lt_right (by norm_num)
  have hc₁ : c < 1 := max_lt hb₁ (by norm_num)
  set g₁ := (Ioc 0 c)ᶜ.indicator g with hg₁_def
  set g₂ := (Ioc 0 c).indicator g
  have hg₁ : IntegrableOn g₁ (Ioo 0 1) := hg.indicator measurableSet_Ioc.compl
  have hg₂ : IntegrableOn g₂ (Ioo 0 1) := hg.indicator measurableSet_Ioc
  have hM : ∀ x ∈ Ioo (0 : ℝ) 1, ‖g₁ x‖ ≤ ‖L‖ + 1 := by
    intro x hx
    by_cases hxc : x ∈ Ioc 0 c
    · rw [hg₁_def, indicator_of_notMem (notMem_compl_iff.2 hxc), norm_zero]
      positivity
    · rw [hg₁_def, indicator_of_mem hxc]
      exact hbM ⟨(le_max_left b _).trans_lt (not_le.1 fun h => hxc ⟨hx.1, h⟩), hx.2⟩
  have hg₁L : Tendsto g₁ (𝓝[<] 1) (𝓝 L) := by
    refine hgL.congr' (mem_of_superset (Ioo_mem_nhdsLT hc₁) fun x hx => ?_)
    exact (indicator_of_mem (s := (Ioc 0 c)ᶜ)
      (fun h : x ∈ Ioc 0 c => (not_le.2 hx.1) h.2) g).symm
  have hg₂0 : ∀ x, c < x → g₂ x = 0 := fun x hx =>
    indicator_of_notMem (fun h : x ∈ Ioc 0 c => (not_le.2 hx) h.2) g
  have hint : ∀ᶠ σ : ℝ in atTop, ((σ : ℂ) ^ (μ + 1) *
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g₁ x) +
        ((σ : ℂ) ^ (μ + 1) * ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g₂ x) =
      (σ : ℂ) ^ (μ + 1) * ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g x := by
    filter_upwards [eventually_ge_atTop 0] with σ hσ
    rw [← mul_add, ← intervalIntegral.integral_add
      (intervalIntegrable_cpow_mul_one_sub_cpow_mul hσ hμ hg₁
        (isBoundedUnder_of_eventually_le (mem_of_superset (Ioo_mem_nhdsLT one_pos) hM)))
      (intervalIntegrable_cpow_mul_one_sub_cpow_mul hσ hμ hg₂
        (isBoundedUnder_of_eventually_le (a := 0) (mem_of_superset (Ioo_mem_nhdsLT hc₁)
          fun x hx => by simp [hg₂0 x hx.1])))]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← mul_add, ← Pi.add_apply g₁ g₂, indicator_compl_add_self]
  simpa using ((tendsto_cpow_mul_integral_of_norm_le hμ hg₁ hM hg₁L).add
    (tendsto_cpow_mul_integral_of_eq_zero (μ := μ) hc₀ hc₁ hg₂ hg₂0)).congr' hint

/-- **The Abelian estimate, asymptotic form.** Let `Re μ > -1`, and let `g : ℝ → ℂ` be integrable
on `(0, 1)` with `g(x) → L ≠ 0` as `x → 1-`. Then, as `σ → +∞`,
`∫₀¹ x^σ (1 - x)^μ g(x) dx ∼ Γ(μ + 1) L σ^(-(μ+1))`. -/
theorem isEquivalent_integral_cpow_mul_one_sub_cpow_mul {g : ℝ → ℂ} {μ L : ℂ}
    (hμ : -1 < μ.re) (hg : IntegrableOn g (Ioo 0 1)) (hgL : Tendsto g (𝓝[<] 1) (𝓝 L))
    (hL : L ≠ 0) :
    (fun σ : ℝ => ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (σ : ℂ) * (1 - (x : ℂ)) ^ μ * g x) ~[atTop]
      fun σ => Complex.Gamma (μ + 1) * L * (σ : ℂ) ^ (-(μ + 1)) := by
  have hΓ : Complex.Gamma (μ + 1) * L ≠ 0 :=
    mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)) hL
  refine isEquivalent_of_tendsto_one ?_
  have := (tendsto_cpow_mul_integral_cpow_mul_one_sub_cpow_mul hμ hg hgL).div_const
    (Complex.Gamma (μ + 1) * L)
  rw [div_self hΓ] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  have hσ' : (σ : ℂ) ^ (μ + 1) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)).2
      (Complex.ofReal_ne_zero.2 hσ.ne')
  rw [Pi.div_apply, Complex.cpow_neg]
  field_simp

end TauCeti
