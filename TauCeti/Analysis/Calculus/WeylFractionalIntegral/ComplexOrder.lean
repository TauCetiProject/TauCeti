/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import TauCeti.Analysis.Calculus.WeylFractionalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Complex

/-!
# The Weyl integral of complex order

For a complex order `α` and a function `f : ℝ → E` with values in a complex normed space, the
Weyl integral (the right-sided Liouville fractional integral) is

`I^α_- f(x) = Γ(α)⁻¹ ∫_0^∞ t^(α - 1) f(x + t) dt = Γ(α)⁻¹ ∫_x^∞ (y - x)^(α - 1) f(y) dy`.

It is meant for `0 < Re α`. Since `Complex.Gamma` vanishes at `0, -1, -2, …`, the operator is the
junk value `0` at those orders, and like every Bochner integral it is `0` where the defining
integral does not converge absolutely; its convergence is therefore stated as an integrability
statement, never read off from a value.

At real order the operator is `TauCeti.weylFractionalIntegral`
(`TauCeti.weylIntegral_ofReal_eq_weylFractionalIntegral`, for every `f`), so the calculus developed
there for continuous data vanishing near `+∞` (differentiation, injectivity, surjectivity onto
smooth functions) applies to it. This file treats general data: absolute convergence almost
everywhere under the weighted integrability `∫_a^∞ ‖f(y)‖ y^(Re α - 1) dy < ∞`, and the semigroup
law at every point where the integral of order `Re α + Re β` of `‖f‖` converges. The semigroup
law reduces, by Fubini's theorem, to Euler's beta integral
`∫_0^t s^(α - 1) (t - s)^(β - 1) ds = B(α, β) t^(α + β - 1)`, and the power pair is the beta
integral `∫_0^∞ t^(α - 1) (x + t)^(-μ) dt = Γ(α) Γ(μ - α) / Γ(μ) x^(α - μ)` of
`Complex.integral_cpow_mul_add_cpow`.

## Main definitions

* `TauCeti.weylIntegral α f x`: the Weyl integral `I^α_- f(x)` of complex order `α`.

## Main results

* `TauCeti.weylIntegral_eq_integral_Ioi`: the form `Γ(α)⁻¹ ∫_x^∞ (y - x)^(α - 1) f(y) dy`.
* `TauCeti.weylIntegral_comp_add_left`: the Weyl integral commutes with translations.
* `TauCeti.weylIntegral_ofReal_eq_weylFractionalIntegral`: at real order the operator is
  `TauCeti.weylFractionalIntegral`.
* `TauCeti.ae_integrableOn_weylIntegrand`: if `∫_a^∞ ‖f(y)‖ y^(Re α - 1) dy < ∞` with `a ≥ 0`,
  the integral defining `I^α_- f(x)` converges absolutely for almost every `x > a`.
* `TauCeti.weylIntegral_weylIntegral`: the semigroup law `I^α_- I^β_- f = I^(α + β)_- f`.
* `TauCeti.weylIntegral_cpow_neg`: the power pair `I^α_- y^(-μ) = Γ(μ - α) / Γ(μ) x^(α - μ)` for
  `0 < Re α < Re μ`.

## References

* B. Rubin, *Introduction to Radon transforms: with elements of fractional calculus and harmonic
  analysis*, Cambridge University Press, 2015, §2.2, (2.2.2), (2.2.5), Lemma 2.12 and
  (2.2.7)–(2.2.8).
* L. Debnath and D. Bhatta, *Integral transforms and their applications*, 3rd ed., CRC Press,
  2014, Definition 8.5.1, (8.5.7)–(8.5.8) and (8.5.29).
* S. G. Samko, A. A. Kilbas and O. I. Marichev, *Fractional integrals and derivatives: theory
  and applications*, Gordon and Breach, 1993, §5.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **Weyl integral** of complex order `α`, `I^α_- f(x) = Γ(α)⁻¹ ∫_0^∞ t^(α - 1) f(x + t) dt`,
the right-sided Liouville fractional integral. It is meant for `0 < Re α`; see
`TauCeti.ae_integrableOn_weylIntegrand` for the convergence of the defining integral. -/
def weylIntegral (α : ℂ) (f : ℝ → E) (x : ℝ) : E :=
  (Gamma α)⁻¹ • ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) • f (x + t)

/-- The defining formula of `TauCeti.weylIntegral`. -/
theorem weylIntegral_def (α : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegral α f x = (Gamma α)⁻¹ • ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) • f (x + t) :=
  (rfl)

/-- The Weyl integral as an integral over `(x, ∞)`:
`I^α_- f(x) = Γ(α)⁻¹ ∫_x^∞ (y - x)^(α - 1) f(y) dy`. -/
theorem weylIntegral_eq_integral_Ioi (α : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegral α f x =
      (Gamma α)⁻¹ • ∫ y in Ioi x, ((y - x : ℝ) : ℂ) ^ (α - 1) • f y := by
  have h := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) (fun y ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • f y) (Ioi x)
  rw [preimage_const_add_Ioi, sub_self] at h
  rw [weylIntegral_def, ← h]
  simp only [add_sub_cancel_left]

/-- The integral defining `I^α_- f(x)` converges absolutely exactly when its form over `(x, ∞)`
does. -/
theorem integrableOn_weylIntegrand_iff {α : ℂ} {f : ℝ → E} {x : ℝ} :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) • f (x + t)) (Ioi 0) ↔
      IntegrableOn (fun y : ℝ ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • f y) (Ioi x) := by
  have h := (measurePreserving_add_left volume x).integrableOn_comp_preimage
    (measurableEmbedding_addLeft x) (f := fun y : ℝ ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • f y)
    (s := Ioi x)
  rw [preimage_const_add_Ioi, sub_self] at h
  simpa only [Function.comp_def, add_sub_cancel_left] using h

/-- The Weyl integral commutes with translations. -/
theorem weylIntegral_comp_add_left (α : ℂ) (f : ℝ → E) (x y : ℝ) :
    weylIntegral α (fun t ↦ f (x + t)) y = weylIntegral α f (x + y) := by
  simp only [weylIntegral_def, add_assoc]

/-- `I^α_- f(x)` depends only on the values of `f` on `(x, ∞)`. -/
theorem weylIntegral_congr {f g : ℝ → E} {x : ℝ} (h : EqOn f g (Ioi x)) (α : ℂ) :
    weylIntegral α f x = weylIntegral α g x := by
  rw [weylIntegral_eq_integral_Ioi, weylIntegral_eq_integral_Ioi]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by simp only [h hy]

/-- `I^α_-` maps the zero function to zero. -/
@[simp]
theorem weylIntegral_zero (α : ℂ) (x : ℝ) : weylIntegral α (0 : ℝ → E) x = 0 := by
  simp [weylIntegral_def]

/-- `I^α_-` commutes with multiplication by a complex scalar. -/
@[simp]
theorem weylIntegral_const_smul (α c : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegral α (c • f) x = c • weylIntegral α f x := by
  simp only [weylIntegral_def, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- `I^α_-` commutes with negation. -/
@[simp]
theorem weylIntegral_neg (α : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegral α (-f) x = -weylIntegral α f x := by
  simp [weylIntegral_def, integral_neg]

/-- `I^α_-` is additive on functions for which both defining integrals converge. -/
theorem weylIntegral_add {f g : ℝ → E} {α : ℂ} {x : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) • f (x + t)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) • g (x + t)) (Ioi 0)) :
    weylIntegral α (f + g) x = weylIntegral α f x + weylIntegral α g x := by
  simp only [weylIntegral_def, Pi.add_apply, smul_add, integral_add hf hg]

/-- `I^α_-` is additive on functions for which both defining integrals converge, so it commutes
with subtraction on them. -/
theorem weylIntegral_sub {f g : ℝ → E} {α : ℂ} {x : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) • f (x + t)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) • g (x + t)) (Ioi 0)) :
    weylIntegral α (f - g) x = weylIntegral α f x - weylIntegral α g x := by
  simp only [weylIntegral_def, Pi.sub_apply, smul_sub, integral_sub hf hg]

/-- `I^1_- f(x) = ∫_x^∞ f`. -/
theorem weylIntegral_one (f : ℝ → E) (x : ℝ) : weylIntegral 1 f x = ∫ y in Ioi x, f y := by
  simp [weylIntegral_eq_integral_Ioi]

/-- At real order `a` the Weyl integral is `TauCeti.weylFractionalIntegral a`. -/
theorem weylIntegral_ofReal_eq_weylFractionalIntegral (a : ℝ) (f : ℝ → E) (c : ℝ) :
    weylIntegral (a : ℂ) f c = weylFractionalIntegral a f c := by
  rw [weylIntegral_eq_integral_Ioi, weylFractionalIntegral_def, Gamma_ofReal, ← ofReal_inv,
    coe_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (sub_pos.2 hy).le, coe_smul]

/-! ### Convergence almost everywhere -/

section Convergence

variable {α : ℂ} {f : ℝ → E}

/-- For `r > 0` and `c < y`, the kernel `x ↦ 1_{x < y} (y - x)^(r - 1)` integrates over any
`(c, b)` to at most `∫_c^y (y - x)^(r - 1) dx = B(1, r) (y - c)^r`. -/
private theorem integral_Ioo_indicator_sub_rpow_le_beta {r : ℝ} (hr : 0 < r) {c b y : ℝ}
    (hy : c < y) :
    ∫ x in Ioo c b, (Iio y).indicator (fun x ↦ (y - x) ^ (r - 1)) x ≤
      ProbabilityTheory.beta 1 r * (y - c) ^ r := by
  have hker := integrableOn_Ioo_sub_rpow_mul_sub_rpow one_pos hr c y
  have hval := integral_Ioo_sub_rpow_mul_sub_rpow one_pos hr hy
  simp only [sub_self, Real.rpow_zero, one_mul, add_sub_cancel_left] at hker hval
  rw [← hval, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  refine setIntegral_mono_set hker ?_ (Eventually.of_forall ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact Real.rpow_nonneg (sub_pos.2 hx.2).le _
  · rintro x ⟨hxy, hxc, -⟩
    exact ⟨hxc, hxy⟩

/-- For `r > 0` and `y > 2b`, the kernel `x ↦ 1_{x < y} (y - x)^(r - 1)` integrates over `(c, b)`
to at most `2 (b - c) y^(r - 1)`, since `y - x ≥ y / 2` there. -/
private theorem integral_Ioo_indicator_sub_rpow_le_of_lt {r : ℝ} (hr : 0 < r) {c b y : ℝ}
    (hc : 0 < c) (hcb : c < b) (hyb : 2 * b < y) :
    ∫ x in Ioo c b, (Iio y).indicator (fun x ↦ (y - x) ^ (r - 1)) x ≤
      (b - c) * (2 * y ^ (r - 1)) := by
  have hy0 : 0 < y := by linarith
  have hbound : ∀ x ∈ Ioo c b, (Iio y).indicator (fun x ↦ (y - x) ^ (r - 1)) x ≤
      2 * y ^ (r - 1) := by
    rintro x ⟨hxc, hxb⟩
    have hxy : 0 < y - x := by linarith
    rw [indicator_of_mem (show x ∈ Iio y from by simp only [mem_Iio]; linarith),
      Real.rpow_sub_one hxy.ne', Real.rpow_sub_one hy0.ne', div_le_iff₀ hxy]
    calc (y - x) ^ r ≤ y ^ r := Real.rpow_le_rpow hxy.le (by linarith) hr.le
      _ ≤ 2 * (y ^ r / y) * (y - x) := by
        rw [mul_comm 2, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hy0]
        nlinarith [Real.rpow_nonneg hy0.le r]
  rw [← smul_eq_mul, ← Real.volume_real_Ioo_of_le hcb.le, ← setIntegral_const]
  refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo hbound
  refine (integrableOn_const (C := 2 * y ^ (r - 1)) measure_Ioo_lt_top.ne).mono' ?_ ?_
  · exact (measurable_const.sub measurable_id).pow_const _ |>.indicator measurableSet_Iio
      |>.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (indicator_nonneg (fun x hx ↦ Real.rpow_nonneg
      (sub_pos.2 hx).le _) x)]
    exact hbound x hx

/-- For `0 < c < b` and `r > 0`, the kernel `x ↦ 1_{x < y} (y - x)^(r - 1)` integrates over
`(c, b)` to at most a constant multiple of `y^(r - 1)`, uniformly in `y > c`. -/
private theorem integral_Ioo_indicator_sub_rpow_le {r : ℝ} (hr : 0 < r) {c b y : ℝ} (hc : 0 < c)
    (hcb : c < b) (hy : c < y) :
    ∫ x in Ioo c b, (Iio y).indicator (fun x ↦ (y - x) ^ (r - 1)) x ≤
      2 * (ProbabilityTheory.beta 1 r * b + (b - c)) * y ^ (r - 1) := by
  have hy0 : 0 < y := hc.trans hy
  have hB : 0 ≤ ProbabilityTheory.beta 1 r := (ProbabilityTheory.beta_pos one_pos hr).le
  have hyr := Real.rpow_nonneg hy0.le (r - 1)
  rcases le_or_gt y (2 * b) with hyb | hyb
  · -- `(y - c)^r ≤ y^r = y y^(r - 1) ≤ 2 b y^(r - 1)`
    have hpow : (y - c) ^ r ≤ y * y ^ (r - 1) := by
      rw [← Real.rpow_one_add' hy0.le (by linarith), add_sub_cancel]
      exact Real.rpow_le_rpow (sub_pos.2 hy).le (by linarith) hr.le
    have hBy : ProbabilityTheory.beta 1 r * y ≤ 2 * (ProbabilityTheory.beta 1 r * b + (b - c)) := by
      nlinarith
    refine (integral_Ioo_indicator_sub_rpow_le_beta hr hy).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hpow hB]
  · refine (integral_Ioo_indicator_sub_rpow_le_of_lt hr hc hcb hyb).trans ?_
    nlinarith [mul_nonneg hB (by linarith : (0 : ℝ) ≤ b)]

/-- For `0 < Re α` the kernel `x ↦ (y - x)^(α - 1)` is integrable on `(c, y)`. -/
private theorem integrableOn_Ioo_sub_cpow (hα : 0 < α.re) (c y : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ((y - x : ℝ) : ℂ) ^ (α - 1)) (Ioo c y) := by
  have hker := integrableOn_Ioo_sub_rpow_mul_sub_rpow one_pos hα c y
  simp only [sub_self, Real.rpow_zero, one_mul] at hker
  refine hker.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hx.2), sub_re, one_re]

/-- The integrand `(x, y) ↦ 1_{x < y} (y - x)^(α - 1) f(y)` behind the convergence theorem. -/
private def convergenceKernel (α : ℂ) (f : ℝ → E) : ℝ × ℝ → E :=
  {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ ((p.2 - p.1 : ℝ) : ℂ) ^ (α - 1) • f p.2)

/-- The kernel is integrable on `(c, b) × (c, ∞)` for `0 < c < b`, by Tonelli's theorem: its
`x`-integral is at most a constant multiple of `y^(Re α - 1) ‖f(y)‖`. -/
private theorem integrable_convergenceKernel (hα : 0 < α.re) {c b : ℝ} (hc : 0 < c)
    (hcb : c < b) (hfm : AEStronglyMeasurable f (volume.restrict (Ioi c)))
    (hf : IntegrableOn (fun y ↦ y ^ (α.re - 1) • f y) (Ioi c)) :
    Integrable (convergenceKernel α f)
      ((volume.restrict (Ioo c b)).prod (volume.restrict (Ioi c))) := by
  have hGm : AEStronglyMeasurable (convergenceKernel α f)
      ((volume.restrict (Ioo c b)).prod (volume.restrict (Ioi c))) :=
    (AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable (by fun_prop))
      hfm.comp_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  refine (integrable_prod_iff' hGm).2 ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
  · have hsec : (fun x ↦ convergenceKernel α f (x, y)) =
        (Iio y).indicator (fun x ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • f y) := by
      ext x
      simp only [convergenceKernel, indicator_apply, mem_ofPred_eq, mem_Iio]
    rw [hsec, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio]
    exact IntegrableOn.mono_set ((integrableOn_Ioo_sub_cpow hα c y).smul_const (f y))
      fun x hx ↦ ⟨hx.2.1, hx.1⟩
  · refine (hf.norm.const_mul (2 * (ProbabilityTheory.beta 1 α.re * b + (b - c)))).mono'
      hGm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hsec : ∀ x, ‖convergenceKernel α f (x, y)‖ =
        (Iio y).indicator (fun x ↦ (y - x) ^ (α.re - 1)) x * ‖f y‖ := by
      intro x
      simp only [convergenceKernel, indicator_apply, mem_ofPred_eq, mem_Iio]
      split_ifs with hxy
      · rw [norm_smul, norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hxy), sub_re, one_re]
      · simp
    simp_rw [hsec]
    rw [integral_mul_const, Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun x ↦
      indicator_nonneg (fun x hx ↦ Real.rpow_nonneg (sub_pos.2 hx).le _) x) (norm_nonneg _)),
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hc.trans hy).le _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (integral_Ioo_indicator_sub_rpow_le hα hc hcb hy)
      (norm_nonneg _)

/-- The local form of the convergence theorem: on a bounded interval `(c, b)` with `c > 0`, the
integral `∫_x^∞ (y - x)^(α - 1) f(y) dy` converges absolutely for almost every `x`. -/
private theorem ae_integrableOn_Ioi_sub_cpow_smul (hα : 0 < α.re) {c b : ℝ} (hc : 0 < c)
    (hcb : c < b) (hf : IntegrableOn (fun y ↦ y ^ (α.re - 1) • f y) (Ioi c)) :
    ∀ᵐ x ∂volume.restrict (Ioo c b),
      IntegrableOn (fun y : ℝ ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • f y) (Ioi x) := by
  -- `f` is a.e. strongly measurable on `(c, ∞)`, since `y^(Re α - 1)` is positive there
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi c)) := by
    refine ((measurable_id.pow_const (1 - α.re)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [Pi.smul_apply', id, smul_smul]
    rw [← Real.rpow_add (hc.trans hy), sub_add_sub_cancel', sub_self, Real.rpow_zero, one_smul]
  filter_upwards [(integrable_convergenceKernel hα hc hcb hfm hf).prod_right_ae,
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  refine (IntegrableOn.mono_set hx (Ioi_subset_Ioi hxI.1.le)).congr_fun (fun y hy ↦ ?_)
    measurableSet_Ioi
  simp only [convergenceKernel, indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | p.1 < p.2} from hy)]

/-- **Convergence of the Weyl integral.** If `0 < Re α`, `a ≥ 0` and
`∫_a^∞ ‖f(y)‖ y^(Re α - 1) dy < ∞`, then for almost every `x > a` the integral
`∫_0^∞ t^(α - 1) f(x + t) dt` defining `I^α_- f(x)` converges absolutely. -/
theorem ae_integrableOn_weylIntegrand (hα : 0 < α.re) {a : ℝ} (ha : 0 ≤ a)
    (hf : IntegrableOn (fun y ↦ y ^ (α.re - 1) • f y) (Ioi a)) :
    ∀ᵐ x ∂volume.restrict (Ioi a),
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) • f (x + t)) (Ioi 0) := by
  refine ae_restrict_of_ae_restrict_inter_Ioo fun c b hc _ hcb ↦ ?_
  rw [inter_eq_right.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (le_of_lt hc)))]
  filter_upwards [ae_integrableOn_Ioi_sub_cpow_smul hα (ha.trans_lt hc) hcb
    (hf.mono_set (Ioi_subset_Ioi (le_of_lt hc)))] with x hx
  exact integrableOn_weylIntegrand_iff.2 hx

end Convergence

/-! ### The semigroup law -/

section Semigroup

variable {α β : ℂ} {g : ℝ → E}

/-- The integrand of the double integral behind the semigroup law,
`(s, t) ↦ 1_{s < t} s^(α - 1) (t - s)^(β - 1) g(t)`. -/
private def semigroupKernel (α β : ℂ) (g : ℝ → E) : ℝ × ℝ → E :=
  {p : ℝ × ℝ | p.1 < p.2}.indicator
    (fun p ↦ ((p.1 : ℂ) ^ (α - 1) * ((p.2 - p.1 : ℝ) : ℂ) ^ (β - 1)) • g p.2)

/-- The `s`-sections of the kernel. -/
private theorem semigroupKernel_apply_left (α β : ℂ) (g : ℝ → E) (s t : ℝ) :
    semigroupKernel α β g (s, t) = (Iio t).indicator
      (fun s ↦ ((s : ℂ) ^ (α - 1) * ((t - s : ℝ) : ℂ) ^ (β - 1)) • g t) s := by
  simp only [semigroupKernel, indicator_apply, mem_ofPred_eq, mem_Iio]

/-- The `t`-sections of the kernel. -/
private theorem semigroupKernel_apply_right (α β : ℂ) (g : ℝ → E) (s t : ℝ) :
    semigroupKernel α β g (s, t) = (Ioi s).indicator
      (fun t ↦ ((s : ℂ) ^ (α - 1) * ((t - s : ℝ) : ℂ) ^ (β - 1)) • g t) t := by
  simp only [semigroupKernel, indicator_apply, mem_ofPred_eq, mem_Ioi]

/-- For `0 < Re α` and `0 < Re β`, the beta kernel `s ↦ s^(α - 1) (t - s)^(β - 1)` is integrable
on `(0, t)`. -/
private theorem integrableOn_Ioo_cpow_mul_sub_cpow (hα : 0 < α.re) (hβ : 0 < β.re) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (α - 1) * ((t - s : ℝ) : ℂ) ^ (β - 1)) (Ioo 0 t) := by
  have hker := integrableOn_Ioo_sub_rpow_mul_sub_rpow hα hβ 0 t
  simp only [sub_zero] at hker
  refine hker.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hs.1, norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hs.2),
    sub_re, sub_re, one_re]

/-- The kernel is integrable on `(0, ∞)²`: its `s`-integral is the real beta integral
`B(Re α, Re β) t^(Re α + Re β - 1) ‖g(t)‖`. -/
private theorem integrable_semigroupKernel (hα : 0 < α.re) (hβ : 0 < β.re)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg : IntegrableOn (fun t ↦ t ^ (α.re + β.re - 1) * ‖g t‖) (Ioi 0)) :
    Integrable (semigroupKernel α β g)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : AEStronglyMeasurable (semigroupKernel α β g)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable (by fun_prop))
      hgm.comp_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  refine (integrable_prod_iff' hmeas).2 ⟨Eventually.of_forall fun t ↦ ?_, ?_⟩
  · simp only [semigroupKernel_apply_left]
    rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact (integrableOn_Ioo_cpow_mul_sub_cpow hα hβ t).smul_const (g t)
  · refine (hg.const_mul (ProbabilityTheory.beta α.re β.re)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hval := integral_Ioo_sub_rpow_mul_sub_rpow hα hβ ht
    simp only [sub_zero] at hval
    have hsec : ∀ s ∈ Ioi (0 : ℝ), ‖semigroupKernel α β g (s, t)‖ = (Iio t).indicator
        (fun s ↦ s ^ (α.re - 1) * (t - s) ^ (β.re - 1) * ‖g t‖) s := by
      intro s hs
      simp only [semigroupKernel_apply_left, indicator_apply, mem_Iio]
      split_ifs with hst
      · rw [norm_smul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs,
          norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hst), sub_re, sub_re, one_re]
      · exact norm_zero
    rw [setIntegral_congr_fun measurableSet_Ioi hsec, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, integral_mul_const, hval,
      mul_assoc]

/-- Integrating the kernel in `t` gives the inner Weyl integral, up to the factor `Γ(β)`. -/
private theorem integral_semigroupKernel_snd (α β : ℂ) (g : ℝ → E) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi 0, semigroupKernel α β g (s, t) =
      (s : ℂ) ^ (α - 1) • ∫ t in Ioi s, ((t - s : ℝ) : ℂ) ^ (β - 1) • g t := by
  simp only [semigroupKernel_apply_right]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi, sup_eq_left.2 hs.le, ← integral_smul]
  simp only [mul_smul]

/-- Integrating the kernel in `s` is Euler's beta integral. -/
private theorem integral_semigroupKernel_fst [CompleteSpace E] (α β : ℂ) (g : ℝ → E) {t : ℝ}
    (ht : 0 < t) :
    ∫ s in Ioi 0, semigroupKernel α β g (s, t) =
      ((t : ℂ) ^ (α + β - 1) * betaIntegral α β) • g t := by
  simp only [semigroupKernel_apply_left]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, integral_smul_const, ← betaIntegral_scaled α β ht,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  simp only [ofReal_sub]

/-- **The semigroup law** of the Weyl integral: for `0 < Re α`, `0 < Re β` and `f` a.e. strongly
measurable on `(x, ∞)` with `∫_0^∞ t^(Re α + Re β - 1) ‖f(x + t)‖ dt < ∞`,
`I^α_- (I^β_- f)(x) = I^(α + β)_- f(x)`. -/
theorem weylIntegral_weylIntegral (hα : 0 < α.re) (hβ : 0 < β.re) {x : ℝ} {f : ℝ → E}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hf : IntegrableOn (fun t ↦ t ^ (α.re + β.re - 1) * ‖f (x + t)‖) (Ioi 0)) :
    weylIntegral α (weylIntegral β f) x = weylIntegral (α + β) f x := by
  -- in an incomplete space both sides are the junk value `0`
  by_cases hE : CompleteSpace E
  swap
  · simp only [weylIntegral_def, integral_of_not_completeSpace hE, smul_zero]
  set g : ℝ → E := fun t ↦ f (x + t)
  have hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    have h := (measurePreserving_add_left volume x).restrict_preimage (s := Ioi x)
      measurableSet_Ioi
    rw [preimage_const_add_Ioi, sub_self] at h
    exact hm.comp_measurePreserving h
  have hint := integrable_semigroupKernel hα hβ hgm hf
  have hB : betaIntegral α β = Gamma α * Gamma β / Gamma (α + β) := by
    rw [Gamma_mul_Gamma_eq_betaIntegral hα hβ, mul_div_cancel_left₀ _
      (Gamma_ne_zero_of_re_pos (by rw [add_re]; linarith))]
  calc weylIntegral α (weylIntegral β f) x
      = ((Gamma α)⁻¹ * (Gamma β)⁻¹) •
          ∫ s in Ioi 0, ∫ t in Ioi 0, semigroupKernel α β g (s, t) := by
        rw [weylIntegral_def, mul_smul]
        congr 1
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        rw [integral_semigroupKernel_snd α β g hs, ← weylIntegral_comp_add_left,
          weylIntegral_eq_integral_Ioi, smul_comm]
    _ = ((Gamma α)⁻¹ * (Gamma β)⁻¹) •
          ∫ t in Ioi 0, ∫ s in Ioi 0, semigroupKernel α β g (s, t) := by
        rw [integral_integral_swap (f := fun s t ↦ semigroupKernel α β g (s, t)) hint]
    _ = ((Gamma α)⁻¹ * (Gamma β)⁻¹ * betaIntegral α β) •
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α + β - 1) • g t := by
        rw [mul_smul _ (betaIntegral α β)]
        congr 1
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [integral_semigroupKernel_fst α β g ht, mul_comm, mul_smul]
    _ = weylIntegral (α + β) f x := by
        rw [weylIntegral_def, hB]
        congr 1
        field_simp [Gamma_ne_zero_of_re_pos hα, Gamma_ne_zero_of_re_pos hβ]

end Semigroup

/-- The **power pair** `I^α_- y^(-μ) = Γ(μ - α) / Γ(μ) x^(α - μ)` for `0 < Re α < Re μ` and
`x ≥ 0`. At `x = 0` both sides are `0`: the defining integral of `t^(α - 1 - μ)` diverges, and
`0^(α - μ) = 0`. -/
theorem weylIntegral_cpow_neg {α μ : ℂ} (hα : 0 < α.re) (hαμ : α.re < μ.re) {x : ℝ}
    (hx : 0 ≤ x) :
    weylIntegral α (fun y ↦ (y : ℂ) ^ (-μ)) x =
      Gamma (μ - α) / Gamma μ * (x : ℂ) ^ (α - μ) := by
  rcases hx.eq_or_lt with rfl | hx
  · have hne : α - μ ≠ 0 := fun h ↦ by
      have := congrArg re h
      rw [sub_re, zero_re] at this
      linarith
    rw [ofReal_zero, zero_cpow hne, mul_zero, weylIntegral_def, integral_undef, smul_zero]
    refine fun h ↦ not_integrableOn_Ioi_cpow (α - 1 - μ)
      (IntegrableOn.congr_fun h (fun t ht ↦ ?_) measurableSet_Ioi)
    simp only [zero_add, smul_eq_mul]
    rw [← cpow_add _ _ (ofReal_ne_zero.2 (ne_of_gt ht)), sub_eq_add_neg _ μ]
  have h := integral_cpow_mul_add_cpow (b := μ - α) hα (by rw [sub_re]; linarith) hx
  rw [add_sub_cancel, neg_sub] at h
  rw [weylIntegral_def, smul_eq_mul]
  simp only [smul_eq_mul, h]
  field_simp [Gamma_ne_zero_of_re_pos hα]

end TauCeti
