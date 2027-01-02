/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Analysis.SpecialFunctions.Exp.ExpNegRemainder
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Exponential moments of a statistic that is bounded below, and from even moments

Mathlib's `ProbabilityTheory.integrable_exp_mul_of_le` makes `exp (t * X)` integrable against a
finite measure when `X` is bounded above and the rate `t` is nonnegative. A law carried by a
half-line `[b, ∞)` needs the mirror image: `X` bounded below and `t` nonpositive. Both bounds are
one-sided, so neither statement follows from the two-sided
`ProbabilityTheory.integrable_exp_mul_of_mem_Icc`.

For such a law the remaining question is which positive rates survive, and that is decided by the
tail: if `X` already has an infinite moment of some order, then no positive rate is integrable
either, because an exponential moment on both sides of the origin forces every moment to be
finite. Combining the two statements gives the exponential-moment domain of a heavy-tailed
half-line law, which is `Set.Iic 0`.

Exponential moments of a measure on `ℝ` are also controlled by its even moments: integrating
`cosh (a x) = ∑ₙ (a x)²ⁿ / (2n)!` termwise shows that `∫ e^{a|x|}` is finite as soon as the even
moments are dominated by those of a measure for which it is finite.

## Main results

* `TauCeti.integrable_exp_mul_of_ge` — under a finite measure, every nonpositive rate is
  integrable when `X` is bounded below, so every negative rate is an interior point of the
  exponential-integrability domain (`TauCeti.Iio_subset_interior_integrableExpSet`), where the
  moment-generating function is analytic;
* `MeasureTheory.Integrable.Ioo_subset_interior_integrableExpSet` — moments at
  two rates put the open interval between them inside the exponential-integrability domain.
* `TauCeti.Ioo_subset_interior_integrableExpSet_of_integrable_exp_mul_abs` — an integrable
  `e^{a|X|}` puts `(-a, a)` inside the exponential-integrability domain.
* `TauCeti.integrable_exp_of_ae_le_add` — `exp ∘ f` is integrable when `f` is bounded above a.e.
  by `g + b` for some `g` with `exp ∘ g` integrable;
* `TauCeti.integrable_exp_of_ae_abs_le` — under a finite measure, `exp ∘ f` is integrable when `f`
  is bounded a.e.;
* `TauCeti.integrableExpSet_eq_univ_of_mem_Icc` — a bounded real statistic has exponential
  moments at every rate;
* `TauCeti.isFiniteMeasure_of_integrable_exp_mul` — a statistic bounded below with an integrable
  exponential at a nonnegative rate lives on a finite measure;
* `TauCeti.integrableExpSet_eq_univ_of_integrable_exp_mul_sq` and
  `TauCeti.mgf_le_exp_mul_integral_exp_mul_sq` — a square-exponential moment `∫ e^{a X²}`,
  `a > 0`, of an a.e.-measurable `X` gives exponential moments at every rate, with
  `mgf X μ t ≤ e^{t² / (4a)} ∫ e^{a X²}`;
* `TauCeti.ae_eq_zero_of_forall_mgf_le` — a statistic whose moment-generating function is finite and
  bounded on all of `ℝ` vanishes almost everywhere;
* `TauCeti.not_integrable_exp_mul_of_not_integrable_rpow` and
  `TauCeti.not_integrable_exp_mul_of_not_integrable_pow` — no positive rate is integrable once a
  real, respectively natural, moment of `X` fails to exist;
* `TauCeti.integrableExpSet_eq_Iic_of_not_integrable_pow` — a statistic bounded below with an
  infinite natural moment has exponential-integrability domain `Set.Iic 0`.
* `TauCeti.lintegral_ofReal_cosh_mul_eq_tsum` — the `cosh` series integrated termwise against any
  measure on `ℝ`.
* `TauCeti.integrable_exp_mul_abs_of_lintegral_cosh_ne_top` — `e^{a|x|}` is integrable as soon as
  `∫⁻ cosh (a x)` is finite, since `e^{a|x|} ≤ 2 cosh (a x)`.
* `TauCeti.integrable_exp_mul_abs_of_integral_pow_le` — a measure on `ℝ` whose even moments are
  finite and dominated by those of a measure with a finite exponential moment `∫ e^{a|x|}` has
  that exponential moment too. This is how the method of moments transfers exponential moments
  between measures with the same moments.
* `ProbabilityTheory.HasLaw.integrableExpSet_comp` and
  `ProbabilityTheory.HasLaw.integrableExpSet_eq` — exponential-integrability domains transport
  along a random variable with a prescribed law, for general observables and the identity.
* `MeasureTheory.Integrable.expNegRemainder_comp` — for an integrable variable bounded below a.e.
  under a finite measure and `y ≥ 0`, `ω ↦ Real.expNegRemainder y (X ω)` is integrable; the
  Laplace-defect integrand.
* `MeasureTheory.Integrable.monotoneOn_integral_expNegRemainder` — for an integrable variable
  bounded below a.e. under a finite measure, `z ↦ ∫ ω, Real.expNegRemainder z (X ω) ∂P` is
  monotone on `[0, ∞)`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- An a.e.-measurable real statistic bounded almost surely in a compact interval has exponential
moments at every real rate. -/
theorem integrableExpSet_eq_univ_of_mem_Icc [IsFiniteMeasure μ] {a b : ℝ}
    (hX : AEMeasurable X μ) (hX_mem : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    integrableExpSet X μ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ integrable_exp_mul_of_mem_Icc hX hX_mem

/-- **A nonpositive exponential rate is integrable when the statistic is bounded below.** On
`b ≤ X` the integrand `exp (t * X)` is at most `exp (t * b)` for `t ≤ 0`, which a finite measure
integrates. This is the mirror image of `ProbabilityTheory.integrable_exp_mul_of_le`, which bounds
`X` above and asks for a nonnegative rate. -/
theorem integrable_exp_mul_of_ge [IsFiniteMeasure μ] (t b : ℝ) (ht : t ≤ 0)
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, b ≤ X ω) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  have h := integrable_exp_mul_of_le (μ := μ) (X := fun ω ↦ -X ω) (-t) (-b)
    (neg_nonneg.mpr ht) hX.neg (hb.mono fun _ hω ↦ neg_le_neg hω)
  simpa only [neg_mul_neg] using h

/-- Under a finite measure, for an almost everywhere measurable statistic that is almost everywhere
bounded below, every negative rate lies in the interior of the exponential-integrability domain,
so that Mathlib's analyticity and differentiation results for `ProbabilityTheory.mgf` and
`ProbabilityTheory.cgf` apply on `(-∞, 0)`. -/
theorem Iio_subset_interior_integrableExpSet [IsFiniteMeasure μ] (b : ℝ) (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, b ≤ X ω) :
    Set.Iio 0 ⊆ interior (integrableExpSet X μ) := by
  rw [← interior_Iic]
  exact interior_mono fun t ht ↦ integrable_exp_mul_of_ge t b (Set.mem_Iic.1 ht) hX hb

/-- If exponential moments exist at both endpoints of an interval, every point strictly
between them is interior to the exponential-integrability domain. -/
theorem _root_.MeasureTheory.Integrable.Ioo_subset_interior_integrableExpSet {a b : ℝ}
    (ha : Integrable (fun x ↦ Real.exp (a * X x)) μ)
    (hb : Integrable (fun x ↦ Real.exp (b * X x)) μ) :
    Set.Ioo a b ⊆ interior (integrableExpSet X μ) := by
  refine isOpen_Ioo.subset_interior_iff.2 fun _ hr ↦ ?_
  rw [integrableExpSet, Set.mem_ofPred_eq]
  exact integrable_exp_mul_of_le_of_le ha hb hr.1.le hr.2.le

/-- If `e^{a|X|}` is integrable, every rate in `(-a, a)` is interior to the
exponential-integrability domain of `X`, because `e^{± a X} ≤ e^{a|X|}`. -/
theorem Ioo_subset_interior_integrableExpSet_of_integrable_exp_mul_abs {a : ℝ}
    (hX : AEMeasurable X μ) (h : Integrable (fun ω ↦ Real.exp (a * |X ω|)) μ) :
    Set.Ioo (-a) a ⊆ interior (integrableExpSet X μ) := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [Set.Ioo_eq_empty (by linarith)]
    exact Set.empty_subset _
  -- A rate `c` with `|c| ≤ a` is dominated, since `c X ≤ |c| |X| ≤ a |X|`.
  have hle (c : ℝ) (hc : |c| ≤ a) : Integrable (fun ω ↦ Real.exp (c * X ω)) μ :=
    h.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact (le_abs_self _).trans ((abs_mul c (X ω)).trans_le
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))))
  exact (hle (-a) (by rw [abs_neg, abs_of_nonneg ha])).Ioo_subset_interior_integrableExpSet
    (hle a (abs_of_nonneg ha).le)

/-- **Exponential integrability under a dominating exponent.** `exp ∘ f` is integrable when `f` is
a.e.-measurable and bounded above a.e. by `g + b` for a function `g` with `exp ∘ g` integrable.
This generalises the constant upper bound of `ProbabilityTheory.integrable_exp_mul_of_le` to an
arbitrary integrable exponent. -/
theorem integrable_exp_of_ae_le_add {f g : Ω → ℝ} (hf : AEMeasurable f μ)
    (hg : Integrable (fun ω ↦ Real.exp (g ω)) μ) (b : ℝ) (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω + b) :
    Integrable (fun ω ↦ Real.exp (f ω)) μ := by
  refine (hg.const_mul (Real.exp b)).mono' (by fun_prop) (hfg.mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Under a finite measure `exp ∘ f` is integrable when `f` is a.e.-measurable and bounded a.e. This
is `ProbabilityTheory.integrable_exp_mul_of_mem_Icc` at rate `1`. -/
theorem integrable_exp_of_ae_abs_le [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ) {C : ℝ}
    (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) : Integrable (fun ω ↦ Real.exp (f ω)) μ := by
  simpa only [one_mul] using
    integrable_exp_mul_of_mem_Icc (t := 1) hf (hC.mono fun ω hω ↦ abs_le.1 hω)

/-- A statistic bounded below with an integrable exponential at a nonnegative rate lives on a
finite measure: the exponential is bounded below by a positive constant. -/
theorem isFiniteMeasure_of_integrable_exp_mul {b t : ℝ} (hb : ∀ᵐ ω ∂μ, b ≤ X ω)
    (ht : 0 ≤ t) (hexp : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) : IsFiniteMeasure μ := by
  have hc : Integrable (fun _ : Ω ↦ Real.exp (t * b)) μ :=
    hexp.mono' aestronglyMeasurable_const (hb.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by gcongr))
  exact (integrable_const_iff_isFiniteMeasure (Real.exp_pos _).ne').mp hc

/-- **A square-exponential moment gives exponential moments at every rate.** If `X` is
a.e.-measurable and `exp (a * X ^ 2)` is integrable for some `a > 0`, then so is `exp (t * X)`
for every real `t`, since `t X ≤ a X² + t² / (4 a)`. -/
theorem integrableExpSet_eq_univ_of_integrable_exp_mul_sq {a : ℝ} (ha : 0 < a)
    (hX : AEMeasurable X μ) (h : Integrable (fun ω ↦ Real.exp (a * X ω ^ 2)) μ) :
    integrableExpSet X μ = Set.univ :=
  Set.eq_univ_of_forall fun t ↦ integrable_exp_of_ae_le_add (by fun_prop) h (a⁻¹ * (t / 2) ^ 2)
    (.of_forall fun ω ↦ by linarith [two_mul_le_add_mul_sq (a := X ω) (b := t / 2) ha])

/-- A square-exponential moment bounds the moment-generating function by a constant multiple of
a centered Gaussian one: `mgf X μ t ≤ exp (t² / (4 a)) * ∫ exp (a X²)` for `a > 0`. -/
theorem mgf_le_exp_mul_integral_exp_mul_sq {a : ℝ} (ha : 0 < a)
    (h : Integrable (fun ω ↦ Real.exp (a * X ω ^ 2)) μ) (t : ℝ) :
    mgf X μ t ≤ Real.exp (t ^ 2 / (4 * a)) * ∫ ω, Real.exp (a * X ω ^ 2) ∂μ := by
  rw [mgf, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ (Real.exp_pos _).le) (h.const_mul _)
    (.of_forall fun ω ↦ ?_)
  have hsq : t ^ 2 / (4 * a) = a⁻¹ * (t / 2) ^ 2 := by field_simp; ring
  simp only [← Real.exp_add, hsq]
  exact Real.exp_le_exp.mpr (by linarith [two_mul_le_add_mul_sq (a := X ω) (b := t / 2) ha])

/-- **A statistic with a bounded moment-generating function vanishes.** If `exp (s * X)` is
integrable and `mgf X μ s ≤ C` for every real `s`, then `X = 0` almost everywhere. Indeed
`2 + (s X)² ≤ exp (s X) + exp (-s X)`, so `s² ∫ X² ≤ 2 C` for every `s`. -/
theorem ae_eq_zero_of_forall_mgf_le {C : ℝ}
    (hX : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * X ω)) μ) (hC : ∀ s, mgf X μ s ≤ C) :
    X =ᵐ[μ] 0 := by
  have hint : Integrable (fun ω ↦ X ω ^ 2) μ :=
    integrable_pow_of_integrable_exp_mul one_ne_zero (hX 1) (hX (-1)) 2
  have hbound (s : ℝ) : s ^ 2 * ∫ ω, X ω ^ 2 ∂μ ≤ 2 * C := by
    calc s ^ 2 * ∫ ω, X ω ^ 2 ∂μ = ∫ ω, s ^ 2 * X ω ^ 2 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, (Real.exp (s * X ω) + Real.exp (-s * X ω)) ∂μ := by
        refine integral_mono (hint.const_mul _) ((hX s).add (hX (-s))) fun ω ↦ ?_
        have h := Real.one_add_sq_div_two_le_cosh (s * X ω)
        rw [Real.cosh_eq, ← neg_mul] at h
        linarith [mul_pow s (X ω) 2]
      _ = mgf X μ s + mgf X μ (-s) := integral_add (hX s) (hX (-s))
      _ ≤ 2 * C := by linarith [hC s, hC (-s)]
  -- A nonnegative number `I` with `s² I ≤ 2C` for every `s` is zero.
  have hzero : ∫ ω, X ω ^ 2 ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun ω ↦ sq_nonneg (X ω))
    by_contra! hI
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / ∫ ω, X ω ^ 2 ∂μ)
    rw [div_lt_iff₀ hI] at hn
    nlinarith [hbound (n + 1), mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2 + n + 1) hI.le]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (X ω)) hint).1 hzero] with ω hω
  simpa using hω

/-- **A statistic bounded below whose moment of order `q` is infinite has no positive exponential
moment.** The nonpositive rates cost nothing here, so a positive rate would give exponential
integrability on both sides of the origin, and that makes every moment finite. -/
theorem not_integrable_exp_mul_of_not_integrable_rpow {b t : ℝ} (q : ℝ)
    (hb : ∀ᵐ ω ∂μ, b ≤ X ω) (hq : 0 ≤ q)
    (hmom : ¬ Integrable (fun ω ↦ X ω ^ q) μ) (ht : 0 < t) :
    ¬ Integrable (fun ω ↦ Real.exp (t * X ω)) μ := fun hexp ↦ by
  have := isFiniteMeasure_of_integrable_exp_mul hb ht.le hexp
  have hX : AEMeasurable X μ := Real.aemeasurable_of_aemeasurable_exp_mul ht.ne' hexp.aemeasurable
  exact hmom <| integrable_rpow_of_integrable_exp_mul ht.ne' hexp
    (integrable_exp_mul_of_ge (-t) b (neg_nonpos.mpr ht.le) hX hb) hq

/-- **A statistic bounded below whose `n`-th moment is infinite has no positive exponential
moment**, the natural-power form of
`TauCeti.not_integrable_exp_mul_of_not_integrable_rpow`. -/
theorem not_integrable_exp_mul_of_not_integrable_pow {b t : ℝ} (n : ℕ)
    (hb : ∀ᵐ ω ∂μ, b ≤ X ω) (hmom : ¬ Integrable (fun ω ↦ X ω ^ n) μ) (ht : 0 < t) :
    ¬ Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
  not_integrable_exp_mul_of_not_integrable_rpow (n : ℝ) hb (Nat.cast_nonneg n)
    (by simpa only [Real.rpow_natCast] using hmom) ht

/-- A statistic bounded below with a nonintegrable natural power has exponential moments
exactly at nonpositive rates. -/
theorem integrableExpSet_eq_Iic_of_not_integrable_pow [IsFiniteMeasure μ] {b : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, b ≤ X ω) (n : ℕ)
    (hn : ¬ Integrable (fun ω ↦ X ω ^ n) μ) : integrableExpSet X μ = Set.Iic 0 := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_Iic]
  refine ⟨fun h ↦ ?_, fun ht ↦ integrable_exp_mul_of_ge t b ht hX hb⟩
  by_contra ht
  exact not_integrable_exp_mul_of_not_integrable_pow n hb hn (lt_of_not_ge ht) h

/-! ### Exponential moments from even moments -/

/-- **The `cosh` series integrated termwise.** For every measure `ρ` on `ℝ` and every `a`,
`∫⁻ cosh (a x) dρ = ∑ₙ a²ⁿ / (2n)! · ∫⁻ x²ⁿ dρ`, expanding `cosh y = ∑ₙ y²ⁿ / (2n)!`. No
finiteness is needed: both sides may be `∞`. -/
theorem lintegral_ofReal_cosh_mul_eq_tsum (ρ : Measure ℝ) (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.cosh (a * x)) ∂ρ =
      ∑' n : ℕ, ENNReal.ofReal (a ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) *
        ∫⁻ x, ENNReal.ofReal (x ^ (2 * n)) ∂ρ := by
  have hcoef (y : ℝ) (n : ℕ) : 0 ≤ y ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) :=
    div_nonneg ((even_two_mul n).pow_nonneg y) (Nat.cast_nonneg _)
  calc ∫⁻ x, ENNReal.ofReal (Real.cosh (a * x)) ∂ρ
      = ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal (a ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) *
          ENNReal.ofReal (x ^ (2 * n)) ∂ρ := by
        refine lintegral_congr fun x ↦ ?_
        rw [Real.cosh_eq_tsum, ENNReal.ofReal_tsum_of_nonneg (hcoef _)
          (Real.hasSum_cosh _).summable]
        refine tsum_congr fun n ↦ ?_
        rw [← ENNReal.ofReal_mul (hcoef a n), mul_pow]
        congr 1
        ring
    _ = ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (a ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) *
          ENNReal.ofReal (x ^ (2 * n)) ∂ρ :=
        lintegral_tsum fun n ↦ by fun_prop
    _ = _ := tsum_congr fun n ↦ lintegral_const_mul _ (by fun_prop)

/-- **Exponential moments from the `cosh` integral.** For every measure `ν` on `ℝ` and every
rate `a`, the function `e^{a|x|}` is integrable as soon as `∫⁻ cosh (a x) dν` is finite, because
`e^{a|x|} ≤ e^{|a x|} ≤ 2 cosh (a x)`. -/
theorem integrable_exp_mul_abs_of_lintegral_cosh_ne_top {ν : Measure ℝ} {a : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (Real.cosh (a * x)) ∂ν ≠ ⊤) :
    Integrable (fun x ↦ Real.exp (a * |x|)) ν := by
  have hexp (x : ℝ) : Real.exp (a * |x|) ≤ 2 * Real.cosh (a * x) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
    refine (Real.exp_le_exp.2 ?_).trans (Real.exp_abs_le _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self a) (abs_nonneg x)
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (a * |x|)) ∂ν
      ≤ ∫⁻ x, 2 * ENNReal.ofReal (Real.cosh (a * x)) ∂ν := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal (hexp x)
    _ = 2 * ∫⁻ x, ENNReal.ofReal (Real.cosh (a * x)) ∂ν := lintegral_const_mul _ (by fun_prop)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top h.lt_top

/-- **Exponential moments from dominated even moments.** If `e^{a|x|}` is integrable against `μ`,
it is integrable against every measure `ν` whose even moments are finite and at most those of
`μ`. -/
theorem integrable_exp_mul_abs_of_integral_pow_le {μ ν : Measure ℝ} {a : ℝ}
    (hμ : Integrable (fun x ↦ Real.exp (a * |x|)) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ (2 * n)) ν)
    (hle : ∀ n : ℕ, ∫ x, x ^ (2 * n) ∂ν ≤ ∫ x, x ^ (2 * n) ∂μ) :
    Integrable (fun x ↦ Real.exp (a * |x|)) ν := by
  have : IsFiniteMeasure ν := by simpa [integrable_const_iff] using hν 0
  rcases le_or_gt a 0 with ha | ha
  · -- A nonpositive rate is integrable for the statistic `|x| ≥ 0`.
    exact integrable_exp_mul_of_ge a 0 ha (by fun_prop) (ae_of_all _ fun x ↦ abs_nonneg x)
  -- Termwise comparison of the `cosh` series.
  have hcosh : ∫⁻ x, ENNReal.ofReal (Real.cosh (a * x)) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal (Real.cosh (a * x)) ∂μ := by
    rw [lintegral_ofReal_cosh_mul_eq_tsum, lintegral_ofReal_cosh_mul_eq_tsum]
    refine tsum_le_tsum fun n ↦ mul_le_mul_right ?_ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hν n)
      (ae_of_all _ fun x ↦ (even_two_mul n).pow_nonneg x)]
    exact (ENNReal.ofReal_le_ofReal (hle n)).trans
      TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
  -- `cosh (a x) ≤ e^{a|x|}` for `a > 0`, since `a |x| = |a x|`.
  have hcosh_le (x : ℝ) : Real.cosh (a * x) ≤ Real.exp (a * |x|) := by
    simpa only [zero_add, Real.cosh_zero, mul_one, abs_mul, abs_of_pos ha] using
      Real.cosh_add_le_exp_abs_mul_cosh 0 (a * x)
  refine integrable_exp_mul_abs_of_lintegral_cosh_ne_top ((hcosh.trans ?_).trans_lt
    hμ.lintegral_lt_top).ne
  exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hcosh_le x)

end TauCeti

namespace ProbabilityTheory.HasLaw

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {P : Measure Ω} {μ : Measure α} {X : Ω → α} {f : α → ℝ}

/-- The exponential-integrability domain of an observable depends only on the law of the random
variable. -/
@[to_fun integrableExpSet_fun_comp]
theorem integrableExpSet_comp (hX : HasLaw X μ P) (hf : AEMeasurable f μ) :
    integrableExpSet (f ∘ X) P = integrableExpSet f μ := by
  ext t
  have htf : AEMeasurable (fun x ↦ Real.exp (t * f x)) μ := (hf.const_mul t).exp
  rw [← hX.map_eq] at htf
  have hmap := (integrable_map_measure htf.aestronglyMeasurable hX.aemeasurable).symm
  rw [hX.map_eq] at hmap
  simpa only [integrableExpSet, Set.mem_ofPred_eq, Function.comp_def] using hmap

/-- A real random variable and its law have the same exponential-integrability domain. -/
theorem integrableExpSet_eq {X : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) :
    integrableExpSet X P = integrableExpSet id μ := by
  simpa only [Function.id_comp] using hX.integrableExpSet_comp (f := id) aemeasurable_id

end ProbabilityTheory.HasLaw
namespace MeasureTheory
/-- For finite `P`, integrable `X` almost surely bounded below by `b`, and `0 ≤ y`,
`ω ↦ Real.expNegRemainder y (X ω)` is integrable. -/
theorem Integrable.expNegRemainder_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsFiniteMeasure P] {X : Ω → ℝ} (hXint : Integrable X P) {b : ℝ} (hlower : ∀ᵐ ω ∂P, b ≤ X ω) {y :
  ℝ} (hy : 0 ≤ y) : Integrable (fun ω : Ω => Real.expNegRemainder y (X ω)) P := by
  have hXmeas : AEMeasurable X P := hXint.aemeasurable
  have hexp : Integrable (fun ω : Ω => Real.exp ((-y) * (X ω))) P :=
    TauCeti.integrable_exp_mul_of_ge (-y) b (by linarith) hXmeas hlower
  have h := (hexp.sub (integrable_const (1 : ℝ))).add (hXint.const_mul y)
  refine h.congr ?_; filter_upwards with ω
  simp only [Pi.add_apply, Pi.sub_apply, Real.expNegRemainder_def]
/-- For a finite measure `P` and an integrable `X` bounded below a.e., the integral
`z ↦ ∫ ω, Real.expNegRemainder z (X ω) ∂P` is monotone on `[0, ∞)`. -/
theorem Integrable.monotoneOn_integral_expNegRemainder {Ω : Type*} [MeasurableSpace Ω] {P : Measure
  Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hXint : Integrable X P) {b : ℝ} (hlower : ∀ᵐ ω ∂P, b ≤ X
  ω) : MonotoneOn (fun z : ℝ => ∫ ω, Real.expNegRemainder z (X ω) ∂P) (Set.Ici (0 : ℝ)) := by
  have hint (z : ℝ) (hz : 0 ≤ z) : Integrable (fun ω => Real.expNegRemainder z (X ω)) P :=
    hXint.expNegRemainder_comp (b := b) hlower hz
  intro z hz w hw hzw; exact integral_mono_ae (hint z hz) (hint w hw)
    (ae_of_all _ fun ω => Real.monotoneOn_expNegRemainder_left (X ω) hz hw hzw)
end MeasureTheory
