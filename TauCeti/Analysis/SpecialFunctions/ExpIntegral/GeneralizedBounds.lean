/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LegendreFraction
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# The generalized exponential integral: continued fraction and inequalities

For `z ∈ slitPlane` and `p ∉ {0, −1, −2, …}`, the generalized exponential integral has the
continued fraction (DLMF 8.19.17)

`E_p(z) = e^{−z} (1/(z + p/(1 + 1/(z + (p + 1)/(1 + 2/(z + ⋯))))))`,

with partial numerators `1, p, 1, p + 1, 2, p + 2, …` and partial denominators `z, 1, z, 1, …`.
It is Legendre's continued fraction for `z^{−a} e^z Γ(a, z)` (DLMF 8.9.2) at `a = 1 − p`, after
the equivalence transformation that multiplies the odd levels by `z`. On the positive real axis
the fraction converges for every `p`.

For real `p` and `x > 0`, `E_p(x) = ∫₁^∞ e^{−xt} t^{−p} dt` is real and positive, strictly
decreasing and strictly log-convex in `p`. With the recurrence `p E_{p+1}(x) + x E_p(x) = e^{−x}`
these give the inequalities DLMF 8.19.19–8.19.22, stated here for real orders (DLMF states them
for `p = n ∈ {1, 2, …}`):
* `(p − 1)/p · E_p(x) < E_{p+1}(x) < E_p(x)` for `p ≥ 0` (8.19.19; at `p = 0` the left side is
  the junk value `0`);
* `E_p(x)² < E_{p−1}(x) E_{p+1}(x)` (8.19.20);
* `1/(x + p) < e^x E_p(x)` for `p > 0`, and `e^x E_p(x) < 1/(x + p − 1)` for `x + p > 1`
  (8.19.21, where DLMF has `≤` on the right; the upper bound is stated for every real `x`, the
  left side being the junk value `0` for `x ≤ 0`);
* `x ↦ E_p(x)/E_{p−1}(x)` has positive derivative on `(0, ∞)` (8.19.22).

## Main definitions

* `TauCeti.expIntegralEContFracPartNum p n`: the partial numerators `1, p, 1, p + 1, 2, …` of
  DLMF 8.19.17.

## Main results

* `TauCeti.expIntegralEContFracPartNum_one`, `TauCeti.expIntegralEContFracPartNum_two_mul_add_two`,
  `TauCeti.expIntegralEContFracPartNum_two_mul_add_three`: the values `1`, `p + k`, `k + 1`, and
  `TauCeti.mul_upperIncompleteGammaContFracPartNum_one_sub`: they are `z` times the partial
  numerators of Legendre's fraction at `a = 1 − p`.
* `TauCeti.tendsto_convs_expIntegralE`, `TauCeti.tendsto_convs_expIntegralE_ofReal`: the continued
  fraction DLMF 8.19.17 on `slitPlane` for `p ∉ {0, −1, −2, …}`, and at `x > 0` for every `p`.
* `TauCeti.integrableOn_expIntegralE_integrand`: the integrand `e^{−zt} t^{−p}` of DLMF 8.19.3 is
  integrable on `(1, ∞)` for `Re z > 0`.
* `TauCeti.expIntegralE_ofReal_eq_ofReal_integral`: for real `p` and `x > 0`, `E_p(x)` is the real
  integral `∫₁^∞ e^{−xt} t^{−p} dt`.
* `TauCeti.re_expIntegralE_ofReal_pos`, `TauCeti.re_expIntegralE_ofReal_lt_of_lt`: positivity and
  strict decrease in the order.
* `TauCeti.re_expIntegralE_ofReal_bounds`: DLMF 8.19.19.
* `TauCeti.re_expIntegralE_ofReal_quadratic_pos`, `TauCeti.sq_re_expIntegralE_ofReal_lt`:
  positivity of `α² E_{p−1}(x) − 2α E_p(x) + E_{p+1}(x)`, and DLMF 8.19.20.
* `TauCeti.one_div_add_lt_exp_mul_re_expIntegralE_ofReal`,
  `TauCeti.exp_mul_re_expIntegralE_ofReal_lt_one_div`: DLMF 8.19.21, and
  `TauCeti.add_sub_one_mul_re_expIntegralE_ofReal_lt`: `(x + p − 1) E_p(x) < e^{−x}` for every
  real `p`.
* `TauCeti.deriv_re_expIntegralE_div_pos`: DLMF 8.19.22.

## References

* NIST Digital Library of Mathematical Functions, [§8.19](https://dlmf.nist.gov/8.19),
  equations 8.19.17 and 8.19.19–8.19.22.
* A. Cuyt, V. B. Petersen, B. Verdonk, H. Waadeland and W. B. Jones, *Handbook of Continued
  Fractions for Special Functions*, Springer, 2008, (14.1.19), p. 278.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, files
  `DLMF/IncompleteGamma/ExponentialIntegral/RealBoundsAndIntegrals.lean` and
  `DLMF/IncompleteGamma/ExponentialIntegral/RepresentationsAndContinuation.lean`: the proofs of
  the inequalities follow the former, generalized from integral to real orders.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace TauCeti

/-! ### The continued fraction DLMF 8.19.17 -/

/-- The partial numerators of the continued fraction DLMF 8.19.17 for `e^z E_p(z)`: `a₁ = 1`,
`a_{2k} = p + k − 1` and `a_{2k+1} = k` for `k ≥ 1`. They are paired with the partial denominators
`z, 1, z, 1, …` and the head `0`; the value at `n = 0` is not used. -/
def expIntegralEContFracPartNum (p : ℂ) (n : ℕ) : ℂ :=
  if n = 1 then 1 else if Even n then p + ((n / 2 : ℕ) : ℂ) - 1 else ((n / 2 : ℕ) : ℂ)

/-- Defining formula for `TauCeti.expIntegralEContFracPartNum`. -/
theorem expIntegralEContFracPartNum_def (p : ℂ) (n : ℕ) :
    expIntegralEContFracPartNum p n =
      if n = 1 then 1 else if Even n then p + ((n / 2 : ℕ) : ℂ) - 1 else ((n / 2 : ℕ) : ℂ) :=
  (rfl)

/-- The first partial numerator of DLMF 8.19.17 is `1`. -/
@[simp]
theorem expIntegralEContFracPartNum_one (p : ℂ) : expIntegralEContFracPartNum p 1 = 1 := by
  simp [expIntegralEContFracPartNum_def]

/-- The partial numerator `a_{2k+2}` of DLMF 8.19.17 is `p + k`. -/
@[simp]
theorem expIntegralEContFracPartNum_two_mul_add_two (p : ℂ) (k : ℕ) :
    expIntegralEContFracPartNum p (2 * k + 2) = p + k := by
  have he : Even (2 * k + 2) := ⟨k + 1, by ring⟩
  simp only [expIntegralEContFracPartNum_def, show ¬2 * k + 2 = 1 by omega, he, ↓reduceIte,
    show (2 * k + 2) / 2 = k + 1 by omega]
  push_cast
  ring

/-- The partial numerator `a_{2k+3}` of DLMF 8.19.17 is `k + 1`. -/
@[simp]
theorem expIntegralEContFracPartNum_two_mul_add_three (p : ℂ) (k : ℕ) :
    expIntegralEContFracPartNum p (2 * k + 3) = k + 1 := by
  have ho : ¬Even (2 * k + 3) := Nat.not_even_iff_odd.2 ⟨k + 1, by ring⟩
  simp only [expIntegralEContFracPartNum_def, show ¬2 * k + 3 = 1 by omega, ho, ↓reduceIte,
    show (2 * k + 3) / 2 = k + 1 by omega]
  push_cast
  ring

/-- The partial numerators of DLMF 8.19.17 are `z` times those of Legendre's continued fraction
for `z^{p−1} e^z Γ(1 − p, z)`. -/
theorem mul_upperIncompleteGammaContFracPartNum_one_sub (p : ℂ) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    z * upperIncompleteGammaContFracPartNum (1 - p) z n = expIntegralEContFracPartNum p n := by
  rw [upperIncompleteGammaContFracPartNum_def, expIntegralEContFracPartNum_def]
  split_ifs <;> field_simp
  ring

/-- The scaling factors `1, z, 1, z, …` of the equivalence transformation from Legendre's
fraction to DLMF 8.19.17. -/
private theorem contFrac_expIntegralE_eq (p : ℂ) {z : ℂ} (hz : z ≠ 0) :
    contFrac (expIntegralEContFracPartNum p) (fun n => if Odd n then z else 1) =
      contFrac (fun n => (if Odd (n - 1) then z else 1) * (if Odd n then z else 1) *
          upperIncompleteGammaContFracPartNum (1 - p) z n)
        fun n => (if Odd n then z else 1) * 1 := by
  refine contFrac_congr (fun n hn => ?_) fun n _ => (mul_one _).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc : (if Odd m then z else 1) * (if Odd (m + 1) then z else 1) = z := by
    by_cases h : Odd m <;> simp [h, Nat.odd_add_one]
  rw [Nat.add_sub_cancel, hc, mul_upperIncompleteGammaContFracPartNum_one_sub p hz]

/-- Convergence of Legendre's fraction for `z^{p−1} e^z Γ(1 − p, z)` transfers to the fraction
DLMF 8.19.17 for `e^z E_p(z)`. -/
private theorem tendsto_convs_expIntegralE_of_upperIncompleteGamma {p z : ℂ} (hz : z ≠ 0)
    (h : (∀ᶠ n in atTop,
        (contFrac (upperIncompleteGammaContFracPartNum (1 - p) z) fun _ => 1).dens n ≠ 0) ∧
      Tendsto (contFrac (upperIncompleteGammaContFracPartNum (1 - p) z) fun _ => 1).convs atTop
        (𝓝 (z ^ (-(1 - p)) * cexp z * upperIncompleteGamma (1 - p) z))) :
    (∀ᶠ n in atTop,
        (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then z else 1).dens n ≠ 0) ∧
      Tendsto (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then z else 1).convs
        atTop (𝓝 (cexp z * expIntegralE p z)) := by
  have hc0 : (if Odd 0 then z else 1) = 1 := by simp
  have hc (k : ℕ) : (if Odd k then z else 1) ≠ 0 := by split_ifs <;> simp [hz]
  have hv :
      z ^ (-(1 - p)) * cexp z * upperIncompleteGamma (1 - p) z = cexp z * expIntegralE p z := by
    rw [neg_sub, expIntegralE_def]
    ring
  rw [contFrac_expIntegralE_eq p hz, ← hv]
  refine ⟨h.1.mono fun n hn => ?_, h.2.congr fun n => ?_⟩
  · have hd := contFrac_dens_mul_mul (a := upperIncompleteGammaContFracPartNum (1 - p) z)
      (b := fun _ => 1) (c := fun n => if Odd n then z else 1) hc0 n
    rw [hd]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hc k) hn
  · exact (contFrac_convs_mul_mul (a := upperIncompleteGammaContFracPartNum (1 - p) z)
      (b := fun _ => 1) (c := fun n => if Odd n then z else 1) hc0 fun k _ => hc k).symm

/-- **DLMF 8.19.17**: for `z ∈ slitPlane` and `p ∉ {0, −1, −2, …}`, the continued fraction
`1/(z + p/(1 + 1/(z + (p + 1)/(1 + 2/(z + ⋯)))))` has eventually nonzero denominators, and its
convergents tend to `e^z E_p(z)`. -/
theorem tendsto_convs_expIntegralE {p : ℂ} (hp : ∀ m : ℕ, p ≠ -m) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (∀ᶠ n in atTop,
        (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then z else 1).dens n ≠ 0) ∧
      Tendsto (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then z else 1).convs
        atTop (𝓝 (cexp z * expIntegralE p z)) :=
  tendsto_convs_expIntegralE_of_upperIncompleteGamma (slitPlane_ne_zero hz)
    (tendsto_convs_upperIncompleteGamma (fun m h => hp m (by linear_combination -h)) hz)

/-- **DLMF 8.19.17 at a positive real argument**: for `x > 0` and every `p`, the continued
fraction `1/(x + p/(1 + 1/(x + (p + 1)/(1 + 2/(x + ⋯)))))` has eventually nonzero denominators,
and its convergents tend to `e^x E_p(x)`. -/
theorem tendsto_convs_expIntegralE_ofReal (p : ℂ) {x : ℝ} (hx : 0 < x) :
    (∀ᶠ n in atTop,
        (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then (x : ℂ) else 1).dens n ≠
          0) ∧
      Tendsto (contFrac (expIntegralEContFracPartNum p) fun n => if Odd n then (x : ℂ) else 1).convs
        atTop (𝓝 (cexp x * expIntegralE p x)) :=
  tendsto_convs_expIntegralE_of_upperIncompleteGamma (ofReal_ne_zero.2 hx.ne')
    (tendsto_convs_upperIncompleteGamma_ofReal (1 - p) hx)

/-! ### The real integral and its consequences -/

/-- The integrand `e^{−zt} t^{−p}` of DLMF 8.19.3 is integrable on `(1, ∞)` for `Re z > 0`, for
every complex `p`. -/
theorem integrableOn_expIntegralE_integrand (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => cexp (-(z * t)) * (t : ℂ) ^ (-p)) (Ioi 1) := by
  have hpos {t : ℝ} (ht : t ∈ Ici (1 : ℝ)) : 0 < t := zero_lt_one.trans_le ht
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-(z.re * t)) * t ^ (-p).re) (Ioi 1) := by
    refine integrable_of_isBigO_exp_neg (b := z.re / 2) (by positivity)
      ((continuousOn_const.mul continuousOn_id).neg.rexp.mul
        (continuousOn_id.rpow_const fun t ht => .inl (hpos ht).ne')) ?_
    -- `e^{−xt} t^s = (t^s e^{−xt/2}) e^{−xt/2}`, and the first factor tends to `0`
    refine (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p).re (z.re / 2)
      (by positivity)).isBigO_one ℝ).mul
      (isBigO_refl (fun t : ℝ => Real.exp (-(z.re / 2) * t)) atTop)).congr (fun t => ?_) fun t => ?_
    · rw [mul_comm, mul_left_comm, ← Real.exp_add]
      ring_nf
    · exact one_mul _
  refine hg.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (by fun_prop : Continuous fun t : ℝ => cexp (-(z * t))).continuousOn.mul
      (continuous_ofReal.continuousOn.cpow_const fun t ht =>
        ofReal_mem_slitPlane.2 (zero_lt_one.trans ht))
  · rw [norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    simp

/-- For real `p` and `x > 0`, `E_p(x) = ∫₁^∞ e^{−xt} t^{−p} dt` is real, and the integrand is
integrable. -/
theorem expIntegralE_ofReal_eq_ofReal_integral (p : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-(x * t)) * t ^ (-p)) (Ioi 1) ∧
      expIntegralE p x = ((∫ t in Ioi (1 : ℝ), Real.exp (-(x * t)) * t ^ (-p) : ℝ) : ℂ) := by
  have he : ∀ t ∈ Ioi (1 : ℝ),
      cexp (-((x : ℂ) * t)) * (t : ℂ) ^ (-(p : ℂ)) =
        ((Real.exp (-(x * t)) * t ^ (-p) : ℝ) : ℂ) := by
    intro t ht
    rw [ofReal_mul, ofReal_exp, ofReal_cpow (zero_lt_one.trans ht).le]
    push_cast
    rfl
  have hint := integrableOn_expIntegralE_integrand (p : ℂ) (z := x) (by simpa using hx)
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun hint.norm (fun t ht => ?_) measurableSet_Ioi
    rw [he t ht, norm_real, Real.norm_of_nonneg
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _)).le]
  · rw [expIntegralE_eq_integral _ (by simpa using hx), ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi he

/-- The real part of `E_p(x)` for real `p` and `x > 0` is `∫₁^∞ e^{−xt} t^{−p} dt`. -/
private theorem re_expIntegralE_ofReal (p : ℝ) {x : ℝ} (hx : 0 < x) :
    (expIntegralE p x).re = ∫ t in Ioi (1 : ℝ), Real.exp (-(x * t)) * t ^ (-p) := by
  rw [(expIntegralE_ofReal_eq_ofReal_integral p hx).2, ofReal_re]

/-- `E_p(x) > 0` for real `p` and `x > 0`. -/
theorem re_expIntegralE_ofReal_pos (p : ℝ) {x : ℝ} (hx : 0 < x) : 0 < (expIntegralE p x).re := by
  rw [re_expIntegralE_ofReal p hx]
  exact setIntegral_pos_of_ae_pos (by simp) (expIntegralE_ofReal_eq_ofReal_integral p hx).1
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _))

/-- `E_p(x)` is strictly decreasing in the real order `p`, for `x > 0`. -/
theorem re_expIntegralE_ofReal_lt_of_lt {p q : ℝ} (hpq : p < q) {x : ℝ} (hx : 0 < x) :
    (expIntegralE q x).re < (expIntegralE p x).re := by
  have hp := (expIntegralE_ofReal_eq_ofReal_integral p hx).1
  have hq := (expIntegralE_ofReal_eq_ofReal_integral q hx).1
  rw [re_expIntegralE_ofReal p hx, re_expIntegralE_ofReal q hx, ← sub_pos,
    ← integral_sub hp hq]
  refine setIntegral_pos_of_ae_pos (by simp) (hp.sub hq)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < t from ht) (neg_lt_neg hpq)
  simp only [sub_pos]
  exact mul_lt_mul_of_pos_left this (Real.exp_pos _)

/-- For real `p`, `x > 0` and every real `α`, the quadratic form
`α² E_{p−1}(x) − 2α E_p(x) + E_{p+1}(x)` is positive. -/
theorem re_expIntegralE_ofReal_quadratic_pos (p : ℝ) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    0 < α ^ 2 * (expIntegralE ((p : ℂ) - 1) x).re - 2 * α * (expIntegralE p x).re +
      (expIntegralE ((p : ℂ) + 1) x).re := by
  set f : ℝ → ℝ → ℝ := fun q t => Real.exp (-(x * t)) * t ^ (-q)
  have hrep (q : ℝ) := expIntegralE_ofReal_eq_ofReal_integral q hx
  have hre (q : ℝ) : (expIntegralE q x).re = ∫ t in Ioi (1 : ℝ), f q t :=
    re_expIntegralE_ofReal q hx
  -- the integrand is `e^{−xt} t^{−p−1} (αt − 1)²`
  have hk (t : ℝ) (ht : 0 < t) :
      α ^ 2 * f (p - 1) t - 2 * α * f p t + f (p + 1) t = f (p + 1) t * (α * t - 1) ^ 2 := by
    have e1 : t ^ (-(p - 1)) = t ^ (-(p + 1)) * t ^ 2 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
      push_cast
      ring_nf
    have e2 : t ^ (-p) = t ^ (-(p + 1)) * t := by
      rw [← Real.rpow_add_one ht.ne']
      ring_nf
    simp only [f, e1, e2]
    ring
  have h0 := (hrep (p - 1)).1.const_mul (α ^ 2)
  have h1 := (hrep p).1.const_mul (2 * α)
  have h2 := (hrep (p + 1)).1
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_add, hre, hre, hre, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub h0 h1,
    ← integral_add (f := fun t => α ^ 2 * f (p - 1) t - 2 * α * f p t) (h0.sub h1) h2]
  refine setIntegral_pos_of_ae_pos (by simp) ((h0.sub h1).add h2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (Measure.ae_ne volume α⁻¹)] with t ht hne
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [hk t ht0]
  have hα : α * t - 1 ≠ 0 := by
    intro h
    refine hne ?_
    have hα0 : α ≠ 0 := by rintro h'; simp [h'] at h
    field_simp
    linarith
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)) (sq_pos_of_ne_zero hα)

/-- **DLMF 8.19.20**, strict log-convexity in the order: `E_p(x)² < E_{p−1}(x) E_{p+1}(x)` for
real `p` and `x > 0`. -/
theorem sq_re_expIntegralE_ofReal_lt (p : ℝ) {x : ℝ} (hx : 0 < x) :
    (expIntegralE p x).re ^ 2 <
      (expIntegralE ((p : ℂ) - 1) x).re * (expIntegralE ((p : ℂ) + 1) x).re := by
  have hA : 0 < (expIntegralE ((p : ℂ) - 1) x).re := by
    simpa using re_expIntegralE_ofReal_pos (p - 1) hx
  -- the quadratic form at `α = E_p / E_{p−1}` is `E_{p+1} − E_p² / E_{p−1}`
  have h := re_expIntegralE_ofReal_quadratic_pos p hx
    ((expIntegralE p x).re / (expIntegralE ((p : ℂ) - 1) x).re)
  rw [← mul_lt_mul_iff_of_pos_right hA] at h
  field_simp at h
  nlinarith

/-- The recurrence DLMF 8.19.12 at real order and positive real argument:
`p E_{p+1}(x) + x E_p(x) = e^{−x}`. -/
private theorem re_expIntegralE_ofReal_add_one (p : ℝ) {x : ℝ} (hx : 0 < x) :
    p * (expIntegralE ((p : ℂ) + 1) x).re + x * (expIntegralE p x).re = Real.exp (-x) := by
  have hr := congrArg re (expIntegralE_add_one (p : ℂ) (ofReal_mem_slitPlane.2 hx))
  rwa [← ofReal_neg, ← ofReal_exp, ofReal_re, add_re, re_ofReal_mul, re_ofReal_mul] at hr

/-- `(x + p − 1) E_p(x) < e^{−x}` for real `p` and `x > 0`, the product form of the upper bound
in DLMF 8.19.21. -/
theorem add_sub_one_mul_re_expIntegralE_ofReal_lt (p : ℝ) {x : ℝ} (hx : 0 < x) :
    (x + p - 1) * (expIntegralE p x).re < Real.exp (-x) := by
  -- `(p − 1) E_p(x) + x E_{p−1}(x) = e^{−x}`, and `E_p(x) < E_{p−1}(x)`
  have hr := re_expIntegralE_ofReal_add_one (p - 1) hx
  rw [ofReal_sub, ofReal_one, sub_add_cancel] at hr
  have hm := re_expIntegralE_ofReal_lt_of_lt (sub_one_lt p) hx
  rw [ofReal_sub, ofReal_one] at hm
  nlinarith [mul_lt_mul_of_pos_left hm hx]

/-- **DLMF 8.19.19**: `(p − 1)/p · E_p(x) < E_{p+1}(x) < E_p(x)` for real `p ≥ 0` and `x > 0`.
At `p = 0` the left side is the junk value `0` of `(p − 1)/p`. -/
theorem re_expIntegralE_ofReal_bounds {p : ℝ} (hp : 0 ≤ p) {x : ℝ} (hx : 0 < x) :
    (p - 1) / p * (expIntegralE p x).re < (expIntegralE ((p : ℂ) + 1) x).re ∧
      (expIntegralE ((p : ℂ) + 1) x).re < (expIntegralE p x).re := by
  have hlt := re_expIntegralE_ofReal_lt_of_lt (lt_add_one p) hx
  rw [ofReal_add, ofReal_one] at hlt
  refine ⟨?_, hlt⟩
  rcases hp.eq_or_lt with rfl | hp
  · simpa using re_expIntegralE_ofReal_pos (0 + 1) hx
  have hu := add_sub_one_mul_re_expIntegralE_ofReal_lt p hx
  have hr := re_expIntegralE_ofReal_add_one p hx
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
  nlinarith

/-- **DLMF 8.19.21**, lower bound: `1/(x + p) < e^x E_p(x)` for real `p > 0` and `x > 0`. -/
theorem one_div_add_lt_exp_mul_re_expIntegralE_ofReal {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    1 / (x + p) < Real.exp x * (expIntegralE p x).re := by
  have hr := re_expIntegralE_ofReal_add_one p hx
  have hlt := re_expIntegralE_ofReal_lt_of_lt (lt_add_one p) hx
  rw [ofReal_add, ofReal_one] at hlt
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_lt_mul_of_pos_left hlt hp, Real.exp_pos x]

/-- **DLMF 8.19.21**, upper bound: `e^x E_p(x) < 1/(x + p − 1)` for real `p` and `x` with
`x + p > 1`. For `x ≤ 0` (then `p > 1`) the left side is the junk value `0`. -/
theorem exp_mul_re_expIntegralE_ofReal_lt_one_div {p x : ℝ} (hxp : 0 < x + p - 1) :
    Real.exp x * (expIntegralE p x).re < 1 / (x + p - 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [expIntegralE_ofReal_of_neg (by linarith) hx, zero_re, mul_zero]
    exact one_div_pos.2 hxp
  · rw [ofReal_zero, expIntegralE_zero_right, zero_re, mul_zero]
    exact one_div_pos.2 hxp
  have hu := add_sub_one_mul_re_expIntegralE_ofReal_lt p hx
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [lt_div_iff₀ hxp]
  nlinarith [mul_lt_mul_of_pos_left hu (Real.exp_pos x)]

/-- **DLMF 8.19.22**: for real `p` and `x > 0`, the ratio `E_p(y)/E_{p−1}(y)` has positive
derivative in `y` at `x`. -/
theorem deriv_re_expIntegralE_div_pos (p : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < deriv (fun y : ℝ => (expIntegralE p y).re / (expIntegralE ((p : ℂ) - 1) y).re) x := by
  have hd (q : ℂ) : HasDerivAt (fun y : ℝ => (expIntegralE q y).re)
      (-(expIntegralE (q - 1) x).re) x := by
    simpa using (hasDerivAt_expIntegralE q (ofReal_mem_slitPlane.2 hx)).real_of_complex
  have hA : 0 < (expIntegralE ((p : ℂ) - 1) x).re := by
    simpa using re_expIntegralE_ofReal_pos (p - 1) hx
  have h := ((hd p).div (hd ((p : ℂ) - 1)) hA.ne').deriv
  simp only [Pi.div_def] at h
  rw [h]
  refine div_pos ?_ (by positivity)
  -- log-convexity at `p − 1`: `E_{p−1}² < E_{p−2} E_p`
  have h := sq_re_expIntegralE_ofReal_lt (p - 1) hx
  push_cast at h
  rw [sub_add_cancel] at h
  nlinarith

end TauCeti
