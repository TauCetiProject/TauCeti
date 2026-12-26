/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Topology.Order.IntermediateValue
import TauCeti.Topology.Order.ProjIcc
import TauCeti.Order.Filter.AtTopBot.Field

/-!
# Scalar differential inequalities on intervals

An integrating factor compares endpoint values from an inequality in the interior. The scalar
function can have either sign or vanish, and its derivative need not extend to the endpoints.
The variable coefficient need only be continuous in the interior and interval integrable;
its values at the endpoints need not agree with its one-sided limits.

The weighted comparison applies to `f' + f / (t - T) + q * f ≥ 0`. It includes `T = a`,
without requiring the singular coefficient at the initial endpoint. This comparison is used
in the finite-start and ancient integrated trace Harnack arguments of Morgan–Tian,
*Ricci Flow and the Poincaré Conjecture* (2007), Theorem 4.40.

The sign-preservation lemma for a scalar linear equation keeps the eigenvalues ordered in
the Hamilton–Ivey reaction estimate from Morgan–Tian, Theorem 4.32.
The zero-energy theorem is a separate consequence requiring no sign condition on its rate.

The quotient comparison works on an open interval whose left endpoint may be singular: it
bounds `G` by `f ∫ g` from `f G' - f' G ≤ f² g` and `G / f → 0` at the left endpoint. This is
the differential inequality of Herbst's argument in the entropy method, Boucheron–Lugosi–Massart,
*Concentration Inequalities* (2013), Lemma 6.25.

## Main results

* `TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg`: lower endpoint comparison.
* `TauCeti.le_mul_exp_integral_of_deriv_le_mul`: upper endpoint comparison.
* `TauCeti.abs_sub_mul_exp_le_of_abs_mul_deriv_add_mul_le`: comparison with a barrier `v` for
  `|ε w' + a w| ≤ ε v' + a v`.
* `TauCeti.abs_le_add_mul_exp_of_abs_mul_deriv_add_mul_le`: the same comparison solved for the
  value of `w` at the left endpoint.
* `TauCeti.exp_neg_integral_div_le`: a bound for the integrating factor from a lower bound on the
  coefficient.
* `TauCeti.le_mul_exp_integral_of_deriv_sq_le`: upper comparison for `Y ≥ 0` from
  `(Y²)' ≤ 2 K Y² + 2 c Y`.
* `IntervalIntegrable.le_mul_exp_integral_of_forall_le_mul_exp_integral`: chaining bounds of the
  form `f t ≤ f t₀ exp (∫_{t₀}^t k)` over steps of fixed length.
* `TauCeti.mul_sub_mul_exp_neg_integral_le_of_deriv_add_div_add_mul_nonneg`: time-weighted bound.
* `TauCeti.le_of_frequently_deriv_add_div_nonneg`: comparison from arbitrarily early origins.
* `TauCeti.eq_zero_on_interval_of_deriv_le_mul`: uniqueness for a nonnegative scalar energy.
* `TauCeti.nonneg_of_hasDerivWithinAt_mul`: nonnegativity along a scalar linear equation
  with continuous coefficient and right derivatives.
* `TauCeti.le_mul_integral_of_differential_ineq`: comparison for the quotient `G / f` with a
  singular left endpoint.
* `TauCeti.isBigO_add_of_mul_rpow_le`: at most linear growth of a nonnegative `F` with
  `c (R + t)^(-1-e) F^(1+e) ≤ F'` for large `t`, where `c, e > 0`.
* `TauCeti.nonpos_of_exp_sub_one_mul_deriv_le_exp_mul`: `G ≤ 0` on all of `ℝ` from
  `G(0) = G'(0) = 0` and `(exp t - 1) G' ≤ exp t G`.

Formalization references: https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.
-/

public section

open Filter Set MeasureTheory
open scoped Asymptotics intervalIntegral Topology

namespace TauCeti

/-- A continuous solution of `d' = c * d` with continuous coefficient and right
derivatives preserves nonnegativity from the left endpoint. -/
theorem nonneg_of_hasDerivWithinAt_mul {d c : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hd : ContinuousOn d (Icc a b)) (hc : ContinuousOn c (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt d (c t * d t) (Ici t) t)
    (hinit : 0 ≤ d a) : 0 ≤ d b := by
  by_contra! hneg
  obtain ⟨t, ht, hzero, _⟩ := hd.neg.exists_last_eq_of_le_of_le hab
    (neg_nonpos.mpr hinit) (neg_pos.mpr hneg).le
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hbound (u : ℝ) (hu : u ∈ Ico t b) : ‖c u * d u‖ ≤ K * ‖d u‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK u (hsub (Ico_subset_Icc_self hu))) (norm_nonneg _)
  have hdt : d t = 0 := neg_eq_zero.mp hzero
  have hdb := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (hd.mono hsub)
    (fun u hu ↦ hderiv u ⟨ht.1.trans hu.1, hu.2⟩) hdt hbound b (right_mem_Icc.2 ht.2)
  exact hneg.ne hdb

/-- An integrating factor gives a lower bound even when `f` vanishes or is negative. -/
theorem mul_exp_neg_integral_le_of_deriv_add_mul_nonneg
    {a b : ℝ} (hab : a ≤ b) {f f' q : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hq : ContinuousOn q (Ioo a b))
    (hqInt : IntervalIntegrable q volume a b)
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ f' t + q t * f t) :
    f a * Real.exp (-(∫ t in a..b, q t)) ≤ f b := by
  let Q : ℝ → ℝ := fun t ↦ ∫ s in a..t, q s
  have hQ : ContinuousOn Q (Icc a b) := by
    simpa only [Q, uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval' hqInt left_mem_uIcc)
  have hQ' (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt Q (q t) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hqInt.mono_set (uIcc_subset_uIcc_left (by
        simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self ht))
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hq t ht
    · exact hq.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hprod (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s ↦ f s * Real.exp (Q s))
        ((f' t + q t * f t) * Real.exp (Q t)) t := by
    convert! (hf' t ht).mul (hQ' t ht).exp using 1
    ring
  have hmono : MonotoneOn (fun t ↦ f t * Real.exp (Q t)) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (hf.mul (Real.continuous_exp.comp_continuousOn hQ))
    · intro t ht
      exact (hprod t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt
    · intro t ht
      exact mul_nonneg (hineq t (by simpa only [interior_Icc] using ht))
        (Real.exp_pos _).le
  -- Divide by the strictly positive factor, without a sign condition on `f`.
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  simpa only [Q, intervalIntegral.integral_same, Real.exp_zero, mul_one] using
    hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- The upper integrating-factor comparison for a signed scalar function. The coefficient
is continuous only in the interior and integrable on the whole interval. -/
theorem le_mul_exp_integral_of_deriv_le_mul
    {a b : ℝ} (hab : a ≤ b) {f f' q : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hq : ContinuousOn q (Ioo a b))
    (hqInt : IntervalIntegrable q volume a b)
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, f' t ≤ q t * f t) :
    f b ≤ f a * Real.exp (∫ t in a..b, q t) := by
  have h := mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hab
    (f := fun t ↦ -f t) (f' := fun t ↦ -f' t) (q := fun t ↦ -q t)
    hf.neg hq.neg hqInt.neg (fun t ht ↦ (hf' t ht).neg)
    (fun t ht ↦ by simpa only [neg_mul_neg, neg_add_eq_sub] using sub_nonneg.mpr (hineq t ht))
  simpa only [intervalIntegral.integral_neg, neg_neg, neg_mul, neg_le_neg_iff] using h

/-- **Comparison with a barrier.** Let `ε > 0` and `p ≤ q`, let `a` be continuous on `(p, q)` and
interval integrable on `[p, q]`, and let `w` and `v` be continuous on `[p, q]` with derivatives `w'`
and `v'` on `(p, q)`. If `|ε w' + a w| ≤ ε v' + a v` on `(p, q)`, then
`|w q - w p E| ≤ v q - v p E` with the integrating factor `E = exp (-(∫ₚ^q a) / ε)`. Neither `w`
nor `v` needs a sign. -/
theorem abs_sub_mul_exp_le_of_abs_mul_deriv_add_mul_le {ε p q : ℝ} (hε : 0 < ε) (hpq : p ≤ q)
    {a w w' v v' : ℝ → ℝ} (hw : ContinuousOn w (Icc p q)) (hv : ContinuousOn v (Icc p q))
    (ha : ContinuousOn a (Ioo p q)) (haInt : IntervalIntegrable a volume p q)
    (hw' : ∀ t ∈ Ioo p q, HasDerivAt w (w' t) t) (hv' : ∀ t ∈ Ioo p q, HasDerivAt v (v' t) t)
    (hle : ∀ t ∈ Ioo p q, |ε * w' t + a t * w t| ≤ ε * v' t + a t * v t) :
    |w q - w p * Real.exp (-(∫ t in p..q, a t) / ε)| ≤
      v q - v p * Real.exp (-(∫ t in p..q, a t) / ε) := by
  have hcmp {s : ℝ} (hs : ∀ y, s * y ≤ |y|) :
      (v p - s * w p) * Real.exp (-(∫ t in p..q, a t) / ε) ≤ v q - s * w q := by
    have h := mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hpq (f := fun t ↦ v t - s * w t)
      (f' := fun t ↦ v' t - s * w' t) (q := fun t ↦ a t / ε) (by fun_prop) (by fun_prop)
      (haInt.div_const ε) (fun t ht ↦ (hv' t ht).sub ((hw' t ht).const_mul s)) fun t ht ↦ by
        have heq : v' t - s * w' t + a t / ε * (v t - s * w t) =
            (ε * v' t + a t * v t - s * (ε * w' t + a t * w t)) / ε := by field_simp; ring
        rw [heq]
        exact div_nonneg (sub_nonneg.2 ((hs _).trans (hle t ht))) hε.le
    rwa [intervalIntegral.integral_div, ← neg_div] at h
  have h1 := hcmp (s := 1) fun y ↦ by simpa using le_abs_self y
  have h2 := hcmp (s := -1) fun y ↦ by simpa using neg_le_abs y
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **Backward comparison with a barrier.** Under the hypotheses of
`abs_sub_mul_exp_le_of_abs_mul_deriv_add_mul_le`, and if moreover `v p ≥ 0`, the value of `w` at
the left endpoint is bounded by `|w p| ≤ (|w q| + v q) exp ((∫ₚ^q a) / ε)`. -/
theorem abs_le_add_mul_exp_of_abs_mul_deriv_add_mul_le {ε p q : ℝ} (hε : 0 < ε) (hpq : p ≤ q)
    {a w w' v v' : ℝ → ℝ} (hw : ContinuousOn w (Icc p q)) (hv : ContinuousOn v (Icc p q))
    (ha : ContinuousOn a (Ioo p q)) (haInt : IntervalIntegrable a volume p q)
    (hw' : ∀ t ∈ Ioo p q, HasDerivAt w (w' t) t) (hv' : ∀ t ∈ Ioo p q, HasDerivAt v (v' t) t)
    (hle : ∀ t ∈ Ioo p q, |ε * w' t + a t * w t| ≤ ε * v' t + a t * v t) (hvp : 0 ≤ v p) :
    |w p| ≤ (|w q| + v q) * Real.exp ((∫ t in p..q, a t) / ε) := by
  have h := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le
    (abs_sub_mul_exp_le_of_abs_mul_deriv_add_mul_le hε hpq hw hv ha haInt hw' hv' hle))
  rw [abs_mul, abs_of_pos (Real.exp_pos _), neg_div, Real.exp_neg] at h
  have hE := Real.exp_pos ((∫ t in p..q, a t) / ε)
  rw [← div_le_iff₀ hE, div_eq_mul_inv]
  nlinarith [mul_nonneg hvp (inv_pos.2 hE).le]

/-- The integrating factor forward in time: if `ε > 0`, `p ≤ q`, `a` is interval integrable on
`[p, q]` and `β ≤ a` on `(p, q)`, then `exp (-(∫ₚ^q a) / ε) ≤ exp (-β (q - p) / ε)`. -/
theorem exp_neg_integral_div_le {ε β p q : ℝ} (hε : 0 < ε) (hpq : p ≤ q) {a : ℝ → ℝ}
    (haInt : IntervalIntegrable a volume p q) (ha : ∀ t ∈ Ioo p q, β ≤ a t) :
    Real.exp (-(∫ t in p..q, a t) / ε) ≤ Real.exp (-β * (q - p) / ε) := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hpq intervalIntegrable_const haInt ha
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  gcongr
  linarith

/-- Freezing the integrating factor: a continuous comparison function `R` with
`R' = (c + ε) exp (∫ₐ K) + R K` stays above `Y` as long as `(Y²)' ≤ 2 K Y² + 2 c Y`. -/
private theorem sq_le_of_deriv_sq_le_aux {a t c ε : ℝ} {Y y' K : ℝ → ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hK : Continuous K) (hK₀ : ∀ τ ∈ Icc a t, 0 ≤ K τ) (hY₀ : ∀ τ ∈ Icc a t, 0 ≤ Y τ)
    (hd : ∀ τ ∈ Icc a t, HasDerivWithinAt (fun τ ↦ Y τ ^ 2) (y' τ) (Icc a t) τ)
    (hle : ∀ τ ∈ Icc a t, y' τ ≤ 2 * K τ * Y τ ^ 2 + 2 * c * Y τ) {τ : ℝ} (hτ : τ ∈ Icc a t) :
    Y τ ^ 2 ≤ ((Y a + ε + (c + ε) * (τ - a)) * Real.exp (∫ σ in a..τ, K σ)) ^ 2 := by
  set R : ℝ → ℝ := fun τ ↦ (Y a + ε + (c + ε) * (τ - a)) * Real.exp (∫ σ in a..τ, K σ)
  have hR (x : ℝ) : HasDerivAt R ((c + ε) * Real.exp (∫ σ in a..x, K σ) + R x * K x) x := by
    have h := ((((hasDerivAt_id x).sub_const a).const_mul (c + ε)).const_add (Y a + ε)).mul
      ((hK.integral_hasStrictDerivAt a x).hasDerivAt.exp)
    convert h using 1 <;> first | rfl | (simp only [R, id]; ring)
  have hexp (x : ℝ) (hx : x ∈ Icc a t) : 1 ≤ Real.exp (∫ σ in a..x, K σ) :=
    Real.one_le_exp (intervalIntegral.integral_nonneg hx.1 fun σ hσ ↦
      hK₀ σ ⟨hσ.1, hσ.2.trans hx.2⟩)
  have hRpos (x : ℝ) (hx : x ∈ Icc a t) : 0 < R x :=
    mul_pos (by nlinarith [hY₀ a (left_mem_Icc.2 (hx.1.trans hx.2)), hx.1])
      (Real.exp_pos _)
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun τ ↦ Y τ ^ 2)
    (B := fun τ ↦ R τ ^ 2) (fun x hx ↦ (hd x hx).continuousWithinAt)
    (fun x hx ↦ (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) ?_
    (Continuous.continuousOn (continuous_iff_continuousAt.2 fun x ↦ ((hR x).pow 2).continuousAt))
    (fun x _ ↦ ((hR x).pow 2).hasDerivWithinAt) (fun x hx hYR ↦ ?_) hτ
  · have hYa := hY₀ a (left_mem_Icc.2 (hτ.1.trans hτ.2))
    simp only [R, sub_self, mul_zero, add_zero, intervalIntegral.integral_same, Real.exp_zero,
      mul_one]
    nlinarith
  · have hx := Ico_subset_Icc_self hx
    have hY : Y x = R x := (sq_eq_sq₀ (hY₀ x hx) (hRpos x hx).le).1 hYR
    have h1 := hexp x hx
    have h2 := hRpos x hx
    have h3 := hle x hx
    rw [hY] at h3
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    nlinarith [mul_pos h2 (by nlinarith : 0 < (c + ε) * Real.exp (∫ σ in a..x, K σ) - c)]

/-- **Comparison for the square of a nonnegative function.** If `Y ≥ 0` on `[a, t]`, `K ≥ 0` is
continuous, `c ≥ 0` and `(Y²)' ≤ 2 K Y² + 2 c Y` within `[a, t]`, then
`Y t ≤ (Y a + c (t - a)) exp (∫ₐᵗ K)`. This is the bound for `Y = ‖w‖` when only the derivative of
`‖w‖²` is available. -/
theorem le_mul_exp_integral_of_deriv_sq_le {a t c : ℝ} (hat : a ≤ t) {Y y' K : ℝ → ℝ}
    (hY₀ : ∀ τ ∈ Icc a t, 0 ≤ Y τ) (hK : ContinuousOn K (Icc a t))
    (hK₀ : ∀ τ ∈ Icc a t, 0 ≤ K τ) (hc : 0 ≤ c)
    (hd : ∀ τ ∈ Icc a t, HasDerivWithinAt (fun τ ↦ Y τ ^ 2) (y' τ) (Icc a t) τ)
    (hle : ∀ τ ∈ Icc a t, y' τ ≤ 2 * K τ * Y τ ^ 2 + 2 * c * Y τ) :
    Y t ≤ (Y a + c * (t - a)) * Real.exp (∫ τ in a..t, K τ) := by
  -- Extend `K` continuously to the whole line.
  obtain ⟨r, hr, hmem, hfix⟩ := exists_continuous_retraction_Icc hat
  have hK' : Continuous fun τ ↦ K (r τ) := hK.comp_continuous hr hmem
  have hint : ∫ τ in a..t, K (r τ) = ∫ τ in a..t, K τ := intervalIntegral.integral_congr
    fun τ hτ ↦ by simp only [hfix (by rwa [uIcc_of_le hat] at hτ)]
  have ht : t ∈ Icc a t := right_mem_Icc.2 hat
  have hYa := hY₀ a (left_mem_Icc.2 hat)
  have hta := sub_nonneg.2 hat
  set e := Real.exp (∫ τ in a..t, K τ)
  have he : 0 < e := Real.exp_pos _
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε := δ / ((1 + (t - a)) * e)
  have hε : 0 < ε := div_pos hδ (mul_pos (by linarith) he)
  have h := sq_le_of_deriv_sq_le_aux hε hc hK' (fun τ hτ ↦ by simpa only [hfix hτ] using hK₀ τ hτ)
    hY₀ hd (fun τ hτ ↦ by simpa only [hfix hτ] using hle τ hτ) ht
  rw [hint] at h
  have h' := (pow_le_pow_iff_left₀ (hY₀ t ht)
    (mul_nonneg (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c + ε) hta]) he.le)
    two_ne_zero).1 h
  calc Y t ≤ (Y a + ε + (c + ε) * (t - a)) * e := h'
    _ = (Y a + c * (t - a)) * e + δ := by
      have h1 : 1 + (t - a) ≠ 0 := by linarith
      simp only [ε]
      field_simp
      ring

/-- **Chaining exponential bounds over steps of fixed length.** Let `k` be interval integrable on
`[a, b]` and `δ > 0`. If `f t ≤ f t₀ exp (∫_{t₀}^t k)` whenever `a ≤ t₀ ≤ t ≤ b` and
`t ≤ t₀ + δ`, then `f t ≤ f a exp (∫ₐᵗ k)` for every `t ∈ [a, b]`. This turns a bound proved only
on short intervals, from every starting time, into a bound on the whole interval. -/
theorem _root_.IntervalIntegrable.le_mul_exp_integral_of_forall_le_mul_exp_integral
    {a b δ : ℝ} {f k : ℝ → ℝ} (hk : IntervalIntegrable k volume a b) (hδ : 0 < δ)
    (h : ∀ t₀ ∈ Icc a b, ∀ t ∈ Icc t₀ b, t ≤ t₀ + δ →
      f t ≤ f t₀ * Real.exp (∫ τ in t₀..t, k τ))
    {t : ℝ} (ht : t ∈ Icc a b) : f t ≤ f a * Real.exp (∫ τ in a..t, k τ) := by
  have hint {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) : IntervalIntegrable k volume c d :=
    hk.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc hd))
  -- By induction on `n`, the bound holds on `[a, min b (a + n δ)]`.
  have hind (n : ℕ) : ∀ t ∈ Icc a b, t ≤ a + n * δ →
      f t ≤ f a * Real.exp (∫ τ in a..t, k τ) := by
    induction n with
    | zero =>
      intro t ht hta
      obtain rfl : t = a := le_antisymm (by simpa using hta) ht.1
      simp
    | succ n ih =>
      intro t ht hta
      rcases le_or_gt t (a + n * δ) with h' | h'
      · exact ih t ht h'
      have ht₀ : a + n * δ ∈ Icc a b :=
        ⟨le_add_of_nonneg_right (by positivity), h'.le.trans ht.2⟩
      have h₁ := h _ ht₀ t ⟨h'.le, ht.2⟩ (by push_cast at hta; linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint (left_mem_Icc.2 (ht.1.trans ht.2)) ht₀) (hint ht₀ ht), Real.exp_add, ← mul_assoc]
      exact h₁.trans (mul_le_mul_of_nonneg_right (ih _ ht₀ le_rfl) (Real.exp_pos _).le)
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - a) / δ)
  exact hind n t ht (by rw [div_le_iff₀ hδ] at hn; linarith)

/-- The finite-start comparison retains the elapsed-time factors at both endpoints. -/
theorem mul_sub_mul_exp_neg_integral_le_of_deriv_add_div_add_mul_nonneg
    {T a b : ℝ} (hTa : T ≤ a) (hab : a ≤ b) {f f' q : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hq : ContinuousOn q (Ioo a b))
    (hqInt : IntervalIntegrable q volume a b)
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ f' t + f t / (t - T) + q t * f t) :
    f a * (a - T) * Real.exp (-(∫ t in a..b, q t)) ≤ f b * (b - T) := by
  apply mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hab
    (hf.mul (continuousOn_id.sub continuousOn_const)) hq hqInt
    (f' := fun t ↦ f' t * (t - T) + f t)
  · intro t ht
    convert! (hf' t ht).mul ((hasDerivAt_id t).sub_const T) using 1
    simp only [id_eq, mul_one]
  · intro t ht
    have htT : 0 < t - T := sub_pos.mpr (hTa.trans_lt ht.1)
    simpa only [Pi.mul_apply, Pi.sub_apply, id_eq, add_mul, div_mul_cancel₀ _ htT.ne',
      mul_assoc] using mul_nonneg (hineq t ht) htT.le

/-- If the time-weighted differential inequality holds for arbitrarily early origins, the
initial value is at most the final value. Time differentiability is needed only in the interior. -/
theorem le_of_frequently_deriv_add_div_nonneg {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hfinite : ∃ᶠ T : ℝ in atBot, ∀ t ∈ Ioo a b, 0 ≤ deriv f t + f t / (t - T)) :
    f a ≤ f b := by
  apply le_of_frequently_mul_sub_le (a := a) (b := b)
  apply (hfinite.and_eventually (eventually_le_atBot a)).mono
  intro T ⟨hT, hTa⟩
  have h := mul_sub_mul_exp_neg_integral_le_of_deriv_add_div_add_mul_nonneg hTa hab
    hf (q := fun _ ↦ 0) continuousOn_const intervalIntegrable_const
    (fun t ht ↦ (hd t ht).hasDerivAt) (fun t ht ↦ by simpa only [zero_mul, add_zero] using hT t ht)
  simpa only [intervalIntegral.integral_zero, neg_zero, Real.exp_zero, mul_one] using h

/-- A nonnegative continuous energy, initially zero and satisfying `E′ ≤ C E`
at interior times, is zero throughout the closed interval. Degenerate and empty
intervals are allowed, and `C` may have either sign. -/
theorem eq_zero_on_interval_of_deriv_le_mul
    {a b C : ℝ} {E : ℝ → ℝ}
    (hE : ContinuousOn E (Icc a b))
    (hEd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ E t)
    (hE0 : E a = 0)
    (hEn : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hE' : ∀ t ∈ Ioo a b, deriv E t ≤ C * E t) :
    EqOn E (fun _ ↦ 0) (Icc a b) := by
  intro t ht
  have hsub : Ioo a t ⊆ Ioo a b := fun s hs ↦ ⟨hs.1, hs.2.trans_le ht.2⟩
  have hle := le_mul_exp_integral_of_deriv_le_mul ht.1
    (hE.mono (Icc_subset_Icc le_rfl ht.2)) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hEd s (hsub hs)).hasDerivAt) (fun s hs ↦ hE' s (hsub hs))
  exact le_antisymm (by simpa only [hE0, zero_mul] using hle) (hEn t ht)

/-- **Comparison lemma for a quotient with a singular left endpoint.** Let `f > 0` and `G` be
differentiable on `(a, b)`, let `g` be continuous on `[a, b)`, and let `G / f → 0` at `a⁺`. If
`f G' - f' G ≤ f² g` on `(a, b)`, then `G x ≤ f x * ∫ y in a..x, g y` for every `x ∈ (a, b)`.
Neither `f` nor `G` needs to be defined at `a`. With `a = 0` and `G` a logarithmic moment
generating function, this solves the differential inequalities of Herbst's argument.

See Boucheron, Lugosi and Massart, *Concentration Inequalities*, Lemma 6.25 (p. 196), which
asks for more smoothness. -/
theorem le_mul_integral_of_differential_ineq {a b : ℝ} {f G g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hfpos : ∀ x ∈ Ioo a b, 0 < f x)
    (hG : DifferentiableOn ℝ G (Ioo a b)) (hg : ContinuousOn g (Ico a b))
    (hlim : Tendsto (fun x ↦ G x / f x) (𝓝[>] a) (𝓝 0))
    (hineq : ∀ x ∈ Ioo a b, f x * deriv G x - deriv f x * G x ≤ f x ^ 2 * g x) :
    ∀ x ∈ Ioo a b, G x ≤ f x * ∫ y in a..x, g y := by
  intro x hx
  -- `ρ = G / f - ∫ g` is antitone on `(a, b)`, and tends to `0` at `a⁺`.
  set ρ : ℝ → ℝ := fun y ↦ G y / f y - ∫ z in a..y, g z with hρ
  have hgInt (y : ℝ) (hy : y ∈ Ioo a b) : IntervalIntegrable g volume a y := by
    refine (hg.mono ?_).intervalIntegrable
    simpa only [uIcc_of_le hy.1.le] using Icc_subset_Ico_right hy.2
  have hderiv (y : ℝ) (hy : y ∈ Ioo a b) :
      HasDerivAt ρ ((deriv G y * f y - G y * deriv f y) / f y ^ 2 - g y) y := by
    have hy' : Ioo a b ∈ 𝓝 y := isOpen_Ioo.mem_nhds hy
    refine ((hG.differentiableAt hy').hasDerivAt.div (hf.differentiableAt hy').hasDerivAt
      (hfpos y hy).ne').sub (intervalIntegral.integral_hasDerivAt_right (hgInt y hy) ?_ ?_)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Ico_self) y hy
    · exact hg.continuousAt (mem_of_superset hy' Ioo_subset_Ico_self)
  have hanti : AntitoneOn ρ (Ioo a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo a b)
      (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hderiv y (by simpa only [interior_Ioo] using hy)).differentiableAt
        |>.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Ioo] at hy
    rw [(hderiv y hy).deriv, sub_nonpos, div_le_iff₀ (pow_pos (hfpos y hy) 2)]
    linarith [hineq y hy]
  have hprim : Tendsto (fun y ↦ ∫ z in a..y, g z) (𝓝[>] a) (𝓝 0) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' (hgInt x hx) left_mem_uIcc
    rw [uIcc_of_le hx.1.le] at hcont
    have := ((hcont a (left_mem_Icc.2 hx.1.le)).mono Ioo_subset_Icc_self).tendsto
    rwa [nhdsWithin_Ioo_eq_nhdsGT hx.1, intervalIntegral.integral_same] at this
  have hρlim : Tendsto ρ (𝓝[>] a) (𝓝 0) := by
    simpa only [sub_zero] using hlim.sub hprim
  have hρx : ρ x ≤ 0 := by
    refine ge_of_tendsto hρlim ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hanti ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2.le
  rw [hρ, sub_nonpos, div_le_iff₀ (hfpos x hx), mul_comm] at hρx
  exact hρx

open Real in
/-- **A two-sided comparison through `0`.** If `G` is differentiable with `G(0) = G'(0) = 0` and
`(exp t - 1) G'(t) ≤ exp t G(t)` for every real `t`, then `G ≤ 0`. This solves the differential
inequality of Herbst's argument for self-bounding functions, Boucheron–Lugosi–Massart,
*Concentration Inequalities* (2013), Theorem 6.12. -/
theorem nonpos_of_exp_sub_one_mul_deriv_le_exp_mul {G : ℝ → ℝ} (hG : Differentiable ℝ G)
    (hG0 : G 0 = 0) (hG'0 : deriv G 0 = 0)
    (hineq : ∀ t, (exp t - 1) * deriv G t ≤ exp t * G t) (t : ℝ) : G t ≤ 0 := by
  -- Apply `le_mul_integral_of_differential_ineq` with `f(t) = exp t - 1` for `t > 0`, and with
  -- `f(u) = 1 - exp (-u)` to `u ↦ G (-u)` for `t < 0`.
  -- `G s / (exp s - 1) → 0` at `0`, since `G s / s → 0` and `(exp s - 1) / s → 1`.
  have hlim : Tendsto (fun s ↦ G s / (exp s - 1)) (𝓝[≠] 0) (𝓝 0) := by
    have h₁ := (hG 0).hasDerivAt.tendsto_slope_zero
    have h₂ := ((hasDerivAt_exp 0).sub_const 1).tendsto_slope_zero
    simp only [zero_add, hG0, sub_zero, exp_zero, sub_self, smul_eq_mul, hG'0] at h₁ h₂
    refine ((h₁.div h₂ one_ne_zero).congr' ?_).trans (by rw [zero_div])
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [Pi.div_apply, mul_div_mul_left _ _ (inv_ne_zero hs)]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hf (u : ℝ) : HasDerivAt (fun u ↦ 1 - exp (-u)) (exp (-u)) u := by
      simpa using ((hasDerivAt_neg u).exp).const_sub 1
    have hlim' : Tendsto (fun u ↦ G (-u) / (1 - exp (-u))) (𝓝[>] 0) (𝓝 0) := by
      have hneg : Tendsto Neg.neg (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left
          nhdsWithin_le_nhds, by
            filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using neg_ne_zero.2 hu.ne'⟩
      have := (hlim.comp hneg).neg
      rw [neg_zero] at this
      refine this.congr fun u ↦ ?_
      simp only [Function.comp_apply]
      rw [← neg_sub, div_neg, neg_neg]
    have := le_mul_integral_of_differential_ineq (b := -t + 1) (G := fun u ↦ G (-u))
      (g := 0) (fun u _ ↦ (hf u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by simpa using exp_lt_one_iff.2 (neg_lt_zero.2 hu.1))
      (hG.comp differentiable_neg).differentiableOn continuousOn_const hlim' (fun u _ ↦ by
          rw [deriv_comp_neg, (hf u).deriv, Pi.zero_apply, mul_zero]
          linarith [hineq (-u)]) (-t) ⟨neg_pos.2 ht, lt_add_one _⟩
    simpa using this
  · exact hG0.le
  · have := le_mul_integral_of_differential_ineq (b := t + 1) (f := fun s ↦ exp s - 1) (g := 0)
      (fun u _ ↦ ((hasDerivAt_exp u).sub_const 1).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by simpa using one_lt_exp_iff.2 hu.1)
      hG.differentiableOn continuousOn_const
      (hlim.mono_left (nhdsWithin_mono _ fun s hs ↦ mem_compl_singleton_iff.2 (mem_Ioi.1 hs).ne'))
      (fun u _ ↦ by
        rw [((hasDerivAt_exp u).sub_const 1).deriv, Pi.zero_apply, mul_zero]
        linarith [hineq u]) t ⟨ht, lt_add_one _⟩
    simpa using this

/-- **Linear growth from a first-order differential inequality.** Let `c, e > 0`. If for large `t`
the function `F` is nonnegative, has derivative `P`, and `c (R + t)^(-1-e) F^(1+e) ≤ P`, then
`F = O(R + t)`. -/
theorem isBigO_add_of_mul_rpow_le {F P : ℝ → ℝ} {R c e : ℝ} (hc : 0 < c) (he : 0 < e)
    (hF : ∀ᶠ t in atTop, HasDerivAt F (P t) t) (hF0 : ∀ᶠ t in atTop, 0 ≤ F t)
    (h : ∀ᶠ t in atTop, c * (R + t) ^ (-1 - e) * F t ^ (1 + e) ≤ P t) :
    F =O[atTop] fun t ↦ R + t := by
  have hRtop : Tendsto (fun t ↦ R + t) atTop atTop := tendsto_atTop_add_const_left _ R tendsto_id
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hF.and (hF0.and (h.and (eventually_gt_atTop (-R)))))
  have hmono : MonotoneOn F (Ici a) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici a) (fun s hs ↦ (ha s hs).1) fun s hs ↦ by
      have hs' := ha s (interior_subset hs)
      exact (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (by linarith [hs'.2.2.2]) _))
        (Real.rpow_nonneg hs'.2.1 _)).trans hs'.2.2.1
  by_cases hFtop : Tendsto F atTop atTop
  swap
  · -- A nondecreasing function which does not tend to `∞` is bounded.
    obtain ⟨M, hM⟩ : ∃ M, ∀ t, a ≤ t → F t ≤ M := by
      by_contra! hbig
      refine hFtop (tendsto_atTop_atTop.2 fun M ↦ ?_)
      obtain ⟨t, ht, htM⟩ := hbig M
      exact ⟨t, fun s hs ↦ htM.le.trans (hmono ht (le_trans ht hs) hs)⟩
    have hbdd : F =O[atTop] fun _ ↦ (1 : ℝ) := .of_bound M <|
      (eventually_ge_atTop a).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (ha t ht).2.1, norm_one, mul_one]
        exact hM t ht
    exact hbdd.trans
      (Asymptotics.isLittleO_const_left.2 (.inr (tendsto_abs_atTop_atTop.comp hRtop))).isBigO
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hF.and (h.and ((eventually_gt_atTop (-R)).and
    (hFtop.eventually_gt_atTop 0))))
  refine .of_bound (c ^ (-e)⁻¹) ((eventually_ge_atTop b).mono fun t hbt ↦ ?_)
  have hR (s : ℝ) (hs : b ≤ s) : 0 < R + s := by linarith [(hb s hs).2.2.1]
  have hpos (s : ℝ) (hs : b ≤ s) : 0 < F s := (hb s hs).2.2.2
  have hG (s : ℝ) (hs : b ≤ s) : HasDerivAt (fun s ↦ F s ^ (-e) - c * (R + s) ^ (-e))
      (P s * -e * F s ^ (-e - 1) - c * (1 * -e * (R + s) ^ (-e - 1))) s :=
    ((hb s hs).1.rpow_const (Or.inl (hpos s hs).ne')).sub
      ((((hasDerivAt_id' s).const_add R).rpow_const (Or.inl (hR s hs).ne')).const_mul c)
  have hlim : Tendsto (fun s ↦ F s ^ (-e) - c * (R + s) ^ (-e)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop he).comp hFtop).sub
      (((tendsto_rpow_neg_atTop he).comp hRtop).const_mul c)
  have h0 := le_of_tendsto_atTop_of_hasDerivAt_nonpos
    (fun s hs ↦ (hG s (hbt.trans hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hG s (hbt.trans hs.le)) hlim fun s hs ↦ by
      have hs' := hbt.trans hs.le
      have hle := mul_le_mul_of_nonneg_right (hb s hs').2.1
        (Real.rpow_nonneg (hpos s hs').le (-e - 1))
      rw [mul_assoc, ← Real.rpow_add (hpos s hs'), show 1 + e + (-e - 1) = 0 by ring,
        Real.rpow_zero, mul_one, show -1 - e = -e - 1 by ring] at hle
      nlinarith
  rw [Real.norm_of_nonneg (hpos t hbt).le, Real.norm_of_nonneg (hR t hbt).le,
    ← Real.rpow_le_rpow_iff_of_neg (mul_pos (by positivity) (hR t hbt)) (hpos t hbt)
      (neg_lt_zero.2 he), Real.mul_rpow (by positivity) (hR t hbt).le,
    Real.rpow_inv_rpow hc.le (neg_ne_zero.mpr he.ne')]
  linarith

end TauCeti
