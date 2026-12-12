/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.BernoulliKernel
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.InvSubOne
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The smoothed Mellin kernel `1 / (exp t - 1) - a / (exp (a t) - 1)`

For a real parameter `a`, the smoothed kernel `h_a` is the divided difference at `0` of
`t ↦ β(t) - β(a t)`, where `β(t) = t / (exp t - 1)` is the Bernoulli kernel. Away from `0` and
for `a ≠ 0` it is `1 / (exp t - 1) - a / (exp (a t) - 1)`, and `h_a(0) = (a - 1) / 2`. The divided
difference makes `h_a(t)` real analytic jointly in `a` and `t`, including at `a = 0` and `t = 0`.

Each kernel `1 / (exp t - 1)` alone has a pole at `t = 0`, whose Mellin transform gives the pole of
`Γ(s) ζ(s)` at `s = 1`. The difference `h_a` is smooth at `0`, which removes that pole: for `a > 0`
its normalized Mellin continuation `M(h_a, s) / Γ(s)` is the entire function equal to
`(1 - a ^ (1 - s)) ζ(s)` for `s ≠ 1`, with removable value `log a` at `s = 1`. Its value at `-n`
is `(-1)ⁿ (1 - a ^ (n + 1)) B_{n + 1} / (n + 1)`, with `B₁ = -1/2`; these are the moments of the
`p`-adic measures that interpolate the values of `ζ` at the negative integers.

The Mellin continuation uses the factor `a ^ (1 - s)`, while the derivatives at `0` carry
`a ^ (n + 1)`. The cocycle `h_{ab}(t) = h_a(t) + a h_b(a t)` holds for all real `a` and `b`.

## Main definitions

* `TauCeti.smoothedMellinKernel`: the kernel `h_a(t)`.

## Main results

* `TauCeti.smoothedMellinKernel_zero`, `TauCeti.smoothedMellinKernel_of_mul_ne_zero`: its values.
* `TauCeti.smoothedMellinKernel_mul`: the cocycle `h_{ab}(t) = h_a(t) + a h_b(a t)`.
* `TauCeti.analyticOnNhd_uncurry_smoothedMellinKernel`: `h_a(t)` is real analytic in `(a, t)`.
* `TauCeti.iteratedDeriv_smoothedMellinKernel_zero`:
  `h_a⁽ⁿ⁾(0) = (1 - a ^ (n + 1)) B_{n + 1} / (n + 1)`.
* `TauCeti.isBigO_iteratedDeriv_smoothedMellinKernel`: for `a > 0` every derivative of `h_a` is
  `O(exp (-c t))` as `t → ∞`, for every `c < min 1 a`.
* `TauCeti.mellin_smoothedMellinKernel`: `M(h_a, s) = (1 - a ^ (1 - s)) Γ(s) ζ(s)` for `Re s > 0`,
  `s ≠ 1`.
* `TauCeti.normalizedMellinContinuation_smoothedMellinKernel_of_ne_one`,
  `TauCeti.normalizedMellinContinuation_smoothedMellinKernel_one`,
  `TauCeti.normalizedMellinContinuation_smoothedMellinKernel_neg_nat`: the values of the
  normalized Mellin continuation of `h_a`.
* `TauCeti.smoothedMellinKernel_normalizedMellin`: the existence statement for the entire
  continuation.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory **4** (2025), 101–216, Lemmas 4.2–4.3, after the normalization of Theorem 2.4.
-/

public section

open Filter Asymptotics Set
open scoped Topology

namespace TauCeti

/-- The smoothed Mellin kernel `h_a(t)`: the divided difference at `0` of
`t ↦ β(t) - β(a t)`, for the Bernoulli kernel `β(t) = t / (exp t - 1)`. Away from `0` and for
`a ≠ 0` it is `1 / (exp t - 1) - a / (exp (a t) - 1)`, and `h_a(0) = (a - 1) / 2`. -/
noncomputable def smoothedMellinKernel (a t : ℝ) : ℝ :=
  dslope (fun t ↦ bernoulliKernel t - bernoulliKernel (a * t)) 0 t

theorem smoothedMellinKernel_def (a t : ℝ) :
    smoothedMellinKernel a t = dslope (fun t ↦ bernoulliKernel t - bernoulliKernel (a * t)) 0 t :=
  (rfl)

/-- The defining identity `t h_a(t) = β(t) - β(a t)`, valid for every real `t`, including `0`. -/
@[simp]
theorem mul_smoothedMellinKernel (a t : ℝ) :
    t * smoothedMellinKernel a t = bernoulliKernel t - bernoulliKernel (a * t) := by
  rw [smoothedMellinKernel_def]
  simpa using sub_smul_dslope (fun t ↦ bernoulliKernel t - bernoulliKernel (a * t)) 0 t

/-- Away from `0`, `h_a(t) = (β(t) - β(a t)) / t`. -/
theorem smoothedMellinKernel_of_ne_zero (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    smoothedMellinKernel a t = (bernoulliKernel t - bernoulliKernel (a * t)) / t := by
  rw [eq_div_iff ht, mul_comm, mul_smoothedMellinKernel]

/-- The smoothed kernel in terms of the divided difference `D = dslope β 0` of the Bernoulli kernel:
`h_a(t) = D(t) - a D(a t)`. -/
theorem smoothedMellinKernel_eq_dslope (a t : ℝ) :
    smoothedMellinKernel a t =
      dslope bernoulliKernel 0 t - a * dslope bernoulliKernel 0 (a * t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hβ : HasDerivAt bernoulliKernel (deriv bernoulliKernel 0) 0 :=
      ((contDiff_bernoulliKernel (n := 1)).differentiable one_ne_zero 0).hasDerivAt
    have hβa : HasDerivAt (fun t ↦ bernoulliKernel (a * t)) (deriv bernoulliKernel 0 * (a * 1)) 0 :=
      hβ.comp_of_eq 0 ((hasDerivAt_id' 0).const_mul a) (by simp)
    rw [smoothedMellinKernel_def, mul_zero, dslope_same, dslope_same, (hβ.fun_sub hβa).deriv]
    ring
  · rw [smoothedMellinKernel_of_ne_zero a ht, div_eq_iff ht]
    have h₁ := sub_smul_dslope bernoulliKernel 0 t
    have h₂ := sub_smul_dslope bernoulliKernel 0 (a * t)
    simp only [sub_zero, smul_eq_mul] at h₁ h₂
    linear_combination h₂ - h₁

/-- The smoothed kernel has value `(a - 1) / 2` at its removable point. -/
@[simp]
theorem smoothedMellinKernel_zero (a : ℝ) : smoothedMellinKernel a 0 = (a - 1) / 2 := by
  rw [smoothedMellinKernel_eq_dslope, mul_zero, dslope_same, ← iteratedDeriv_one,
    iteratedDeriv_bernoulliKernel_zero, bernoulli_one]
  push_cast
  ring

/-- Away from `0` and for `a ≠ 0`, `h_a(t) = 1 / (exp t - 1) - a / (exp (a t) - 1)`. -/
theorem smoothedMellinKernel_of_mul_ne_zero {a t : ℝ} (h : a * t ≠ 0) :
    smoothedMellinKernel a t = 1 / (Real.exp t - 1) - a / (Real.exp (a * t) - 1) := by
  have ht : t ≠ 0 := right_ne_zero_of_mul h
  rw [smoothedMellinKernel_of_ne_zero a ht, bernoulliKernel_of_ne_zero ht,
    bernoulliKernel_of_ne_zero h]
  field_simp [Real.exp_sub_one_ne_zero ht, Real.exp_sub_one_ne_zero h]

/-- The smoothed kernel as a piecewise expression. -/
theorem smoothedMellinKernel_eq_ite (a t : ℝ) :
    smoothedMellinKernel a t =
      if t = 0 then (a - 1) / 2 else (bernoulliKernel t - bernoulliKernel (a * t)) / t := by
  split_ifs with ht
  · rw [ht, smoothedMellinKernel_zero]
  · exact smoothedMellinKernel_of_ne_zero a ht

/-- The kernel with parameter `1` vanishes. -/
@[simp]
theorem smoothedMellinKernel_one (t : ℝ) : smoothedMellinKernel 1 t = 0 := by
  simp [smoothedMellinKernel_eq_dslope]

/-- **The cocycle relation** `h_{ab}(t) = h_a(t) + a h_b(a t)`, for all real `a`, `b` and `t`. -/
theorem smoothedMellinKernel_mul (a b t : ℝ) :
    smoothedMellinKernel (a * b) t =
      smoothedMellinKernel a t + a * smoothedMellinKernel b (a * t) := by
  simp only [smoothedMellinKernel_eq_dslope, mul_assoc, mul_left_comm b a t]
  ring

/-- The smoothed kernel `h_a(t)` is real analytic jointly in the parameter `a` and the variable
`t`. -/
theorem analyticOnNhd_uncurry_smoothedMellinKernel :
    AnalyticOnNhd ℝ (Function.uncurry smoothedMellinKernel) univ := by
  have hD (x : ℝ) : AnalyticAt ℝ (dslope bernoulliKernel 0) x :=
    analyticOnNhd_bernoulliKernel.dslope 0 x trivial
  have heq : Function.uncurry smoothedMellinKernel = fun p : ℝ × ℝ ↦
      dslope bernoulliKernel 0 p.2 - p.1 * dslope bernoulliKernel 0 (p.1 * p.2) :=
    funext fun p ↦ smoothedMellinKernel_eq_dslope p.1 p.2
  rw [heq]
  exact fun p _ ↦ ((hD p.2).comp analyticAt_snd).sub (analyticAt_fst.mul
    ((hD (p.1 * p.2)).comp (f := fun p : ℝ × ℝ ↦ p.1 * p.2) (analyticAt_fst.mul analyticAt_snd)))

/-- For each parameter `a`, the smoothed kernel `h_a` is real analytic on `ℝ`. -/
theorem analyticOnNhd_smoothedMellinKernel (a : ℝ) :
    AnalyticOnNhd ℝ (smoothedMellinKernel a) univ := fun t _ ↦
  (analyticOnNhd_uncurry_smoothedMellinKernel (a, t) trivial).comp
    (analyticAt_const.prod analyticAt_id)

/-- The smoothed kernel is smooth, indeed real analytic (`n = ω`). -/
@[fun_prop]
theorem contDiff_smoothedMellinKernel (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (smoothedMellinKernel a) :=
  (analyticOnNhd_smoothedMellinKernel a).contDiff

/-- The smoothed kernel is continuous. -/
@[fun_prop]
theorem continuous_smoothedMellinKernel (a : ℝ) : Continuous (smoothedMellinKernel a) :=
  (contDiff_smoothedMellinKernel a (n := 0)).continuous

/-- The `n`-th derivative of `t ↦ β(t) - β(a t)` is `β⁽ⁿ⁾(t) - aⁿ β⁽ⁿ⁾(a t)`. -/
private theorem iteratedDeriv_bernoulliKernel_sub_comp_mul (a : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t ↦ bernoulliKernel t - bernoulliKernel (a * t)) =
      fun t ↦ iteratedDeriv n bernoulliKernel t - a ^ n * iteratedDeriv n bernoulliKernel (a * t) :=
  funext fun t ↦ by
    rw [iteratedDeriv_fun_sub (f := bernoulliKernel) (g := fun t ↦ bernoulliKernel (a * t))
      (by fun_prop) (by fun_prop), iteratedDeriv_comp_const_mul contDiff_bernoulliKernel]

/-- The derivatives of the smoothed kernel at `0`:
`h_a⁽ⁿ⁾(0) = (1 - a ^ (n + 1)) B_{n + 1} / (n + 1)`, with `B₁ = -1/2`. -/
@[simp]
theorem iteratedDeriv_smoothedMellinKernel_zero (a : ℝ) (n : ℕ) :
    iteratedDeriv n (smoothedMellinKernel a) 0 =
      (1 - a ^ (n + 1)) * bernoulli (n + 1) / (n + 1) := by
  -- Differentiate `t h_a(t) = β(t) - β(a t)` `n + 1` times at `0`.
  have h := iteratedDeriv_succ_id_smul n (x := 0) (contDiff_smoothedMellinKernel a).contDiffAt
  simp only [smul_eq_mul, mul_smoothedMellinKernel, iteratedDeriv_bernoulliKernel_sub_comp_mul,
    mul_zero, iteratedDeriv_bernoulliKernel_zero, zero_mul, zero_add, nsmul_eq_mul] at h
  rw [eq_div_iff (by positivity)]
  push_cast at h
  linear_combination -h

/-- For `a > 0`, every derivative of the smoothed kernel decays exponentially at `+∞`, with any
rate `c < min 1 a`. -/
theorem isBigO_iteratedDeriv_smoothedMellinKernel {a c : ℝ} (ha : 0 < a) (hc₁ : c < 1)
    (hca : c < a) (n : ℕ) :
    iteratedDeriv n (smoothedMellinKernel a) =O[atTop] fun t ↦ Real.exp (-(c * t)) := by
  -- the derivatives of `t ↦ β(t) - β(a t)` decay at rate `c`
  have hg (n : ℕ) : iteratedDeriv n (fun t ↦ bernoulliKernel t - bernoulliKernel (a * t))
      =O[atTop] fun t ↦ Real.exp (-(c * t)) := by
    have h₂ : (fun t ↦ iteratedDeriv n bernoulliKernel (a * t)) =O[atTop]
        fun t ↦ Real.exp (-(c * t)) := by
      refine ((isBigO_iteratedDeriv_bernoulliKernel n ((div_lt_one ha).2 hca)).comp_tendsto
        (tendsto_id.const_mul_atTop ha)).congr_right fun t ↦ ?_
      simp only [Function.comp_apply, id]
      field_simp
    rw [iteratedDeriv_bernoulliKernel_sub_comp_mul]
    exact (isBigO_iteratedDeriv_bernoulliKernel n hc₁).sub (h₂.const_mul_left _)
  -- if `t F(t)` decays at rate `c`, then so does `F`
  have hdiv {F : ℝ → ℝ} (hF : (fun t ↦ t * F t) =O[atTop] fun t ↦ Real.exp (-(c * t))) :
      F =O[atTop] fun t ↦ Real.exp (-(c * t)) := by
    refine (IsBigO.of_bound 1 ?_).trans hF
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [one_mul, norm_mul, Real.norm_of_nonneg (show 0 ≤ t by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg _) ht
  -- `t h_a⁽ⁿ⁺¹⁾(t) = (β(t) - β(a t))⁽ⁿ⁺¹⁾ - (n + 1) h_a⁽ⁿ⁾(t)`
  induction n with
  | zero => exact hdiv (by simpa using hg 0)
  | succ n ih =>
    refine hdiv (((hg (n + 1)).sub (ih.const_mul_left (n + 1))).congr_left fun t ↦ ?_)
    have h := iteratedDeriv_succ_id_smul n (x := t) (contDiff_smoothedMellinKernel a).contDiffAt
    simp only [smul_eq_mul, mul_smoothedMellinKernel, nsmul_eq_mul] at h
    rw [h]
    push_cast
    ring

/-- For `a > 0`, the smoothed kernel, as a complex function, is smooth with exponentially
decaying derivatives on `[0, ∞)`, so it has a normalized Mellin continuation. -/
theorem isSmoothExpDecay_smoothedMellinKernel {a : ℝ} (ha : 0 < a) :
    IsSmoothExpDecay fun t ↦ (smoothedMellinKernel a t : ℂ) := by
  have hc := lt_min one_pos ha
  refine isSmoothExpDecay_ofReal_of_contDiff (contDiff_smoothedMellinKernel a) fun n ↦
    ⟨min 1 a / 2, half_pos hc, ?_⟩
  simpa only [neg_mul] using isBigO_iteratedDeriv_smoothedMellinKernel (c := min 1 a / 2) ha
    (by linarith [min_le_left 1 a]) (by linarith [min_le_right 1 a]) n

/-- For `a > 0` and `Re s > 1`, the Mellin transform of the smoothed kernel is
`(1 - a ^ (1 - s)) Γ(s) ζ(s)`. -/
private theorem mellin_smoothedMellinKernel_of_one_lt_re {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : 1 < s.re) :
    mellin (fun t ↦ (smoothedMellinKernel a t : ℂ)) s =
      (1 - (a : ℂ) ^ (1 - s)) * (Complex.Gamma s * riemannZeta s) := by
  have hs' : 0 < (s - 1).re := by simp; linarith
  have hβ := isSmoothExpDecay_bernoulliKernel.mellinConvergent 0 hs'
  rw [iteratedDerivWithin_zero] at hβ
  -- `t h_a(t) = β(t) - β(a t)`, so `M(h_a, s) = M(β, s - 1) - M(β(a ·), s - 1)`
  have hfun : (fun t : ℝ ↦ (t : ℂ) ^ (1 : ℂ) • (smoothedMellinKernel a t : ℂ)) =
      fun t ↦ (bernoulliKernel t : ℂ) - (bernoulliKernel (a * t) : ℂ) := funext fun t ↦ by
    rw [Complex.cpow_one, smul_eq_mul, ← Complex.ofReal_mul, mul_smoothedMellinKernel,
      Complex.ofReal_sub]
  have hβa := mellin_comp_mul_left (fun t ↦ (bernoulliKernel t : ℂ)) (s - 1) ha
  have h := mellin_cpow_smul (fun t ↦ (smoothedMellinKernel a t : ℂ)) (s - 1) 1
  rw [sub_add_cancel, hfun, (hasMellin_sub hβ ((MellinConvergent.comp_mul_left ha).2 hβ)).2,
    hβa, mellin_bernoulliKernel hs', sub_add_cancel, smul_eq_mul] at h
  rw [← h, neg_sub]
  ring

/-- Away from `1`, `q(s) ζ₁(s) = (1 - a ^ (1 - s)) ζ(s)` for `q = dslope (s ↦ 1 - a ^ (1 - s)) 1`
and `ζ₁(s) = (s - 1) ζ(s)`. -/
private theorem dslope_mul_riemannZeta₁ (a : ℝ) {s : ℂ} (hs : s ≠ 1) :
    dslope (fun s ↦ 1 - (a : ℂ) ^ (1 - s)) 1 s * riemannZeta₁ s =
      (1 - (a : ℂ) ^ (1 - s)) * riemannZeta s := by
  rw [dslope_of_ne _ hs, slope_def_field, riemannZeta_eq_inv_sub_mul hs]
  simp only [sub_self, Complex.cpow_zero, sub_zero]
  field_simp [sub_ne_zero.2 hs]

/-- The normalized Mellin continuation of the smoothed kernel is `q(s) ζ₁(s)`, where
`q = dslope (s ↦ 1 - a ^ (1 - s)) 1` and `ζ₁(s) = (s - 1) ζ(s)` is Mathlib's `riemannZeta₁`. -/
private theorem normalizedMellinContinuation_smoothedMellinKernel_eq {a : ℝ} (ha : 0 < a) :
    normalizedMellinContinuation (fun t ↦ (smoothedMellinKernel a t : ℂ)) =
      fun s ↦ dslope (fun s ↦ 1 - (a : ℂ) ^ (1 - s)) 1 s * riemannZeta₁ s := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hq : Differentiable ℂ (fun s : ℂ ↦ 1 - (a : ℂ) ^ (1 - s)) := fun s ↦
    (differentiableAt_const _).sub
      ((differentiableAt_const _).sub differentiableAt_id |>.const_cpow (Or.inl ha'))
  have hG : Differentiable ℂ fun s ↦ dslope (fun s ↦ 1 - (a : ℂ) ^ (1 - s)) 1 s * riemannZeta₁ s :=
    (differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hq.differentiableOn)).mul
      differentiable_riemannZeta₁
  have hf := isSmoothExpDecay_smoothedMellinKernel ha
  -- both sides are entire and agree on `Re s > 1`
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      hf.differentiable_normalizedMellinContinuation)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)
  rw [hf.normalizedMellinContinuation_eq_mellin_div (by linarith),
    mellin_smoothedMellinKernel_of_one_lt_re ha hs, dslope_mul_riemannZeta₁ a hs1]
  field_simp

/-- For `a > 0` and `s ≠ 1`, the normalized Mellin continuation of the smoothed kernel is
`(1 - a ^ (1 - s)) ζ(s)`. -/
theorem normalizedMellinContinuation_smoothedMellinKernel_of_ne_one {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : s ≠ 1) :
    normalizedMellinContinuation (fun t ↦ (smoothedMellinKernel a t : ℂ)) s =
      (1 - (a : ℂ) ^ (1 - s)) * riemannZeta s := by
  rw [normalizedMellinContinuation_smoothedMellinKernel_eq ha]
  exact dslope_mul_riemannZeta₁ a hs

/-- For `a > 0`, `0 < Re s` and `s ≠ 1`, the Mellin transform of the smoothed kernel is
`(1 - a ^ (1 - s)) Γ(s) ζ(s)`. At `s = 1` it is `log a` instead
(`TauCeti.normalizedMellinContinuation_smoothedMellinKernel_one`). -/
theorem mellin_smoothedMellinKernel {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    mellin (fun t ↦ (smoothedMellinKernel a t : ℂ)) s =
      (1 - (a : ℂ) ^ (1 - s)) * (Complex.Gamma s * riemannZeta s) := by
  have h := normalizedMellinContinuation_smoothedMellinKernel_of_ne_one ha hs1
  rw [(isSmoothExpDecay_smoothedMellinKernel ha).normalizedMellinContinuation_eq_mellin_div hs,
    div_eq_iff (Complex.Gamma_ne_zero_of_re_pos hs)] at h
  rw [h]
  ring

/-- For `a > 0`, the normalized Mellin continuation of the smoothed kernel has the removable value
`log a` at `s = 1`, where the pole of `ζ` meets the zero of `1 - a ^ (1 - s)`. -/
theorem normalizedMellinContinuation_smoothedMellinKernel_one {a : ℝ} (ha : 0 < a) :
    normalizedMellinContinuation (fun t ↦ (smoothedMellinKernel a t : ℂ)) 1 = Real.log a := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hd :=
    (((hasDerivAt_id' (1 : ℂ)).const_sub 1).const_cpow (c := (a : ℂ)) (Or.inl ha')).const_sub 1
  rw [normalizedMellinContinuation_smoothedMellinKernel_eq ha]
  dsimp only
  rw [dslope_same, riemannZeta₁_one,
    mul_one, hd.deriv, Complex.ofReal_log ha.le]
  simp

/-- For `a > 0`, the normalized Mellin continuation of the smoothed kernel has value
`(-1)ⁿ (1 - a ^ (n + 1)) B_{n + 1} / (n + 1)` at `-n`. -/
theorem normalizedMellinContinuation_smoothedMellinKernel_neg_nat {a : ℝ} (ha : 0 < a) (n : ℕ) :
    normalizedMellinContinuation (fun t ↦ (smoothedMellinKernel a t : ℂ)) (-n) =
      (-1) ^ n * ((1 - (a : ℂ) ^ (n + 1)) * bernoulli (n + 1) / (n + 1)) := by
  rw [(isSmoothExpDecay_smoothedMellinKernel ha).normalizedMellinContinuation_neg_nat,
    iteratedDerivWithin_ofReal_comp,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (contDiff_smoothedMellinKernel a).contDiffAt self_mem_Ici,
    iteratedDeriv_smoothedMellinKernel_zero]
  push_cast
  ring

/-- **The smoothed Mellin continuation.** For `a > 0`, the normalized Mellin transform
`M(h_a, s) / Γ(s)` of the smoothed kernel extends to an entire function, equal to
`(1 - a ^ (1 - s)) ζ(s)` for `s ≠ 1` and to `log a` at `s = 1`. The extension is
`TauCeti.normalizedMellinContinuation` of the kernel. -/
theorem smoothedMellinKernel_normalizedMellin {a : ℝ} (ha : 0 < a) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 0 < s.re →
        F s = mellin (fun t ↦ (smoothedMellinKernel a t : ℂ)) s / Complex.Gamma s) ∧
      (∀ s : ℂ, s ≠ 1 → F s = (1 - (a : ℂ) ^ (1 - s)) * riemannZeta s) ∧
      F 1 = Real.log a :=
  have hf := isSmoothExpDecay_smoothedMellinKernel ha
  ⟨_, hf.differentiable_normalizedMellinContinuation,
    fun _ hs ↦ hf.normalizedMellinContinuation_eq_mellin_div hs,
    fun _ hs ↦ normalizedMellinContinuation_smoothedMellinKernel_of_ne_one ha hs,
    normalizedMellinContinuation_smoothedMellinKernel_one ha⟩

end TauCeti
