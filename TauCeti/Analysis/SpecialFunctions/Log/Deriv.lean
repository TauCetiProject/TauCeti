/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal

/-!
# Differentiation involving the logarithm

For `x ≠ 0`, a function `v ∘ log` is differentiable at `x` exactly when `v` is differentiable at
`log x`, by evenness of `v ∘ log` for `x < 0`.
Where `0 < f ≤ 1`, the gradient of `f = exp (log f)` is at most that of `log f`, and at a zero of
a continuous `f` the derivative of `log f` is `0`, so that `d log f = f⁻¹ df` at every point of
continuity of `f`. Where `g` is differentiable and nonzero,
the chain rule for `log (g ^ 2)` gives `dg = (g / 2) d log (g ^ 2)`.
The derivative of `x / log x ^ n` is also computed wherever `log x ≠ 0`, together with its
real-exponent analogue `x / log x ^ k` wherever `log x > 0`, that of `log x ^ n / x` wherever
`x ≠ 0`, those of `1 / (x log x)` and of `(log x)^{-k}` wherever `log x ≠ 0`, that of
`r ↦ log (c / r)` wherever `c ≠ 0` and `r ≠ 0`, and the higher derivatives
`iteratedDeriv k Real.log` for `k ≥ 1`, together with those of `-log t`, of `-log (1 - t)` and,
of order `k + 1`, of `t ^ k log t` and of `t ^ r (log t + c)` for real `r`.

## Main results

* `TauCeti.differentiableAt_comp_log_iff`: differentiability of `v ∘ log` at `x ≠ 0` is
  differentiability of `v` at `log x`.
* `TauCeti.mul_deriv_comp_log`: under `x = e^y` the operator `x d/dx` is `d/dy`.
* `TauCeti.norm_fderiv_le_norm_fderiv_log`: where `f z ≠ 0` and `|f z| ≤ 1`, `‖∇ f‖ ≤ ‖∇ log f‖`.
* `TauCeti.fderiv_log_comp_eq_zero_of_continuousAt`: where `f` is continuous with `f z = 0`,
  `∇ log f (z) = 0`.
* `TauCeti.fderiv_log_comp_of_continuousAt`: where `f` is continuous, `d log f = f⁻¹ df`.
* `TauCeti.fderiv_eq_half_smul_fderiv_log_sq`: where `g` is differentiable and nonzero,
  `dg = (g / 2) d log (g ^ 2)`.
* `TauCeti.Real.hasDerivAt_div_log_pow`: the derivative of `x / log x ^ n` for every natural
  exponent, assuming `log x ≠ 0`.
* `TauCeti.Real.hasDerivAt_div_log_rpow`: the derivative of `x / log x ^ k` for every real
  exponent, assuming `log x > 0`.
* `TauCeti.Real.hasDerivAt_log_pow_div`: the derivative of `log x ^ n / x` for every natural
  exponent, assuming `x ≠ 0`.
* `TauCeti.Real.hasDerivAt_inv_div_log`: the derivative `-(1 + log x) / (x log x)²` of
  `1 / (x log x)`, assuming `log x ≠ 0`.
* `TauCeti.Real.hasDerivAt_inv_log_pow`: the derivative `-k / (x log^{k+1} x)` of
  `(log x)^{-k}`, assuming `log x ≠ 0`.
* `Real.hasDerivAt_log_const_div`: the derivative of `log (c / r)` is `-r⁻¹`.
* `Real.iteratedDeriv_log`: for `k ≥ 1`, `iteratedDeriv k log x = (-1)^(k-1) (k-1)! / x^k`.
* `Real.iteratedDeriv_neg_log`, `Real.iteratedDeriv_neg_log_one_sub`: for `k ≥ 1`, the `k`-th
  derivatives of `-log t` and of `-log (1 - t)` are `(-1)^k (k-1)! / t^k` and `(k-1)! / (1 - t)^k`.
* `Real.iteratedDeriv_succ_pow_mul_log`: the derivative of order `k + 1` of `t ^ k log t` is
  `k! / t`.
* `Real.iteratedDeriv_succ_rpow_mul_log_add_const`: the derivative of order `n + 1` of
  `t ^ r (log t + c)`, for real `r` and `t ≠ 0`.
* `Real.contDiffAt_neg_log_one_sub`, `Real.deriv_neg_log_one_sub`: `-log (1 - t)` is smooth away
  from `t = 1`, with derivative `(1 - t)⁻¹`.

The reciprocal-log-power derivative is adapted from the Ramanujan estimates in the
[PrimeNumberTheoremAnd project][PNTLogPower].

[PNTLogPower]: https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/dc6e36e/PrimeNumberTheoremAnd/IEANTN/Ramanujan/Ramanujan.lean
-/

public section

open Real Filter Topology
open scoped ContDiff Nat

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E} {x : ℝ}

/-- For `x ≠ 0`, `v ∘ log` is differentiable at `x` exactly when `v` is differentiable at `log x`.
For `x < 0` this uses that `v ∘ log` is even. -/
@[simp]
theorem differentiableAt_comp_log_iff (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ v (log x)) x ↔ DifferentiableAt ℝ v (log x) := by
  refine ⟨fun h ↦ ?_, fun hv ↦ hv.comp x (differentiableAt_log hx)⟩
  have hg : DifferentiableAt ℝ (fun x ↦ v (log x)) (exp (log x)) := by
    rw [exp_log_eq_abs hx]
    rcases hx.lt_or_gt with hneg | hpos
    · rw [abs_of_neg hneg]
      have h' : DifferentiableAt ℝ (fun x ↦ v (log x)) (-(-x)) := by simpa using h
      exact (h'.comp (-x) differentiableAt_id.neg).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [log_neg_eq_log])
    · rwa [abs_of_pos hpos]
  exact (hg.comp (log x) differentiableAt_exp).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [log_exp])

section

variable {v : ℝ → ℝ} {x : ℝ}

/-- Under the change of variables `x = e^y` the operator `x d/dx` is `d/dy`:
`x (v ∘ log)'(x) = v'(log x)` for `x ≠ 0`. If `v` is not differentiable at `log x`, then `v ∘ log`
is not differentiable at `x` either, and both sides are `0`. -/
theorem mul_deriv_comp_log (hx : x ≠ 0) :
    x * deriv (fun x ↦ v (log x)) x = deriv v (log x) := by
  by_cases hv : DifferentiableAt ℝ v (log x)
  · have h : HasDerivAt (fun x ↦ v (log x)) (deriv v (log x) * x⁻¹) x :=
      hv.hasDerivAt.comp x (hasDerivAt_log hx)
    rw [h.deriv]
    field_simp
  · rw [deriv_zero_of_not_differentiableAt hv,
      deriv_zero_of_not_differentiableAt (mt (differentiableAt_comp_log_iff hx).1 hv), mul_zero]

end

/-- Where `f z ≠ 0` and `|f z| ≤ 1`, the gradient of `f` is at most the gradient of `log f`, since
`∇ f = f ∇ log f`. If `f` is not differentiable at `z`, then `fderiv ℝ f z = 0`. -/
theorem norm_fderiv_le_norm_fderiv_log (f : E → ℝ) (z : E) (h₀ : f z ≠ 0) (h₁ : |f z| ≤ 1) :
    ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ (fun w ↦ log (f w)) z‖ := by
  by_cases hf : DifferentiableAt ℝ f z
  · rw [(hf.hasFDerivAt.log h₀).fderiv, norm_smul, norm_inv, Real.norm_eq_abs,
      le_inv_mul_iff₀ (abs_pos.2 h₀)]
    exact mul_le_of_le_one_left (norm_nonneg _) h₁
  · rw [fderiv_zero_of_not_differentiableAt hf, norm_zero]
    exact norm_nonneg _

/-- If `f` is continuous at `z` with `f z = 0`, then `log ∘ f` has derivative `0` at `z`: either it
is not differentiable there, or it is continuous at `z` with value `log 0 = 0`, which forces
`f = 0` near `z` since `log |f|` tends to `-∞` along the points where `f ≠ 0`. -/
theorem fderiv_log_comp_eq_zero_of_continuousAt {f : E → ℝ} {z : E} (hf : ContinuousAt f z)
    (hz : f z = 0) : fderiv ℝ (fun y ↦ log (f y)) z = 0 := by
  by_cases hd : DifferentiableAt ℝ (fun y ↦ log (f y)) z
  swap
  · exact fderiv_zero_of_not_differentiableAt hd
  have hc : Tendsto (fun y ↦ log (f y)) (𝓝 z) (𝓝 0) := by
    simpa [hz] using hd.continuousAt.tendsto
  have hf0 : Tendsto f (𝓝 z) (𝓝 0) := by simpa [hz] using hf.tendsto
  have h0 : (fun y ↦ log (f y)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hc.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos),
      hf0.eventually (Ioo_mem_nhds (neg_lt_zero.2 (exp_pos (-1))) (exp_pos (-1)))]
      with y (hy : log (f y) ∈ Set.Ioo (-1) 1) (hy' : f y ∈ Set.Ioo (-exp (-1)) (exp (-1)))
    by_contra hne
    have hfy : f y ≠ 0 := fun h ↦ hne (by simp [h])
    have : log |f y| < -1 := by
      rw [log_lt_iff_lt_exp (abs_pos.2 hfy)]
      exact abs_lt.2 hy'
    rw [log_abs] at this
    exact lt_irrefl _ (this.trans hy.1)
  exact h0.fderiv_eq.trans (fderiv_const_apply 0)

/-- **The chain rule for `log f` at a point of continuity of `f`**: `d log f = f⁻¹ df`, with no
differentiability assumption. Where `f` vanishes, both sides are `0`
(`TauCeti.fderiv_log_comp_eq_zero_of_continuousAt`); where `f` is nonzero but not differentiable,
`log f` is not differentiable either, since `f = ± exp (log f)` near the point. -/
theorem fderiv_log_comp_of_continuousAt {f : E → ℝ} {z : E} (hf : ContinuousAt f z) :
    fderiv ℝ (fun y ↦ log (f y)) z = (f z)⁻¹ • fderiv ℝ f z := by
  rcases eq_or_ne (f z) 0 with hz | hz
  · rw [fderiv_log_comp_eq_zero_of_continuousAt hf hz, hz, inv_zero, zero_smul]
  by_cases hd : DifferentiableAt ℝ f z
  · exact (hd.hasFDerivAt.log hz).fderiv
  have hl : ¬ DifferentiableAt ℝ (fun y ↦ log (f y)) z := fun hl ↦ hd <| by
    rcases hz.lt_or_gt with hneg | hpos
    · refine hl.exp.neg.congr_of_eventuallyEq ?_
      filter_upwards [hf.eventually (gt_mem_nhds hneg)] with y hy
      rw [Pi.neg_apply, exp_log_eq_abs hy.ne, abs_of_neg hy, neg_neg]
    · refine hl.exp.congr_of_eventuallyEq ?_
      filter_upwards [hf.eventually (lt_mem_nhds hpos)] with y hy
      rw [exp_log hy]
  rw [fderiv_zero_of_not_differentiableAt hl, fderiv_zero_of_not_differentiableAt hd, smul_zero]

/-- `dg = (g / 2) d log (g ^ 2)` where `g` is differentiable and nonzero, by the chain rule for
`log (g ^ 2)`. -/
theorem fderiv_eq_half_smul_fderiv_log_sq {g : E → ℝ} {w : E} (hd : DifferentiableAt ℝ g w)
    (hw : g w ≠ 0) : fderiv ℝ g w = (g w / 2) • fderiv ℝ (fun w ↦ log (g w ^ 2)) w := by
  rw [((hd.hasFDerivAt.pow 2).log (pow_ne_zero 2 hw)).fderiv]
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

end TauCeti

namespace TauCeti.Real

/-- The derivative of `t ↦ t / log t ^ n` wherever `log t ≠ 0`, for every natural exponent. -/
theorem hasDerivAt_div_log_pow (n : ℕ) {t : ℝ} (ht : Real.log t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ u / Real.log u ^ n)
      ((Real.log t ^ n)⁻¹ - (n : ℝ) * (Real.log t ^ (n + 1))⁻¹) t := by
  have ht₀ : t ≠ 0 := by
    intro h
    exact ht (by simp [h])
  cases n with
  | zero =>
      simpa only [pow_zero, inv_one, Nat.cast_zero, zero_mul, sub_zero, div_one] using
        hasDerivAt_id' t
  | succ n =>
      have hd := (hasDerivAt_id' t).div ((Real.hasDerivAt_log ht₀).pow (n + 1))
        (pow_ne_zero _ ht)
      apply hd.congr_deriv
      simp only [Pi.pow_apply, Nat.add_one_sub_one, one_mul]
      field_simp [pow_succ, ht, ht₀]
      ring

/-- The derivative of `t ↦ t / log t ^ k` wherever `log t > 0`, for every real exponent `k`. -/
theorem hasDerivAt_div_log_rpow (k : ℝ) {t : ℝ} (ht : 0 < log t) :
    HasDerivAt (fun u : ℝ ↦ u / log u ^ k)
      ((log t ^ k)⁻¹ - k * (log t ^ (k + 1))⁻¹) t := by
  have ht₀ : t ≠ 0 := by
    intro h
    simp [h] at ht
  have hpow :
      HasDerivAt (fun u : ℝ ↦ log u ^ k) (k * log t ^ (k - 1) * t⁻¹) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_rpow_const (x := log t) (p := k) (Or.inl ht.ne')).comp t (hasDerivAt_log ht₀)
  have hd := (hasDerivAt_id' t).div hpow (rpow_pos_of_pos ht k).ne'
  refine hd.congr_deriv ?_
  have hrpow_pos : 0 < log t ^ k := rpow_pos_of_pos ht k
  have hadd : log t ^ (k + 1) = log t ^ k * log t := by
    rw [rpow_add ht, rpow_one]
  have hsub : log t ^ (k - 1) * log t = log t ^ k := by
    rw [← rpow_add_one ht.ne', sub_add_cancel]
  rw [hadd]
  have hlne : log t ≠ 0 := ht.ne'
  field_simp [ht₀, hrpow_pos.ne', hlne]
  linear_combination -k * hsub

/-- The derivative of `t ↦ log t ^ j / t` wherever `t ≠ 0`, for every natural exponent. -/
theorem hasDerivAt_log_pow_div (j : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ Real.log u ^ j / u)
      ((j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2) t := by
  refine (((Real.hasDerivAt_log ht).pow j).div (hasDerivAt_id t) ht).congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp

/-- The derivative of `t ↦ 1 / (t log t)` is `-(1 + log t) / (t log t)²` wherever
`log t ≠ 0`. -/
theorem hasDerivAt_inv_div_log {t : ℝ} (ht : Real.log t ≠ 0) :
    HasDerivAt (fun u ↦ u⁻¹ / Real.log u) (-((1 + Real.log t) / (t * Real.log t) ^ 2)) t := by
  have ht₀ : t ≠ 0 := by
    intro h
    exact ht (by simp [h])
  convert (hasDerivAt_inv ht₀).div (Real.hasDerivAt_log ht₀) ht using 1
  field_simp
  ring

/-- The derivative of `t ↦ (log t)^{-k}` is `-k / (t log^{k+1} t)` wherever `log t ≠ 0`. -/
theorem hasDerivAt_inv_log_pow (k : ℕ) {t : ℝ} (ht : Real.log t ≠ 0) :
    HasDerivAt (fun u ↦ (Real.log u ^ k)⁻¹) (-(k / (t * Real.log t ^ (k + 1)))) t := by
  have ht₀ : t ≠ 0 := by
    intro h
    exact ht (by simp [h])
  refine (((Real.hasDerivAt_log ht₀).pow k).inv (pow_ne_zero k ht)).congr_deriv ?_
  rcases k with _ | k
  · simp
  · simp only [Pi.pow_apply, Nat.add_sub_cancel]
    field_simp
    ring

end TauCeti.Real

namespace Real

/-- The derivative of the real logarithm translated by `a`, on either side of `a`. -/
theorem hasDerivAt_log_shift {r a : ℝ} (h : r ≠ a) :
    HasDerivAt (fun x => log (x - a)) (1 / (r - a)) r :=
  ((hasDerivAt_id' r).sub_const a).log (sub_ne_zero.mpr h)

/-- The derivative of `r ↦ log (c / r)` is `-r⁻¹`, for `c ≠ 0` and `r ≠ 0`. -/
theorem hasDerivAt_log_const_div {c r : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => log (c / s)) (-r⁻¹) r := by
  have hdiv : HasDerivAt (fun s : ℝ => c / s) (-(c / r ^ 2)) r := by
    simpa only [div_eq_mul_inv, neg_mul_eq_mul_neg, ← inv_pow] using
      (hasDerivAt_inv hr).const_mul c
  refine (hdiv.log (div_ne_zero hc hr)).congr_deriv ?_
  field_simp

/-- For `k ≥ 1`, the `k`-th derivative of `Real.log` at `x` is
`(-1) ^ (k - 1) * (k - 1)! / x ^ k` (at `x = 0` both sides vanish). -/
theorem iteratedDeriv_log {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    iteratedDeriv k log x = (-1 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ) / x ^ k := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk_eq, iteratedDeriv_succ', deriv_log']
  simpa [one_div, Nat.sub_add_cancel hk] using
    TauCeti.iteratedDeriv_const_div (k - 1) (1 : ℝ) x

/-- For `k ≥ 1`, the `k`-th derivative of `t ↦ -log t` at `x` is `(-1) ^ k * (k - 1)! / x ^ k` (at
`x = 0` both sides vanish). -/
theorem iteratedDeriv_neg_log {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    iteratedDeriv k (fun t ↦ -log t) x = (-1 : ℝ) ^ k * ((k - 1)! : ℝ) / x ^ k := by
  rw [iteratedDeriv_fun_neg, iteratedDeriv_log hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- The derivative of order `k + 1` of `t ↦ t ^ k * log t` is `k! / t`, also at `t = 0`, where both
sides are `0` by convention. -/
theorem iteratedDeriv_succ_pow_mul_log (k : ℕ) (t : ℝ) :
    iteratedDeriv (k + 1) (fun t ↦ t ^ k * log t) t = k.factorial / t := by
  obtain rfl | ht := eq_or_ne t 0
  · -- At `0`, the derivative of odd order of an even function, or of even order of an odd one.
    have hneg : (fun t : ℝ ↦ (-t) ^ k * log (-t)) =
        fun t ↦ (-1) ^ k * (t ^ k * log t) := by
      ext t
      rw [neg_pow, log_neg_eq_log, mul_assoc]
    have h := iteratedDeriv_comp_neg (k + 1) (fun t : ℝ ↦ t ^ k * log t) 0
    rw [hneg, iteratedDeriv_const_mul_field, pow_succ, neg_zero, smul_eq_mul] at h
    obtain h1 | h1 := neg_one_pow_eq_or ℝ k <;> rw [h1] at h <;> rw [div_zero] <;> linarith
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hev : deriv (fun t ↦ t ^ (k + 1) * log t) =ᶠ[𝓝 t]
        fun t ↦ (k + 1) * (t ^ k * log t) + t ^ k := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      rw [((hasDerivAt_pow (k + 1) s).fun_mul (hasDerivAt_log hs)).deriv]
      field_simp
      simp
      ring
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_fun_add,
      iteratedDeriv_const_mul_field, ih _ ht]
    · simp [iteratedDeriv_pow, Nat.descFactorial_succ, Nat.factorial_succ, mul_div_assoc]
    · exact contDiffAt_const.mul ((contDiffAt_id.pow k).mul (contDiffAt_log.2 ht))
    · exact contDiffAt_id.pow k

/-- The derivative of order `n + 1` of `t ^ r (log t + c)` at `x ≠ 0`, for real `r` and `c`:
`x^(r - n - 1) (r^{(n+1)} (log x + c) + ∑_{j ≤ n} C(n + 1, j) r^{(j)} (-1)^(n - j) (n - j)!)`, where
`r^{(j)} = r (r - 1) ⋯ (r - j + 1)` is the falling factorial `(descPochhammer ℝ j).eval r`. -/
theorem iteratedDeriv_succ_rpow_mul_log_add_const (r c : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv (n + 1) (fun t ↦ t ^ r * (log t + c)) x =
      x ^ (r - (n + 1)) * ((descPochhammer ℝ (n + 1)).eval r * (log x + c) +
        ∑ j ∈ Finset.range (n + 1), (n + 1).choose j * (descPochhammer ℝ j).eval r *
          ((-1) ^ (n - j) * (n - j).factorial)) := by
  rw [iteratedDeriv_fun_mul (contDiffAt_rpow_const_of_ne hx)
    ((contDiffAt_log.2 hx).add contDiffAt_const), Finset.sum_range_succ, add_comm, mul_add,
    Finset.mul_sum]
  simp only [iteratedDeriv_eq_iterate, iter_deriv_rpow_const]
  congr 1
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Function.iterate_zero, id]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlog : deriv^[n + 1 - j] (fun t ↦ log t + c) x =
        (-1) ^ (n - j) * (n - j).factorial / x ^ (n - j + 1) := by
      rw [Nat.sub_add_comm hjn, Function.iterate_succ_apply, deriv_add_const',
        ← Function.iterate_succ_apply, ← iteratedDeriv_eq_iterate,
        iteratedDeriv_log (Nat.le_add_left 1 _), Nat.add_sub_cancel]
    have hexp : r - j = r - (n + 1) + ((n - j + 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hjn]
      ring
    rw [hlog, hexp, rpow_add_natCast hx]
    field_simp

/-- For `k ≥ 1`, the `k`-th derivative of `t ↦ -log (1 - t)` at `t` is `(k - 1)! / (1 - t) ^ k`
(at `t = 1` both sides vanish). -/
theorem iteratedDeriv_neg_log_one_sub {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    iteratedDeriv k (fun t ↦ -log (1 - t)) t = ((k - 1)! : ℝ) / (1 - t) ^ k := by
  simp only [iteratedDeriv_comp_const_sub k (fun t ↦ -log t), smul_eq_mul,
    iteratedDeriv_neg_log hk, ← mul_div_assoc, ← mul_assoc, ← mul_pow]
  norm_num

/-- The derivative of `t ↦ -log (1 - t)` at `t` is `(1 - t)⁻¹` (at `t = 1` both sides vanish). -/
theorem deriv_neg_log_one_sub (t : ℝ) : deriv (fun t ↦ -log (1 - t)) t = (1 - t)⁻¹ := by
  simpa using iteratedDeriv_neg_log_one_sub le_rfl t

/-- `t ↦ -log (1 - t)` is smooth away from `t = 1`. -/
theorem contDiffAt_neg_log_one_sub {n : WithTop ℕ∞} {t : ℝ} (ht : t ≠ 1) :
    ContDiffAt ℝ n (fun t ↦ -log (1 - t)) t :=
  ((contDiffAt_const.sub contDiffAt_id).log (sub_ne_zero.2 ht.symm)).neg

end Real
