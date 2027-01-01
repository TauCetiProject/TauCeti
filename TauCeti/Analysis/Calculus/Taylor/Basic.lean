/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.Calculus.IteratedDeriv.Polynomial

/-!
# Taylor polynomials and remainder estimates

Remainder bounds and identities for Mathlib's Taylor polynomials `taylorWithinEval f n s x₀ x`,
including uniform second-order estimates for families whose spatial second derivatives are jointly
continuous on a compact cylinder.
The file provides:

* **The Taylor polynomial as a function.** It depends on the set within which derivatives are
  taken only through the points of the set near the centre, it is smooth, and its derivatives at
  the centre are those of the function.
* **Uniform second-order remainder.** For a compact family of functions C² near a compact
  interval, the second-order Taylor remainder is bounded by `ε * (y - x)²` whenever the increment
  is sufficiently small, uniformly over the parameter and the expansion point. For a single
  function near a compact set, at any order and in any normed space, see
  `TauCeti.Analysis.Calculus.Taylor.UniformOnCompact`.
* **Size of the remainder.** From the Lagrange form of the remainder, if `|f⁽ⁿ⁺¹⁾| ≤ M` between
  `x₀` and `x`, then `|f x - T(x)| ≤ M |x - x₀|ⁿ⁺¹ / (n+1)!`, where `T` is the Taylor polynomial
  of order `n` expanded at `x₀`. The same bound holds in a real normed space, with derivatives
  taken within an interval `[a, b]` and the expansion at `a`. For `f` of
  class `C^(n+1)` within a convex set at `x₀`, the
  remainder is `O((x - x₀)ⁿ⁺¹)` as `x → x₀` within the set, also when `x₀` is only in its closure;
  for `f` of class `C^n` there it is `o((x - x₀)ⁿ)`.
* **Sign of the remainder.** As a function of the expansion point, the derivative of
  `x₀ ↦ taylorWithinEval f n s x₀ x` is `(x - x₀)ⁿ / n! · f⁽ⁿ⁺¹⁾(x₀)`. If `(-1)ⁿ f⁽ⁿ⁺¹⁾ ≥ 0`
  on `(x, y)`, this derivative is nonnegative there, so the Taylor polynomial of order `n`
  expanded at `y` and evaluated at the left endpoint `x` dominates `f x`: the Taylor remainder
  has a sign.
* **Leading coefficient.** A function that is `C^(m+1)` at `0` and `O(hᵐ)` there is
  `hᵐ Φ^(m)(0) / m! + O(h^(m+1))`: its Taylor terms of lower order vanish, by the uniqueness of
  finite power expansions.
* **Derivatives of `f(x) / x`.** By the Leibniz rule and `dᵐ/dxᵐ x⁻¹ = (-1)ᵐ m! x⁻ᵐ⁻¹`,

  `dⁿ/dtⁿ (f(t) / t) = (-1)ⁿ n! t⁻ⁿ⁻¹ · Σ_{k ≤ n} f⁽ᵏ⁾(t) (0 - t)ᵏ / k!`,

  the last factor being the Taylor polynomial of order `n` of `f` expanded at `t` and evaluated
  at `0`.

The last two combined show that the iterated derivatives of `f(t) / t` alternate in sign whenever
`f` is nonnegative and the derivatives of `f'` alternate in sign — the statement that a Bernstein
function divided by its parameter is completely monotone.

## Main declarations

* `TauCeti.taylorWithinEval_congr_set`: the Taylor polynomial at `x₀` depends only on the germ at
  `x₀` of the set within which the derivatives are taken.
* `TauCeti.contDiff_taylorWithinEval`: the Taylor polynomial is a smooth function.
* `TauCeti.iteratedDerivWithin_taylorWithinEval_self`: the Taylor polynomial of order `n` has the
  same derivatives of order at most `n` at `x₀` as the function.
* `TauCeti.taylorWithinEval_univ_two`: the quadratic Taylor polynomial expressed using ordinary
  derivatives.
* `TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le_param`: the uniform quadratic
  remainder estimate for compact parameter families.
* `TauCeti.abs_sub_taylorWithinEval_le`: a bound on the Taylor remainder when the next derivative
  is bounded, with the error proportional to `|x - x₀|^(n+1)`.
* `TauCeti.norm_sub_taylorWithinEval_Icc_le`: if `f`, with values in a real normed space, is
  `C^(n+1)` on `[a, b]` and its `(n+1)`st derivative within `[a, b]` has norm at most `C` there,
  then for `x ∈ [a, b]` the Taylor polynomial of order `n` about `a` approximates `f x` with error
  at most `C * (x - a)^(n+1) / (n+1)!`.
* `TauCeti.norm_sub_sum_range_iteratedDerivWithin_Icc_le`: if `f`, with values in a real normed
  space, is `C^n` on `[a, b]` and its `n`-th derivative within `[a, b]` has norm at most `C`
  there, then for `x ∈ [a, b]` the Taylor terms of order below `n` at `a` approximate `f x` with
  error at most `C * (x - a)^n / n!`, including the case `n = 0`.
* `TauCeti.taylor_isLittleO_of_contDiffWithinAt`: for `f` of class `C^n` within a convex set at
  `x₀` (not necessarily in the set), the Taylor remainder of order `n` is `o((x - x₀)^n)` within the
  set.
* `TauCeti.taylor_isBigO`: for `f` of class `C^(n+1)` within a convex set at `x₀` (not
  necessarily in the set), the Taylor remainder of order `n` is `O((x - x₀)^(n+1))` within the set.
* `TauCeti.le_taylorWithinEval_of_neg_one_pow_mul_iteratedDerivWithin_nonneg`: if
  `(-1)ⁿ f⁽ⁿ⁺¹⁾ ≥ 0` on `(x, y)`, then `f x` is at most the Taylor polynomial of order `n` at `y`,
  evaluated at `x`.
* `TauCeti.isBigO_sub_pow_smul_iteratedDeriv`: a `C^(m+1)` function that is `O(hᵐ)` is
  `hᵐ Φ^(m)(0) / m! + O(h^(m+1))`.
* `TauCeti.iteratedDeriv_div_id`: the formula for the `n`-th derivative of `t ↦ f t / t`.
* `TauCeti.iteratedDerivWithin_taylorWithinEval_add`: the `k`-th derivative of the Taylor
  polynomial of degree `m + k` of `f` is the Taylor polynomial of degree `m` of the `k`-th
  derivative of `f`.
* `TauCeti.contDiff_taylorWithinEval`: a Taylor polynomial is smooth.
* `TauCeti.iteratedDerivWithin_sub_taylorWithinEval_self`,
  `TauCeti.iteratedDerivWithin_succ_sub_taylorWithinEval`: `f` minus its Taylor polynomial of
  degree `n` has vanishing derivatives of order at most `n` at the base point, and the same
  derivative of order `n + 1` as `f`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3 (the quadratic remainder estimate used in Itô's formula).
-/

public section

open Set Filter
open scoped ContDiff Topology Nat

namespace TauCeti

section TaylorPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x₀ : ℝ} {n : ℕ}
  {s t : Set ℝ}

/-- The Taylor polynomial at `x₀` with derivatives taken within a set depends only on the points of
the set near `x₀`, and not on whether `x₀` itself is one of them. -/
theorem taylorWithinEval_congr_set (h : s =ᶠ[𝓝[≠] x₀] t) (f : ℝ → E) (n : ℕ) (x : ℝ) :
    taylorWithinEval f n s x₀ x = taylorWithinEval f n t x₀ x := by
  simp only [taylorWithinEval, taylorWithin, taylorCoeffWithin,
    iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set' h]

/-- The Taylor polynomial is a smooth function of the point at which it is evaluated. -/
@[fun_prop]
theorem contDiff_taylorWithinEval (f : ℝ → E) (n : ℕ) (s : Set ℝ) (x₀ : ℝ) {m : ℕ∞ω} :
    ContDiff ℝ m (taylorWithinEval f n s x₀) := by
  simp only [funext (taylor_within_apply f n s x₀)]
  exact ContDiff.sum fun j _ ↦ by fun_prop

/-- The Taylor polynomial of order `n` of `f` at `x₀` has the same derivatives of order at most `n`
at `x₀` as `f`, all derivatives being taken within `s`. -/
theorem iteratedDerivWithin_taylorWithinEval_self (hs : UniqueDiffOn ℝ s) (hx₀s : x₀ ∈ s) {k : ℕ}
    (hk : k ≤ n) :
    iteratedDerivWithin k (taylorWithinEval f n s x₀) s x₀ = iteratedDerivWithin k f s x₀ := by
  have hT : taylorWithinEval f n s x₀ = fun x ↦ ∑ j ∈ Finset.range (n + 1),
      (x - x₀) ^ j • ((j ! : ℝ)⁻¹ • iteratedDerivWithin j f s x₀) := by
    ext x
    simp only [taylor_within_apply, smul_smul, mul_comm]
  rw [iteratedDerivWithin_eq_iteratedDeriv hs
    (contDiff_taylorWithinEval f n s x₀).contDiffAt hx₀s, hT,
    iteratedDeriv_sum_range_pow_sub_smul,
    Finset.sum_eq_single k (fun j _ hj ↦ ?_) fun hk' ↦ absurd (by simpa using hk) hk']
  · simp [Nat.descFactorial_self, smul_smul, Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)]
  · rcases hj.lt_or_gt with hj | hj
    · simp [Nat.descFactorial_of_lt hj]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hj)]

end TaylorPolynomial

/-- On a nondegenerate unordered interval, the Taylor polynomial at its first endpoint agrees
with that computed on the whole line whenever the function is sufficiently smooth there. -/
theorem taylorWithinEval_uIcc_eq_univ {f : ℝ → ℝ} {n : ℕ} {x y : ℝ}
    (hxy : x ≠ y) (hf : ContDiffAt ℝ n f x) :
    taylorWithinEval f n (uIcc x y) x y = taylorWithinEval f n univ x y := by
  simp only [taylor_within_apply, iteratedDerivWithin_univ]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
    (hf.of_le (mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hk))) left_mem_uIcc]

/-- **Taylor's theorem with a bounded remainder.** If `f` is `C^(n+1)` near each point between
`x₀` and `x`, including the endpoints, and its `(n+1)`st derivative is bounded in absolute
value by `M` strictly between `x₀` and `x`, then its Taylor
polynomial of order `n` about `x₀` approximates `f x` with error at most
`M * |x - x₀|^(n+1) / (n+1)!`. -/
theorem abs_sub_taylorWithinEval_le {f : ℝ → ℝ} {n : ℕ} {M x₀ x : ℝ}
    (hf : ∀ t ∈ uIcc x₀ x, ContDiffAt ℝ (n + 1) f t)
    (hM : ∀ t ∈ uIoo x₀ x, |iteratedDeriv (n + 1) f t| ≤ M) :
    |f x - taylorWithinEval f n univ x₀ x| ≤ M * |x - x₀| ^ (n + 1) / (n + 1)! := by
  rcases eq_or_ne x₀ x with rfl | hx
  · simp
  obtain ⟨y, hy, hfy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx
    (fun t ht ↦ (hf t ht).contDiffWithinAt)
  rw [taylorWithinEval_uIcc_eq_univ hx ((hf x₀ left_mem_uIcc).of_le
    (mod_cast n.le_succ))] at hfy
  rw [hfy, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  gcongr
  exact hM y hy

/-- **Taylor's theorem with a sharp bound on the remainder on an interval.** If `f`, with values
in a real normed space, is `C^(n+1)` on `[a, b]` and the `(n+1)`st derivative within `[a, b]` has
norm at most `C` there, then for `x ∈ [a, b]` the Taylor polynomial of order `n` about `a`
approximates `f x` with error at most `C * (x - a)^(n+1) / (n+1)!`. Mathlib's
`taylor_mean_remainder_bound` has `n!` in place of `(n+1)!`; no completeness is needed. -/
theorem norm_sub_taylorWithinEval_Icc_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b C x : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f (Icc a b)) (hx : x ∈ Icc a b)
    (hC : ∀ y ∈ Icc a b, ‖iteratedDerivWithin (n + 1) f (Icc a b) y‖ ≤ C) :
    ‖f x - taylorWithinEval f n (Icc a b) a x‖ ≤ C * (x - a) ^ (n + 1) / (n + 1)! := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hab
  · rw [Icc_self, mem_singleton_iff] at hx
    simp [hx]
  have hf' : DifferentiableOn ℝ (iteratedDerivWithin n f (Icc a b)) (Icc a b) :=
    hf.differentiableOn_iteratedDerivWithin (mod_cast n.lt_succ_self) (uniqueDiffOn_Icc hab)
  have hI : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  -- the Taylor polynomial at the moving centre `s`, evaluated at `x`, minus its value at `s = a`
  set g : ℝ → E := fun s ↦
    taylorWithinEval f n (Icc a b) s x - taylorWithinEval f n (Icc a b) a x
  have hg (s : ℝ) (hs : s ∈ Icc a x) : HasDerivWithinAt g
      (((n ! : ℝ)⁻¹ * (x - s) ^ n) • iteratedDerivWithin (n + 1) f (Icc a b) s) (Icc a x) s :=
    ((hasDerivWithinAt_taylorWithinEval_at_Icc x hab (hI hs) hf.of_succ hf').mono hI).sub_const _
  -- the comparison function `B s = C ((x - a)^(n+1) - (x - s)^(n+1)) / (n+1)!`
  have hB (s : ℝ) : HasDerivAt (fun s ↦ C * ((x - a) ^ (n + 1) - (x - s) ^ (n + 1)) / (n + 1)!)
      (C * (x - s) ^ n / n !) s := by
    convert (((((hasDerivAt_id' s).const_sub x).fun_pow (n + 1)).const_sub
      ((x - a) ^ (n + 1))).const_mul C).div_const ((n + 1)! : ℝ) using 1
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  have hbound (s : ℝ) (hs : s ∈ Ico a x) :
      ‖((n ! : ℝ)⁻¹ * (x - s) ^ n) • iteratedDerivWithin (n + 1) f (Icc a b) s‖ ≤
        C * (x - s) ^ n / n ! := by
    have hxs : 0 ≤ x - s := sub_nonneg.2 hs.2.le
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    calc ‖iteratedDerivWithin (n + 1) f (Icc a b) s‖ * ((n ! : ℝ)⁻¹ * (x - s) ^ n)
        ≤ C * ((n ! : ℝ)⁻¹ * (x - s) ^ n) := by
          gcongr
          exact hC s (hI (Ico_subset_Icc_self hs))
      _ = C * (x - s) ^ n / n ! := by ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hg s hs).continuousWithinAt)
    (fun s hs ↦ (hg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (by simp [g]) hB hbound (right_mem_Icc.2 hx.1)
  simpa [g, taylorWithinEval_self] using key

/-- **Taylor's theorem on an interval, with the terms of order below `n`.** If `f`, with values in
a real normed space, is `C^n` on `[a, b]` and its `n`-th derivative within `[a, b]` has norm at
most `C` there, then for `x ∈ [a, b]` the Taylor terms of order below `n` at `a` approximate `f x`
with error at most `C * (x - a)^n / n!`. This is `norm_sub_taylorWithinEval_Icc_le` written as a
sum, and it includes the case `n = 0`. -/
theorem norm_sub_sum_range_iteratedDerivWithin_Icc_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b C x : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hx : x ∈ Icc a b)
    (hC : ∀ y ∈ Icc a b, ‖iteratedDerivWithin n f (Icc a b) y‖ ≤ C) :
    ‖f x - ∑ k ∈ Finset.range n,
      (x - a) ^ k • (k ! : ℝ)⁻¹ • iteratedDerivWithin k f (Icc a b) a‖ ≤
        C * (x - a) ^ n / n ! := by
  cases n with
  | zero => simpa using hC x hx
  | succ n =>
    simpa only [taylor_within_apply, smul_smul, mul_comm] using
      norm_sub_taylorWithinEval_Icc_le (by exact_mod_cast hf) hx hC

/-- **Taylor's theorem with Peano remainder, at a point.** If `f` is `C^n` within a convex set `s`
at a point `x₀`, then `f x - taylorWithinEval f n s x₀ x = o((x - x₀)^n)` as `x → x₀` within `s`.
The point `x₀` need not lie in `s`, so `s` may be an open interval with endpoint `x₀`. Mathlib's
`taylor_isLittleO` assumes that `f` is `C^n` on all of `s` and that `x₀ ∈ s`. -/
theorem taylor_isLittleO_of_contDiffWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x₀ : ℝ} {n : ℕ} {s : Set ℝ} (hs : Convex ℝ s) (hf : ContDiffWithinAt ℝ n f s x₀) :
    (fun x ↦ f x - taylorWithinEval f n s x₀ x) =o[𝓝[s] x₀] fun x ↦ (x - x₀) ^ n := by
  -- away from the closure of `s` the filter is `⊥`
  by_cases hcl : x₀ ∈ closure s
  swap
  · simp [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
  -- otherwise work on the convex set `insert x₀ s`, on which `f` is `C^n` near `x₀`
  have hs' : Convex ℝ (insert x₀ s) := Real.convex_iff_isPreconnected.2 <|
    (Real.convex_iff_isPreconnected.1 hs).subset_closure (subset_insert _ _)
      (insert_subset hcl subset_closure)
  obtain ⟨u, hu, hx₀u, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 hu x₀ hx₀u
  set t := insert x₀ s ∩ Metric.ball x₀ r
  -- near `x₀` the sets `t` and `s` agree up to `x₀`, so they give the same Taylor polynomial
  have hts : t =ᶠ[𝓝[≠] x₀] s := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ hr)] with y hy hyr
    exact ⟨fun h ↦ h.1.resolve_left hy, fun h ↦ ⟨.inr h, hyr⟩⟩
  have h : (fun x ↦ f x - taylorWithinEval f n t x₀ x) =o[𝓝[t] x₀] fun x ↦ (x - x₀) ^ n :=
    taylor_isLittleO (hs'.inter (convex_ball x₀ r))
      ⟨mem_insert _ _, Metric.mem_ball_self hr⟩ (hfu.mono (inter_subset_inter_right _ hru))
  simp only [taylorWithinEval_congr_set hts] at h
  rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ hr))] at h
  exact h.mono (nhdsWithin_mono _ (subset_insert x₀ s))

/-- **Taylor's theorem with a big-O remainder.** If `f` is `C^(n+1)` within a convex set `s` at a
point `x₀`, then `f x - taylorWithinEval f n s x₀ x = O((x - x₀)^(n+1))` as `x → x₀` within `s`.
The point `x₀` need not lie in `s`, so `s` may be an open interval with endpoint `x₀`. Mathlib's
`taylor_isLittleO` gives `o((x - x₀)^n)` for `f` of class `C^n` on `s`. -/
theorem taylor_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {x₀ : ℝ} {n : ℕ} {s : Set ℝ} (hs : Convex ℝ s) (hf : ContDiffWithinAt ℝ (n + 1) f s x₀) :
    (fun x ↦ f x - taylorWithinEval f n s x₀ x) =O[𝓝[s] x₀] fun x ↦ (x - x₀) ^ (n + 1) := by
  set c : ℝ := ((n + 1 : ℝ) * n !)⁻¹
  set d : E := iteratedDerivWithin (n + 1) f s x₀
  -- the term of order `n + 1` of the Taylor polynomial is `O((x - x₀)^(n+1))`
  have hterm : (fun x ↦ (c * (x - x₀) ^ (n + 1)) • d) =O[𝓝[s] x₀]
      fun x ↦ (x - x₀) ^ (n + 1) :=
    Asymptotics.IsBigO.of_bound (|c| * ‖d‖) (Eventually.of_forall fun x ↦ by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_of_eq (by ring))
  refine ((taylor_isLittleO_of_contDiffWithinAt hs (n := n + 1)
    (mod_cast hf)).isBigO.add hterm).congr_left fun x ↦ ?_
  rw [taylorWithinEval_succ]
  abel

/-- The quadratic Taylor polynomial on the whole line, written using ordinary derivatives.
No regularity hypothesis is needed for this algebraic identity. -/
theorem taylorWithinEval_univ_two (f : ℝ → ℝ) (x y : ℝ) :
    taylorWithinEval f 2 univ x y =
      f x + deriv f x * (y - x) + 1 / 2 * deriv (deriv f) x * (y - x) ^ 2 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, Nat.cast_zero, zero_add, one_mul, inv_one, pow_one, smul_eq_mul]
  ring

/-- Oscillation of the second derivative controls the quadratic Taylor remainder. -/
theorem abs_sub_taylorWithinEval_two_le_of_abs_iteratedDeriv_two_sub_le {f : ℝ → ℝ} {x y ε : ℝ}
    (hf : ∀ z ∈ uIcc x y, ContDiffAt ℝ 2 f z)
    (hosc : ∀ z ∈ uIoo x y, |iteratedDeriv 2 f z - iteratedDeriv 2 f x| ≤ ε) :
    |f y - taylorWithinEval f 2 univ x y| ≤ ε / 2 * (y - x) ^ 2 := by
  by_cases h : x = y
  · subst y
    simp
  obtain ⟨z, hz, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) h (fun t ht ↦ (hf t ht).contDiffWithinAt)
  have hpoly : taylorWithinEval f 1 (uIcc x y) x y =
      f x + deriv f x * (y - x) := by
    rw [taylorWithinEval_uIcc_eq_univ h ((hf x left_mem_uIcc).of_le (by norm_num))]
    simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDeriv_one,
      smul_eq_mul, mul_comm]
  rw [hpoly] at hTaylor
  have heq : f y - taylorWithinEval f 2 univ x y =
      (iteratedDeriv 2 f z - iteratedDeriv 2 f x) * (y - x) ^ 2 / 2 := by
    rw [taylorWithinEval_univ_two]
    have hTaylor' : f y - (f x + deriv f x * (y - x)) =
        iteratedDeriv 2 f z * (y - x) ^ 2 / 2 := by
      simpa only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] using hTaylor
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hTaylor' ⊢
    linarith
  rw [heq, abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_right (hosc z hz) (sq_nonneg (y - x))]

/-- The spatial quadratic Taylor remainder is uniformly small on a compact parameter/state
cylinder when the spatial second derivative is jointly continuous there. -/
theorem exists_pos_forall_abs_sub_taylorWithinEval_two_le_param
    {A : Type*} [PseudoMetricSpace A] {s : Set A} (hs : IsCompact s)
    {f : A → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ u ∈ s, ∀ z ∈ Icc a b, ContDiffAt ℝ 2 (f u) z)
    (h₂ : ContinuousOn (fun p : A × ℝ ↦ iteratedDeriv 2 (f p.1) p.2) (s ×ˢ Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ s, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |y - x| < δ →
      |f u y - taylorWithinEval (f u) 2 univ x y| ≤ ε * (y - x) ^ 2 := by
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.1
    ((hs.prod isCompact_Icc).uniformContinuousOn_of_continuous h₂) ε hε
  refine ⟨δ, hδ, fun u hu x hx y hy hxy ↦ ?_⟩
  have hbound := abs_sub_taylorWithinEval_two_le_of_abs_iteratedDeriv_two_sub_le (ε := ε)
    (fun z hz ↦ hf u hu z (uIcc_subset_Icc hx hy hz)) (fun z hz ↦ ?_)
  · exact hbound.trans (by gcongr; linarith)
  · have hzx : dist (u, z) (u, x) < δ := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa using hδ) (by
        simpa only [Real.dist_eq] using
          (abs_sub_left_of_mem_uIcc (uIoo_subset_uIcc_self hz)).trans_lt hxy)
    apply le_of_lt
    simpa only [Real.dist_eq] using
      hosc (u, z) ⟨hu, uIcc_subset_Icc hx hy (uIoo_subset_uIcc_self hz)⟩ (u, x) ⟨hu, hx⟩ hzx

/-- **The Taylor remainder has a sign.** Let `f` be `C^(n+1)` on a set `s` of unique
differentiability containing `[x, y]`, with `(-1)ⁿ f⁽ⁿ⁺¹⁾ ≥ 0` on `(x, y)`. Then the Taylor
polynomial of order `n` of `f` expanded at `y` and evaluated at `x` is at least `f x`. -/
theorem le_taylorWithinEval_of_neg_one_pow_mul_iteratedDerivWithin_nonneg {f : ℝ → ℝ} {s : Set ℝ}
    {n : ℕ} {x y : ℝ} (hs : UniqueDiffOn ℝ s) (hxy : x ≤ y) (hsub : Icc x y ⊆ s)
    (hf : ContDiffOn ℝ (n + 1) f s)
    (hsign : ∀ z ∈ Ioo x y, 0 ≤ (-1) ^ n * iteratedDerivWithin (n + 1) f s z) :
    f x ≤ taylorWithinEval f n s y x := by
  -- The Taylor polynomial is nondecreasing in its expansion point on `[x, y]`.
  have hmono : MonotoneOn (fun w => taylorWithinEval f n s w x) (Icc x y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (f' := fun z => ((n ! : ℝ)⁻¹ * (x - z) ^ n) • iteratedDerivWithin (n + 1) f s z)
      ((continuousOn_taylorWithinEval hs hf.of_succ).mono hsub) (fun z hz => ?_) fun z hz => ?_
    all_goals rw [interior_Icc] at hz
    · have hzs : s ∈ 𝓝 z :=
        mem_of_superset (isOpen_Ioo.mem_nhds hz) (Ioo_subset_Icc_self.trans hsub)
      exact ((hasDerivWithinAt_taylorWithinEval hs self_mem_nhdsWithin (mem_of_mem_nhds hzs)
        subset_rfl hf.of_succ ((hf.differentiableOn_iteratedDerivWithin (mod_cast n.lt_succ_self)
          hs) z (mem_of_mem_nhds hzs))).hasDerivAt hzs).hasDerivWithinAt
    · have := hsign z hz
      have : 0 ≤ (z - x) ^ n := pow_nonneg (sub_nonneg.mpr hz.1.le) n
      calc 0 ≤ (n ! : ℝ)⁻¹ * (z - x) ^ n * ((-1) ^ n * iteratedDerivWithin (n + 1) f s z) := by
            positivity
        _ = _ := by rw [smul_eq_mul, ← neg_sub z x, neg_pow (z - x)]; ring
  simpa using hmono (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

/-- **The derivatives of `f(t) / t`.** If `f` is `C^n` at `t ≠ 0` and `s` is a set of unique
differentiability containing `t` (for instance an open set, or an interval with `t` an endpoint),
then `dⁿ/dtⁿ (f(t) / t) = (-1)ⁿ n! t⁻ⁿ⁻¹ · T(0)`, where `T` is the Taylor polynomial of order `n`
of `f` expanded at `t` (within `s`). -/
theorem iteratedDeriv_div_id {f : ℝ → ℝ} {s : Set ℝ} {n : ℕ} {t : ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s) (ht0 : t ≠ 0) (hf : ContDiffAt ℝ n f t) :
    iteratedDeriv n (fun x => f x / x) t =
      (-1) ^ n * n ! * (t ^ (n + 1))⁻¹ * taylorWithinEval f n s t 0 := by
  have hfun : (fun x => f x / x) = f * Inv.inv := by
    funext x
    simp [div_eq_mul_inv]
  have hinv {m : ℕ} : ContDiffAt ℝ m (Inv.inv : ℝ → ℝ) t := contDiffAt_inv ℝ ht0
  rw [hfun, ← iteratedDerivWithin_eq_iteratedDeriv (f := f * Inv.inv) hs (hf.mul hinv) ht,
    iteratedDerivWithin_mul ht hs hf.contDiffWithinAt hinv.contDiffWithinAt,
    taylor_within_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [Nat.add_sub_cancel_left,
    iteratedDerivWithin_eq_iteratedDeriv hs hinv ht, iteratedDeriv_eq_iterate,
    iter_deriv_inv, smul_eq_mul]
  have hz : (-1 - (m : ℤ)) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
  have hchoose : ((k + m).choose k : ℝ) * k ! * m ! = (k + m)! := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k m
  have htk : t ^ (k + m + 1) = t ^ k * t ^ (m + 1) := by ring
  rw [hz, zpow_neg, zpow_natCast, ← hchoose, zero_sub, neg_pow t k, htk,
    pow_add (-1 : ℝ) k m]
  field_simp
  simp [pow_right_comm _ k 2]

section LeadingCoefficient

open Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The leading coefficient of a function vanishing to order `m`.** If `Φ` is `C^(m+1)` at `0`
and `Φ h = O(hᵐ)`, then `Φ h = hᵐ c + O(h^(m+1))`, where `c = Φ^(m)(0) / m!`. -/
theorem isBigO_sub_pow_smul_iteratedDeriv {Φ : ℝ → E} {m : ℕ}
    (hΦ : ContDiffAt ℝ (m + 1) Φ 0) (hm : Φ =O[𝓝 0] fun h ↦ h ^ m) :
    (fun h ↦ Φ h - h ^ m • ((m ! : ℝ)⁻¹ • iteratedDeriv m Φ 0)) =O[𝓝 0]
      fun h ↦ h ^ (m + 1) := by
  have hconst (j : ℕ) (c : E) : (fun h : ℝ ↦ h ^ j • c) =O[𝓝 0] fun h ↦ h ^ j :=
    isBigO_smul_const_self _ c (norm_smul_le · c)
  obtain ⟨u, hu, hΦu⟩ := hΦ.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  have hs : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
  -- Taylor's theorem to order `m + 1` on the ball.
  have hT := taylor_isLittleO (convex_ball (0 : ℝ) ε) (Metric.mem_ball_self hε)
    (n := m + 1) (by exact_mod_cast hΦu.mono hεu)
  rw [nhdsWithin_eq_nhds.2 hs] at hT
  simp only [sub_zero] at hT
  set a : ℕ → E := fun k ↦ (k ! : ℝ)⁻¹ • iteratedDerivWithin k Φ (Metric.ball 0 ε) 0
  have hTa (h : ℝ) : taylorWithinEval Φ (m + 1) (Metric.ball 0 ε) 0 h =
      ∑ k ∈ Finset.range m, h ^ k • a k + h ^ m • a m + h ^ (m + 1) • a (m + 1) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ]
    simp [a, smul_smul, mul_comm]
  -- The Taylor terms below order `m` form a polynomial that is `O(hᵐ)`, hence zero.
  have hlow : (fun h : ℝ ↦ ∑ k ∈ Finset.range m, h ^ k • a k) =O[𝓝 0] fun h ↦ h ^ m := by
    have hhigh := (hconst (m + 1) (a (m + 1))).trans
      (isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self m)).isBigO
    refine (((hm.sub (hconst m (a m))).sub hhigh).sub
      (hT.isBigO.trans (isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self m)).isBigO)).congr_left
      fun h ↦ ?_
    rw [hTa]
    abel
  have ha := eq_zero_of_isBigO_sum_pow_smul le_rfl (hlow.mono nhdsWithin_le_nhds)
  have hzero (h : ℝ) : ∑ k ∈ Finset.range m, h ^ k • a k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [ha k (Finset.mem_range.1 hk), smul_zero]
  have ham : a m = (m ! : ℝ)⁻¹ • iteratedDeriv m Φ 0 := by
    simp only [a, iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hε)]
  rw [← ham]
  refine (hT.isBigO.add (hconst (m + 1) (a (m + 1)))).congr_left fun h ↦ ?_
  rw [hTa, hzero]
  abel

end LeadingCoefficient

section IteratedDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `k`-th derivative of the Taylor polynomial of degree `m + k` of `f` is the Taylor polynomial
of degree `m` of the `k`-th derivative of `f`. The derivatives of `f` are taken within `s`, those of
the polynomial within any set `t` of unique differentiability, and `f` need not be
differentiable. -/
theorem iteratedDerivWithin_taylorWithinEval_add (f : ℝ → E) (m k : ℕ) (s : Set ℝ) {t : Set ℝ}
    (ht : UniqueDiffOn ℝ t) (x₀ : ℝ) {x : ℝ} (hx : x ∈ t) :
    iteratedDerivWithin k (taylorWithinEval f (m + k) s x₀) t x =
      taylorWithinEval (iteratedDerivWithin k f s) m s x₀ x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ', ← add_assoc, iteratedDerivWithin_succ', ← ih]
    exact iteratedDerivWithin_congr (fun y hy ↦
      (hasDerivAt_taylorWithinEval_succ f (m + k)).hasDerivWithinAt.derivWithin (ht y hy)) hx

/-- A Taylor polynomial is smooth in its variable. -/
theorem contDiff_taylorWithinEval (f : ℝ → E) (n : ℕ) (s : Set ℝ) (x₀ : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (taylorWithinEval f n s x₀) := by
  have h : taylorWithinEval f n s x₀ = fun x ↦ ∑ k ∈ Finset.range (n + 1),
      ((k ! : ℝ)⁻¹ * (x - x₀) ^ k) • iteratedDerivWithin k f s x₀ :=
    funext fun x ↦ taylor_within_apply f n s x₀ x
  rw [h]
  fun_prop

/-- The difference of `f` and its Taylor polynomial of degree `n` at `x₀` has vanishing derivatives
of order `k ≤ n` at `x₀`, all taken within `s`. -/
theorem iteratedDerivWithin_sub_taylorWithinEval_self {f : ℝ → E} {n k : ℕ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) {x₀ : ℝ} (hx₀ : x₀ ∈ s) (hk : k ≤ n)
    (hf : ContDiffWithinAt ℝ k f s x₀) :
    iteratedDerivWithin k (f - taylorWithinEval f n s x₀) s x₀ = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedDerivWithin_sub hx₀ hs hf (contDiff_taylorWithinEval f _ s x₀).contDiffWithinAt,
    iteratedDerivWithin_taylorWithinEval_add f j k s hs x₀ hx₀, taylorWithinEval_self, sub_self]

/-- The derivative of order `n + 1` of the difference of `f` and its Taylor polynomial of degree
`n` is that of `f`, all taken within `s`. -/
theorem iteratedDerivWithin_succ_sub_taylorWithinEval {f : ℝ → E} {n : ℕ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (x₀ : ℝ) {x : ℝ} (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ (n + 1 : ℕ) f s x) :
    iteratedDerivWithin (n + 1) (f - taylorWithinEval f n s x₀) s x =
      iteratedDerivWithin (n + 1) f s x := by
  -- the `n`-th derivative of the polynomial of degree `n` is constant
  have hn : EqOn (iteratedDerivWithin n (taylorWithinEval f n s x₀) s)
      (fun _ ↦ iteratedDerivWithin n f s x₀) s := fun y hy ↦ by
    simpa using iteratedDerivWithin_taylorWithinEval_add f 0 n s hs x₀ hy
  rw [iteratedDerivWithin_sub hx hs hf (contDiff_taylorWithinEval f n s x₀).contDiffWithinAt,
    iteratedDerivWithin_succ (f := taylorWithinEval f n s x₀), derivWithin_congr hn (hn hx),
    derivWithin_fun_const, sub_zero]

end IteratedDeriv

end TauCeti
