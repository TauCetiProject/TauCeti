/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomials at infinity and at zero, and degree bounds from growth

This file collects asymptotic limits and degree bounds for polynomials at infinity, building on
Mathlib's `Polynomial.isEquivalent_cobounded_leading_monomial`,
`Polynomial.isLittleO_cobounded_of_degree_lt`, and `Polynomial.isBigO_atTop_of_degree_le`, and
the dual statements at zero: the growth of `p.eval z` as `z → 0` determines the low coefficients
of `p`. If `p.eval z / z ^ n` has a limit `a` there, then the coefficients of `p` below `n` vanish
and the coefficient of `X ^ n` is `a`.

## Main results

* `Polynomial.tendsto_eval_div_pow_natDegree_cobounded`: over any normed division ring `𝕜`,
  `P.eval z / z ^ P.natDegree → P.leadingCoeff` along `Bornology.cobounded 𝕜`.
* `Polynomial.tendsto_eval_div_pow_nhdsNE_zero`: if the coefficients of `p` below `n` vanish,
  `p.eval z / z ^ n → p.coeff n` as `z → 0`, `z ≠ 0`.
* `Polynomial.coeff_eq_zero_of_tendsto_eval_div_pow`, `Polynomial.coeff_eq_of_tendsto_eval_div_pow`:
  conversely, if `p.eval z / z ^ n → a` as `z → 0`, `z ≠ 0`, the coefficients of `p` below `n`
  vanish and `p.coeff n = a`.
* `Polynomial.natDegree_le_of_forall_norm_eval_div_le`: over any normed division ring `𝕜`, if
  `q ≠ 0` and `‖p.eval z / q.eval z‖` is bounded on an unbounded set, then
  `p.natDegree ≤ q.natDegree`.
* `Polynomial.degree_le_of_eventually_norm_eval_natCast_le`: over an archimedean ordered normed
  field, a polynomial whose values at all large natural numbers are bounded in norm by those of
  another polynomial has at most its degree.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Polynomial

/-- Every polynomial `P` over a normed division ring `𝕜` satisfies
`P.eval z / z ^ P.natDegree → P.leadingCoeff` along `Bornology.cobounded 𝕜`. -/
theorem tendsto_eval_div_pow_natDegree_cobounded {𝕜 : Type*} [NormedDivisionRing 𝕜]
    (P : Polynomial 𝕜) :
    Tendsto (fun z : 𝕜 ↦ P.eval z / z ^ P.natDegree)
      (Bornology.cobounded 𝕜) (𝓝 P.leadingCoeff) := by
  have h : (fun z : 𝕜 ↦ P.eval z - P.leadingCoeff * z ^ P.natDegree) =o[Bornology.cobounded 𝕜]
      (· ^ P.natDegree) :=
    Polynomial.isEquivalent_cobounded_leading_monomial.isLittleO.trans_isBigO
      (isBigO_const_mul_self _ _ _)
  have h0 : Tendsto (fun z : 𝕜 ↦ (P.eval z - P.leadingCoeff * z ^ P.natDegree) / z ^ P.natDegree)
      (Bornology.cobounded 𝕜) (𝓝 0) := h.tendsto_div_nhds_zero
  rw [← zero_add P.leadingCoeff]
  refine (h0.add_const P.leadingCoeff).congr' ?_
  filter_upwards [Bornology.eventually_ne_cobounded (0 : 𝕜)] with z hz
  rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hz), sub_add_cancel]

/-- If `p, q : Polynomial 𝕜` over a normed division ring `𝕜` with `q ≠ 0` and
`‖p.eval z / q.eval z‖` is bounded on an unbounded set `S ⊆ 𝕜`, then
`p.natDegree ≤ q.natDegree`. -/
theorem natDegree_le_of_forall_norm_eval_div_le {𝕜 : Type*} [NormedDivisionRing 𝕜]
    {p q : Polynomial 𝕜} (hq : q ≠ 0) {S : Set 𝕜} (hS : ¬ Bornology.IsBounded S) {c : ℝ}
    (hc : ∀ z ∈ S, ‖p.eval z / q.eval z‖ ≤ c) :
    p.natDegree ≤ q.natDegree := by
  by_contra! hlt
  have hqz : ∀ᶠ z : 𝕜 in Bornology.cobounded 𝕜, q.eval z ≠ 0 :=
    ((tendsto_eval_div_pow_natDegree_cobounded q).eventually_ne
      (leadingCoeff_ne_zero.mpr hq)).mono fun _ hz h0 ↦ hz (by simp [h0])
  have : (Bornology.cobounded 𝕜 ⊓ 𝓟 S).NeBot := by
    rwa [neBot_iff, Ne, inf_principal_eq_bot, ← Bornology.isBounded_def]
  have hO : p.eval =O[Bornology.cobounded 𝕜 ⊓ 𝓟 S] q.eval := .of_bound c <| by
    filter_upwards [hqz.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self S)]
      with z hq0 hzS
    simpa [norm_div, div_le_iff₀ (norm_pos_iff.mpr hq0)] using hc z hzS
  exact ((isLittleO_cobounded_of_degree_lt (degree_lt_degree hlt)).mono inf_le_left).not_isBigO
    (hqz.filter_mono inf_le_left).frequently hO

/-- If the coefficients of `p` below `n` vanish, then `p.eval z / z ^ n → p.coeff n` as `z → 0`
with `z ≠ 0`. -/
theorem tendsto_eval_div_pow_nhdsNE_zero {𝕜 : Type*} [NormedDivisionRing 𝕜] {p : 𝕜[X]} {n : ℕ}
    (hp : ∀ i < n, p.coeff i = 0) :
    Tendsto (fun z : 𝕜 ↦ p.eval z / z ^ n) (𝓝[≠] 0) (𝓝 (p.coeff n)) := by
  obtain ⟨q, rfl⟩ := X_pow_dvd_iff.2 hp
  have hcoeff : (q * X ^ n).coeff n = q.eval 0 := by
    simpa [coeff_zero_eq_eval_zero] using coeff_mul_X_pow q n 0
  rw [X_pow_mul, hcoeff]
  refine (q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [eval_mul_X_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]

/-- If `p.eval z / z ^ n` has a limit as `z → 0` along a nontrivial filter of points `z ≠ 0`, then
the coefficients of `p` below `n` vanish. -/
theorem coeff_eq_zero_of_tendsto_eval_div_pow {𝕜 : Type*} [NormedDivisionRing 𝕜] {l : Filter 𝕜}
    [l.NeBot] (hl : l ≤ 𝓝[≠] 0) {p : 𝕜[X]} {n : ℕ} {a : 𝕜}
    (h : Tendsto (fun z : 𝕜 ↦ p.eval z / z ^ n) l (𝓝 a)) {i : ℕ} (hi : i < n) :
    p.coeff i = 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    -- `p.eval z / z ^ i` tends to `p.coeff i`, and also to `a * 0`, since `n - i > 0`.
    have hpow : Tendsto (fun z : 𝕜 ↦ z ^ (n - i)) l (𝓝 0) := by
      simpa [zero_pow (Nat.sub_ne_zero_of_lt hi)] using
        ((continuous_pow (n - i)).tendsto 0).mono_left (hl.trans nhdsWithin_le_nhds)
    refine tendsto_nhds_unique ((tendsto_eval_div_pow_nhdsNE_zero fun j hj ↦
      ih j hj (hj.trans hi)).mono_left hl) ?_
    rw [← mul_zero a]
    refine (h.mul hpow).congr' ?_
    filter_upwards [hl self_mem_nhdsWithin] with z (hz : z ≠ 0)
    rw [pow_sub₀ _ hz hi.le, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc _ (z ^ n),
      inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul]

/-- If `p.eval z / z ^ n` tends to `a` as `z → 0` along a nontrivial filter of points `z ≠ 0`, then
`a` is the coefficient of `X ^ n` in `p`. -/
theorem coeff_eq_of_tendsto_eval_div_pow {𝕜 : Type*} [NormedDivisionRing 𝕜] {l : Filter 𝕜}
    [l.NeBot] (hl : l ≤ 𝓝[≠] 0) {p : 𝕜[X]} {n : ℕ} {a : 𝕜}
    (h : Tendsto (fun z : 𝕜 ↦ p.eval z / z ^ n) l (𝓝 a)) :
    p.coeff n = a :=
  tendsto_nhds_unique ((tendsto_eval_div_pow_nhdsNE_zero fun _ hi ↦
    coeff_eq_zero_of_tendsto_eval_div_pow hl h hi).mono_left hl) h

section Ordered

variable {𝕜 : Type*} [NormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [OrderTopology 𝕜]
  [Archimedean 𝕜]

/-- If `‖P(n)‖ ≤ ‖Q(n)‖` for all large natural numbers `n`, then `deg P ≤ deg Q`. -/
theorem degree_le_of_eventually_norm_eval_natCast_le {P Q : 𝕜[X]}
    (h : ∀ᶠ n : ℕ in atTop, ‖P.eval (n : 𝕜)‖ ≤ ‖Q.eval (n : 𝕜)‖) : P.degree ≤ Q.degree := by
  by_contra! hlt
  -- `Q = o(P)`, so the bound forces `P` to vanish at all large natural numbers.
  have hQ : ∀ᶠ n : ℕ in atTop, ‖Q.eval (n : 𝕜)‖ ≤ 1 / 2 * ‖P.eval (n : 𝕜)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_atTop_of_degree_lt Q P hlt).bound (by norm_num))
  have hzero : ∀ᶠ n : ℕ in atTop, P.eval (n : 𝕜) = 0 :=
    (h.and hQ).mono fun n hn ↦
      norm_eq_zero.1 (by linarith [hn.1, hn.2, norm_nonneg (P.eval (n : 𝕜))])
  have hP : P = 0 := eq_zero_of_infinite_isRoot P
    ((Nat.frequently_atTop_iff_infinite.1 hzero.frequently).image Nat.cast_injective.injOn |>.mono
      (by rintro _ ⟨n, hn, rfl⟩; exact hn))
  simp [hP] at hlt

end Ordered

end Polynomial
