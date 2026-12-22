/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.Basic
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.NumberTheory.Bernoulli.Function

/-!
# MacLeod's identities and Balazard's identity for `m(x)`

MacLeod's functions `φₖ(x) = (Bₖ(x) - Bₖ({x})) / x^{k-1}`, built from the Bernoulli functions
`Bₖ = bernoulliFun k`, are the smooth sums `φₖ(x) = ∑_{n ≤ x} k (1 - n / x)^{k-1}` for `x ≥ 0`
(telescoping `Bₖ(y + 1) - Bₖ(y) = k y^{k-1}`). Möbius inversion over the hyperbola `nm ≤ x` turns
this into **MacLeod's identity**: for every natural `k` and real `x ≥ 1`,

  `∑_{n ≤ x} μ(n) φₖ(x / n) = k (1 - 1/x)^{k-1}`.

At `k = 1`, where `φ₁(x) = ⌊x⌋`, this is Meissel's identity. The identities at `k = 3, 4` are the
input of Balazard's identity for the logarithmic sum `m(x) = ∑_{n ≤ x} μ(n) / n`. The combination
`(4/3) φ₃(t) - (1/3) φ₄(t)` approximates `t - 1`; its defect is Balazard's function

  `ε₁(t) = 1/3 - 1/(3t) + (4/3) B₃({t}) / t² - (1/3) (B₄({t}) - B₄) / t³`,

which vanishes at `t = 1` and is continuously differentiable on `(0, ∞)` with derivative
`ε₁'(t) = (((2{t} - 1) t + {t} - {t}²) / t²)² ∈ [0, 1/t²]` (Balazard's Proposition 6; at the
integers both one-sided derivatives are `1/t²`). Summing `ε₁(x / n)` against `μ(n)`, and writing
`ε₁(x / n) = ∫_1^{x/n} ε₁'` so that the sum becomes an integral against the Mertens function,
gives **Balazard's identity**: for every real `x ≥ 1`,

  `m(x) = M(x)/x + 4 (1 - 1/x)² / x - 4 (1 - 1/x)³ / (3x) + (1/x) ∫_1^x M(x / t) ε₁'(t) dt`.

Because `0 ≤ ε₁'(t) ≤ 1/t²`, this carries explicit bounds for `M` over to `m`.

## Main declarations

* `TauCeti.macLeodFun`: MacLeod's function `φₖ`, with `TauCeti.macLeodFun_eq_sum`,
  `TauCeti.macLeodFun_one` (`φ₁(x) = ⌊x⌋`) and `TauCeti.macLeodFun_two`.
* `TauCeti.sum_moebius_mul_macLeodFun_div`: MacLeod's identity.
* `TauCeti.balazardEpsilon`: Balazard's function `ε₁`, with
  `TauCeti.balazardEpsilon_eq_sub_macLeodFun`: `ε₁(t) = t - 1 - ((4/3) φ₃(t) - (1/3) φ₄(t))`.
* `TauCeti.sum_moebius_mul_balazardEpsilon_div`:
  `∑_{n ≤ x} μ(n) ε₁(x / n) = x m(x) - M(x) - 4 (1 - 1/x)² + (4/3) (1 - 1/x)³`.
* `TauCeti.balazardEpsilonDeriv`, `TauCeti.hasDerivAt_balazardEpsilon`: the derivative `ε₁'`,
  with `TauCeti.balazardEpsilonDeriv_nonneg` and `TauCeti.balazardEpsilonDeriv_le`.
* `TauCeti.abs_two_mul_fract_sub_one_mul_add_le`: Balazard's Proposition 2,
  `|(2{t} - 1) t + {t} - {t}²| ≤ |t|`, which gives `ε₁'(t) ≤ 1/t²`.
* `TauCeti.moebiusDivSum_eq_add_integral_balazardEpsilonDeriv`: Balazard's identity.

## References

* R. A. MacLeod, *A new estimate for the sum `M(x) = Σ_{n ≤ x} μ(n)`*, Acta Arith. 13 (1967),
  49–59.
* M. Balazard, *Elementary remarks on Möbius' function*, Proc. Steklov Inst. Math. 276 (2012),
  33–39: Proposition 1 (MacLeod's identity), equation (4) (MacLeod's functions), Proposition 6
  and the identity for `m(x)` derived from it.
* O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. 84 (2015), 1359–1387, equations (2.1) and (2.3).
-/

public section

open Finset Set Filter MeasureTheory
open scoped ArithmeticFunction.Moebius Topology

namespace TauCeti

variable {x : ℝ}

/-! ### MacLeod's functions -/

/-- MacLeod's function `φₖ(x) = (Bₖ(x) - Bₖ({x})) / x^{k-1}`, where `Bₖ = bernoulliFun k` is the
`k`th Bernoulli function and `{x} = Int.fract x`. For `x ≥ 0` it is the smooth sum
`∑_{n ≤ x} k (1 - n / x)^{k-1}` (`TauCeti.macLeodFun_eq_sum`); in particular `φ₁(x) = ⌊x⌋`. -/
noncomputable def macLeodFun (k : ℕ) (x : ℝ) : ℝ :=
  (bernoulliFun k x - bernoulliFun k (Int.fract x)) / x ^ (k - 1)

theorem macLeodFun_def (k : ℕ) (x : ℝ) :
    macLeodFun k x = (bernoulliFun k x - bernoulliFun k (Int.fract x)) / x ^ (k - 1) := (rfl)

/-- For `x ≥ 0`, MacLeod's function is the smooth sum `φₖ(x) = ∑_{n ≤ x} k (1 - n / x)^{k-1}`. -/
theorem macLeodFun_eq_sum (k : ℕ) (hx : 0 ≤ x) :
    macLeodFun k x = ∑ n ∈ Icc 1 ⌊x⌋₊, (k : ℝ) * (1 - n / x) ^ (k - 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [macLeodFun]
  have hfract : Int.fract x = x - ⌊x⌋₊ := by
    rw [natCast_floor_eq_intCast_floor hx.le, Int.fract]
  rw [macLeodFun, hfract, ← sum_Icc_mul_sub_pow_eq_bernoulliFun_sub, sum_div]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_div_assoc, ← div_pow, sub_div, div_self hx.ne']

@[simp]
theorem macLeodFun_zero (x : ℝ) : macLeodFun 0 x = 0 := by
  simp [macLeodFun, bernoulliFun_zero]

/-- MacLeod's function of order one is the floor: `φ₁(x) = ⌊x⌋`. -/
@[simp]
theorem macLeodFun_one (x : ℝ) : macLeodFun 1 x = ⌊x⌋ := by
  rw [macLeodFun, bernoulliFun_one, bernoulliFun_one, Int.fract]
  ring

/-- MacLeod's function of order two is `φ₂(x) = x - 1 - ({x}² - {x}) / x` for `x ≠ 0`. -/
theorem macLeodFun_two (hx : x ≠ 0) :
    macLeodFun 2 x = x - 1 - (Int.fract x ^ 2 - Int.fract x) / x := by
  rw [macLeodFun, bernoulliFun_two, bernoulliFun_two]
  field_simp
  ring

/-- MacLeod's functions vanish on `[0, 1)`. -/
theorem macLeodFun_of_lt_one (k : ℕ) (hx₀ : 0 ≤ x) (hx₁ : x < 1) : macLeodFun k x = 0 := by
  simp [macLeodFun_eq_sum k hx₀, Nat.floor_eq_zero.mpr hx₁]

/-! ### MacLeod's identity -/

/-- **MacLeod's identity**: for every natural `k` and real `x ≥ 1`,
`∑_{n ≤ x} μ(n) φₖ(x / n) = k (1 - 1 / x)^{k-1}`. At `k = 1` this is Meissel's identity
`∑_{n ≤ x} μ(n) ⌊x / n⌋ = 1`. -/
theorem sum_moebius_mul_macLeodFun_div (k : ℕ) (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) * macLeodFun k (x / n) = k * (1 - 1 / x) ^ (k - 1) := by
  have hx₀ : 0 < x := one_pos.trans_le hx
  have h := sum_moebius_mul_sum_Icc_natFloor_div (fun m ↦ (k : ℝ) * (1 - m / x) ^ (k - 1)) hx
  rw [Nat.cast_one] at h
  rw [← h]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn₀ : (0 : ℝ) < n := by
    have := (mem_Icc.mp hn).1
    positivity
  rw [macLeodFun_eq_sum k (div_nonneg hx₀.le hn₀.le)]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Nat.cast_mul, div_div_eq_mul_div, mul_comm (m : ℝ)]

/-! ### Balazard's function -/

/-- Balazard's function
`ε₁(t) = 1/3 - 1/(3t) + (4/3) B₃({t}) / t² - (1/3) (B₄({t}) - B₄) / t³`, where `Bₖ = bernoulliFun k`
is the `k`th Bernoulli function, `B₄ = -1/30` the Bernoulli number and `{t} = Int.fract t`. For
`t ≠ 0` it is `t - 1 - ((4/3) φ₃(t) - (1/3) φ₄(t))` (`TauCeti.balazardEpsilon_eq_sub_macLeodFun`),
the defect of the combination of MacLeod's functions that approximates `t - 1`. -/
noncomputable def balazardEpsilon (t : ℝ) : ℝ :=
  1 / 3 - 1 / (3 * t) + 4 / 3 * bernoulliFun 3 (Int.fract t) / t ^ 2 -
    1 / 3 * (bernoulliFun 4 (Int.fract t) - bernoulli 4) / t ^ 3

theorem balazardEpsilon_def (t : ℝ) :
    balazardEpsilon t = 1 / 3 - 1 / (3 * t) + 4 / 3 * bernoulliFun 3 (Int.fract t) / t ^ 2 -
      1 / 3 * (bernoulliFun 4 (Int.fract t) - bernoulli 4) / t ^ 3 := (rfl)

/-- Balazard's function in terms of the fractional part:
`ε₁(t) = 1/3 - 1/(3t) + (4/3)({t}³ - (3/2){t}² + {t}/2) / t² - (1/3)({t}⁴ - 2{t}³ + {t}²) / t³`. -/
theorem balazardEpsilon_eq_fract (t : ℝ) :
    balazardEpsilon t = 1 / 3 - 1 / (3 * t) +
      4 / 3 * (Int.fract t ^ 3 - 3 / 2 * Int.fract t ^ 2 + 1 / 2 * Int.fract t) / t ^ 2 -
      1 / 3 * (Int.fract t ^ 4 - 2 * Int.fract t ^ 3 + Int.fract t ^ 2) / t ^ 3 := by
  rw [balazardEpsilon, bernoulliFun_three, bernoulliFun_four, bernoulli_four]
  push_cast
  ring

/-- At an integer `n`, Balazard's function is `ε₁(n) = 1/3 - 1/(3n)`. -/
@[simp]
theorem balazardEpsilon_intCast (n : ℤ) : balazardEpsilon n = 1 / 3 - 1 / (3 * n) := by
  simp [balazardEpsilon_eq_fract]

@[simp]
theorem balazardEpsilon_natCast (n : ℕ) : balazardEpsilon n = 1 / 3 - 1 / (3 * n) := by
  simpa using balazardEpsilon_intCast n

/-- At a numeric literal `n ≥ 2`, Balazard's function is `ε₁(n) = 1/3 - 1/(3n)`; for instance
`ε₁(2) = 1/6`. -/
@[simp]
theorem balazardEpsilon_ofNat (n : ℕ) [n.AtLeastTwo] :
    balazardEpsilon ofNat(n) = 1 / 3 - 1 / (3 * ofNat(n)) :=
  balazardEpsilon_natCast n

@[simp]
theorem balazardEpsilon_one : balazardEpsilon 1 = 0 := by
  simpa using balazardEpsilon_natCast 1

/-- For `t ≠ 0`, Balazard's function is the defect `ε₁(t) = t - 1 - ((4/3) φ₃(t) - (1/3) φ₄(t))`
of a combination of MacLeod's functions. -/
theorem balazardEpsilon_eq_sub_macLeodFun {t : ℝ} (ht : t ≠ 0) :
    balazardEpsilon t = t - 1 - (4 / 3 * macLeodFun 3 t - 1 / 3 * macLeodFun 4 t) := by
  rw [balazardEpsilon_eq_fract, macLeodFun, macLeodFun, bernoulliFun_three, bernoulliFun_three,
    bernoulliFun_four, bernoulliFun_four]
  field_simp
  ring

/-- **Balazard's identity**, in summed form: for every real `x ≥ 1`,
`∑_{n ≤ x} μ(n) ε₁(x / n) = x m(x) - M(x) - 4 (1 - 1/x)² + (4/3) (1 - 1/x)³`. -/
theorem sum_moebius_mul_balazardEpsilon_div (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) * balazardEpsilon (x / n) =
      x * moebiusDivSum x - moebiusSum x - 4 * (1 - 1 / x) ^ 2 + 4 / 3 * (1 - 1 / x) ^ 3 := by
  have h3 := sum_moebius_mul_macLeodFun_div 3 hx
  have h4 := sum_moebius_mul_macLeodFun_div 4 hx
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hsum : ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) * balazardEpsilon (x / n) =
      x * ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) / n - ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) -
        4 / 3 * ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) * macLeodFun 3 (x / n) +
        1 / 3 * ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) * macLeodFun 4 (x / n) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn₀ : (n : ℝ) ≠ 0 := by
      have := (mem_Icc.mp hn).1
      positivity
    rw [balazardEpsilon_eq_sub_macLeodFun (div_ne_zero hx₀.ne' hn₀)]
    ring
  rw [hsum, h3, h4, moebiusDivSum_def, moebiusSum_def]
  push_cast
  ring

/-! ### The derivative of Balazard's function -/

/-- The derivative of Balazard's function, `ε₁'(t) = (((2{t} - 1) t + {t} - {t}²) / t²)²` for
`t ≠ 0` (`TauCeti.hasDerivAt_balazardEpsilon`). It is continuous at every `t ≠ 0`, and lies in
`[0, min (1, 1/t²)]`. -/
noncomputable def balazardEpsilonDeriv (t : ℝ) : ℝ :=
  (((2 * Int.fract t - 1) * t + Int.fract t - Int.fract t ^ 2) / t ^ 2) ^ 2

theorem balazardEpsilonDeriv_def (t : ℝ) : balazardEpsilonDeriv t =
    (((2 * Int.fract t - 1) * t + Int.fract t - Int.fract t ^ 2) / t ^ 2) ^ 2 := (rfl)

/-- On `[c, c + 1]`, for an integer `c`, Balazard's function is the rational function obtained by
replacing `{y}` with `y - c`; at `y = c + 1` the two agree because `B₃(1) = B₃(0)` and
`B₄(1) = B₄(0)`. -/
private theorem balazardEpsilon_eq_of_mem_Icc (c : ℤ) {y : ℝ} (hy : y ∈ Icc (c : ℝ) (c + 1)) :
    balazardEpsilon y = 1 / 3 - 1 / (3 * y) + 4 / 3 * bernoulliFun 3 (y - c) / y ^ 2 -
      1 / 3 * (bernoulliFun 4 (y - c) - bernoulli 4) / y ^ 3 := by
  rcases hy.2.lt_or_eq with hlt | rfl
  · have hfr : Int.fract y = y - c :=
      Int.fract_eq_iff.mpr ⟨by linarith [hy.1], by linarith, c, by ring⟩
    rw [balazardEpsilon, hfr]
  · rw [balazardEpsilon, add_sub_cancel_left, ← Int.cast_one, ← Int.cast_add, Int.fract_intCast,
      Int.cast_add, Int.cast_one, bernoulliFun_endpoints_eq_of_ne_one (by norm_num : 3 ≠ 1),
      bernoulliFun_endpoints_eq_of_ne_one (by norm_num : 4 ≠ 1)]

/-- The rational function of `TauCeti.balazardEpsilon_eq_of_mem_Icc` has derivative
`(((2f - 1) t + f - f²) / t²)²` at `t ≠ 0`, where `f = t - c`. -/
private theorem hasDerivAt_balazardEpsilon_aux (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun y ↦ 1 / 3 - 1 / (3 * y) + 4 / 3 * bernoulliFun 3 (y - c) / y ^ 2 -
      1 / 3 * (bernoulliFun 4 (y - c) - bernoulli 4) / y ^ 3)
      ((((2 * (t - c) - 1) * t + (t - c) - (t - c) ^ 2) / t ^ 2) ^ 2) t := by
  have hf : HasDerivAt (fun y : ℝ ↦ y - c) 1 t := (hasDerivAt_id t).sub_const c
  have h3 := (hasDerivAt_bernoulliFun 3 (t - c)).comp t hf
  have h4 := (hasDerivAt_bernoulliFun 4 (t - c)).comp t hf
  have hinv := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_mul 3)
    (mul_ne_zero three_ne_zero ht)
  have hd := ((hasDerivAt_const t (1 / 3 : ℝ)).sub hinv).add
    ((h3.const_mul (4 / 3)).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)) |>.sub
    (((h4.sub_const (bernoulli 4 : ℝ)).const_mul (1 / 3)).div (hasDerivAt_pow 3 t)
      (pow_ne_zero 3 ht))
  refine hd.congr_deriv ?_
  norm_num [Function.comp_apply, bernoulliFun_two, bernoulliFun_three, bernoulliFun_four,
    bernoulli_four]
  field_simp
  ring

/-- **Balazard's Proposition 6**: at every `t ≠ 0`, Balazard's function has derivative
`ε₁'(t) = (((2{t} - 1) t + {t} - {t}²) / t²)²`. At an integer `t` both one-sided derivatives are
`1 / t²`. -/
theorem hasDerivAt_balazardEpsilon {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt balazardEpsilon (balazardEpsilonDeriv t) t := by
  -- On each `[c, c + 1]` containing `t`, `ε₁` agrees with a rational function differentiable at
  -- `t`; this gives the one-sided derivatives.
  have hside : ∀ (c : ℤ) (s : Set ℝ), t ∈ Icc (c : ℝ) (c + 1) → Icc (c : ℝ) (c + 1) ∈ 𝓝[s] t →
      HasDerivWithinAt balazardEpsilon
        ((((2 * (t - c) - 1) * t + (t - c) - (t - c) ^ 2) / t ^ 2) ^ 2) s t := fun c s hc hs ↦
    (hasDerivAt_balazardEpsilon_aux c ht).hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_of_mem hs fun y hy ↦ balazardEpsilon_eq_of_mem_Icc c hy)
      (balazardEpsilon_eq_of_mem_Icc c hc)
  have hfr : Int.fract t = t - ⌊t⌋ := (Int.self_sub_floor t).symm
  have hR : HasDerivWithinAt balazardEpsilon (balazardEpsilonDeriv t) (Ici t) t := by
    rw [balazardEpsilonDeriv, hfr]
    exact hside ⌊t⌋ _ ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
      (Icc_mem_nhdsGE_of_mem ⟨Int.floor_le t, Int.lt_floor_add_one t⟩)
  have hL : HasDerivWithinAt balazardEpsilon (balazardEpsilonDeriv t) (Iic t) t := by
    rcases (Int.floor_le t).lt_or_eq with hlt | heq
    · rw [balazardEpsilonDeriv, hfr]
      exact hside ⌊t⌋ _ ⟨hlt.le, (Int.lt_floor_add_one t).le⟩
        (Icc_mem_nhdsLE_of_mem ⟨hlt, (Int.lt_floor_add_one t).le⟩)
    · have hmem : t ∈ Ioc ((⌊t⌋ - 1 : ℤ) : ℝ) ((⌊t⌋ - 1 : ℤ) + 1) :=
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      have h := hside (⌊t⌋ - 1) _ (Ioc_subset_Icc_self hmem) (Icc_mem_nhdsLE_of_mem hmem)
      have hf0 : Int.fract t = 0 := by rw [hfr, heq, sub_self]
      convert h using 1
      rw [balazardEpsilonDeriv, hf0, Int.cast_sub, Int.cast_one, heq]
      ring
  simpa [Iic_union_Ici] using hL.union hR

theorem balazardEpsilonDeriv_nonneg (t : ℝ) : 0 ≤ balazardEpsilonDeriv t := sq_nonneg _

/-- **Balazard's Proposition 2**: `|(2{t} - 1) t + {t} - {t}²| ≤ |t|` for every real `t`, where
`{t} = Int.fract t`. The left side is `t²` times the square root of `ε₁'(t)`, so this gives
`ε₁'(t) ≤ 1/t²` (`TauCeti.balazardEpsilonDeriv_le`). -/
theorem abs_two_mul_fract_sub_one_mul_add_le (t : ℝ) :
    |(2 * Int.fract t - 1) * t + Int.fract t - Int.fract t ^ 2| ≤ |t| := by
  have hf₀ := Int.fract_nonneg t
  have hf₁ := Int.fract_lt_one t
  rw [abs_le]
  rcases le_or_gt 0 t with ht | ht
  · -- For `t ≥ 0`, `{t} ≤ t`.
    have hft : Int.fract t ≤ t := by
      rw [← Int.self_sub_floor]
      have : (0 : ℝ) ≤ ⌊t⌋ := by exact_mod_cast Int.floor_nonneg.mpr ht
      linarith
    rw [abs_of_nonneg ht]
    constructor <;> nlinarith
  · -- For `t < 0`, `{t} ≥ t + 1`.
    have hft : t + 1 ≤ Int.fract t := by
      rw [← Int.self_sub_floor]
      have : (⌊t⌋ : ℝ) ≤ -1 := by exact_mod_cast Int.floor_le_neg_one_iff.mpr ht
      linarith
    rw [abs_of_neg ht]
    constructor <;> nlinarith

/-- On `(-1, 1)`, `(2{t} - 1) t + {t} - {t}² = t²`: there `{t} = t` or `{t} = t + 1`. -/
private theorem two_mul_fract_sub_one_mul_add_eq_sq {t : ℝ} (ht : |t| < 1) :
    (2 * Int.fract t - 1) * t + Int.fract t - Int.fract t ^ 2 = t ^ 2 := by
  rw [abs_lt] at ht
  rcases le_or_gt 0 t with h | h
  · rw [Int.fract_eq_self.mpr ⟨h, ht.2⟩]
    ring
  · have hfr : Int.fract t = t + 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, -1, by push_cast; ring⟩
    rw [hfr]
    ring

/-- `ε₁'(t) ≤ 1 / t²` for every real `t` (at `t = 0` both sides vanish). -/
theorem balazardEpsilonDeriv_le (t : ℝ) : balazardEpsilonDeriv t ≤ 1 / t ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [balazardEpsilonDeriv]
  have hsq := sq_le_sq.mpr (abs_two_mul_fract_sub_one_mul_add_le t)
  rw [balazardEpsilonDeriv, div_pow, ← pow_mul]
  calc ((2 * Int.fract t - 1) * t + Int.fract t - Int.fract t ^ 2) ^ 2 / t ^ (2 * 2)
      ≤ t ^ 2 / t ^ (2 * 2) := by gcongr; rw [pow_mul]; positivity
    _ = 1 / t ^ 2 := by field_simp

/-- `ε₁'(t) ≤ 1` for every real `t`; on `(0, 1)`, where `ε₁(t) = t - 1`, equality holds. -/
theorem balazardEpsilonDeriv_le_one (t : ℝ) : balazardEpsilonDeriv t ≤ 1 := by
  rcases le_or_gt 1 |t| with ht | ht
  · have ht₂ : 0 < t ^ 2 := by
      rw [← sq_abs]
      exact pow_pos (one_pos.trans_le ht) 2
    refine (balazardEpsilonDeriv_le t).trans ?_
    rw [div_le_one ht₂, ← sq_abs]
    nlinarith
  · rcases eq_or_ne t 0 with rfl | ht₀
    · simp [balazardEpsilonDeriv]
    rw [balazardEpsilonDeriv, two_mul_fract_sub_one_mul_add_eq_sq ht, div_self (pow_ne_zero 2 ht₀),
      one_pow]

/-- The derivative `ε₁'` of Balazard's function is continuous at every `t ≠ 0`; in particular `ε₁`
is continuously differentiable on `(0, ∞)`. -/
theorem continuousAt_balazardEpsilonDeriv {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt balazardEpsilonDeriv t := by
  have hH : Continuous fun y : ℝ ↦
      ((2 * Int.fract y - 1) * y + Int.fract y - Int.fract y ^ 2) ^ 2 :=
    ContinuousOn.comp_fract (f := fun y f : ℝ ↦ ((2 * f - 1) * y + f - f ^ 2) ^ 2)
      (by fun_prop) continuous_id fun _ ↦ by ring
  refine (hH.continuousAt.div (continuous_pow 4).continuousAt (pow_ne_zero 4 ht)).congr
    (.of_forall fun y ↦ ?_)
  rw [Pi.div_apply, balazardEpsilonDeriv, div_pow, ← pow_mul]

/-- The derivative `ε₁'` of Balazard's function is interval integrable on every interval: it is
measurable and bounded by `1`. -/
theorem intervalIntegrable_balazardEpsilonDeriv (a b : ℝ) :
    IntervalIntegrable balazardEpsilonDeriv volume a b := by
  have hf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have hm : Measurable balazardEpsilonDeriv :=
    (((((hf.const_mul 2).sub_const 1).mul measurable_id).add hf |>.sub (hf.pow_const 2)).div
      (measurable_id.pow_const 2)).pow_const 2
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (balazardEpsilonDeriv_nonneg t), norm_one]
  exact balazardEpsilonDeriv_le_one t

/-- The fundamental theorem of calculus for Balazard's function: on every interval not containing
`0`, `∫_a^b ε₁'(t) dt = ε₁(b) - ε₁(a)`. -/
theorem integral_balazardEpsilonDeriv {a b : ℝ} (h : (0 : ℝ) ∉ uIcc a b) :
    ∫ t in a..b, balazardEpsilonDeriv t = balazardEpsilon b - balazardEpsilon a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht ↦ hasDerivAt_balazardEpsilon fun h₀ ↦ h (h₀ ▸ ht))
    (intervalIntegrable_balazardEpsilonDeriv a b)

/-! ### Balazard's identity -/

/-- **Balazard's identity**: for every real `x ≥ 1`,
`m(x) = M(x)/x + 4 (1 - 1/x)² / x - 4 (1 - 1/x)³ / (3x) + (1/x) ∫_1^x M(x / t) ε₁'(t) dt`,
where `0 ≤ ε₁'(t) ≤ 1 / t²`. -/
theorem moebiusDivSum_eq_add_integral_balazardEpsilonDeriv (hx : 1 ≤ x) :
    moebiusDivSum x = moebiusSum x / x + 4 * (1 - 1 / x) ^ 2 / x - 4 * (1 - 1 / x) ^ 3 / (3 * x) +
      (∫ t in (1 : ℝ)..x, moebiusSum (x / t) * balazardEpsilonDeriv t) / x := by
  have hx₀ : 0 < x := one_pos.trans_le hx
  have h := sum_moebius_mul_balazardEpsilon_div hx
  rw [← sum_moebius_mul_integral_div_eq_integral hx₀.le
    (intervalIntegrable_balazardEpsilonDeriv 1 x)]
  have hsum : ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) * ∫ t in (1 : ℝ)..x / n, balazardEpsilonDeriv t =
      ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) * balazardEpsilon (x / n) := by
    refine sum_congr rfl fun n hn ↦ ?_
    have hn₀ : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1
      positivity
    rw [integral_balazardEpsilonDeriv (notMem_uIcc_of_lt one_pos (div_pos hx₀ hn₀)),
      balazardEpsilon_one, sub_zero]
  rw [hsum, h]
  field_simp
  ring

end TauCeti
