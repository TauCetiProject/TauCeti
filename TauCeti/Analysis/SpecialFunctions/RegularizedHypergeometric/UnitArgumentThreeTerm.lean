/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence

/-!
# Three-term relations for `₃F₂` at unit argument

Two linear relations between values at `z = 1` of the regularized function
`𝐅({a, b, c}; {d, e}; z) = regularizedHGFun {a, b, c} {d, e} z` whose lower parameters differ by
integers (DLMF 16.4.12, 16.4.13). They are not contiguous relations of the functions: they hold at
`z = 1` only. In the regularized form they hold for all complex parameters with
`Re(d + e - a - b - c) > 1`, respectively `> 0`, where every series converges absolutely. The
classical forms for `₃F₂(…; 1) = Γ(d) Γ(e) 𝐅(…; 1)` follow from the recurrence of `Γ`.

In each relation the combination of the coefficients of the series telescopes, so its partial
sum up to `N` is a single boundary term, which tends to `0` by the size of the coefficients
(`Complex.tendsto_regularizedHGFunCoeff_atTop_nhds_zero`).

## Main results

* `Complex.regularizedHGFun_one_three_term_lower`: for `Re(d + e - a - b - c) > 1`,
  `(a - d)(b - d)(c - d)(d 𝐅(d + 1) - 𝐅(d)) + a b c 𝐅(d) =
  d (a + b + c - d - e + 1)((d - 1) 𝐅(d) - 𝐅(d - 1))`, with `𝐅(d') = 𝐅({a, b, c}; {d', e}; 1)`.
* `Complex.regularizedHGFun_one_eq_three_term`: for `Re(d + e - a - b - c) > 0`,
  `𝐅({a, b, c}; {d, e}; 1) = c (e - a) 𝐅({a, b + 1, c + 1}; {d + 1, e + 1}; 1) +
  (d - c) 𝐅({a, b + 1, c}; {d + 1, e}; 1)`.
* `Complex.regularizedHGFun_three_term_16_4_12`, `Complex.regularizedHGFun_three_term_16_4_13`:
  DLMF 16.4.12 and 16.4.13 for `Γ(d) Γ(e) 𝐅(…; 1)`.

## References

* [NIST DLMF, equations 16.4.12 and 16.4.13](https://dlmf.nist.gov/16.4).

Adapted from `DLMF/GeneralizedHypergeometric/UnitArgument.lean`
(`generalizedHypergeometric_3F2_unit_recurrence`,
`generalizedHypergeometric_3F2_unit_recurrence_two`) in
[lean-DLMF](https://github.com/bjbraams/lean-DLMF).
-/

public section

open Filter Finset
open scoped Topology Nat

namespace Complex

/-- The coefficients of the three series of `regularizedHGFun_one_eq_three_term` telescope: past
the constant term, their combination is `a c` times a difference of consecutive coefficients of
`𝐅({a + 1, b + 1, c + 1}; {d + 1, e + 1})`. -/
private theorem regularizedHGFunCoeff_three_term_succ (a b c d e : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {a, b, c} {d, e} (n + 1) -
      c * (e - a) * regularizedHGFunCoeff {a, b + 1, c + 1} {d + 1, e + 1} (n + 1) -
      (d - c) * regularizedHGFunCoeff {a, b + 1, c} {d + 1, e} (n + 1) =
      a * c * (regularizedHGFunCoeff {a + 1, b + 1, c + 1} {d + 1, e + 1} (n + 1) -
        regularizedHGFunCoeff {a + 1, b + 1, c + 1} {d + 1, e + 1} n) := by
  have hΓ {s t : ℂ} (h : s + 1 = t) : (Gamma s)⁻¹ = s * (Gamma t)⁻¹ :=
    h ▸ one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s
  have hp (x : ℂ) : (ascPochhammer ℂ (n + 1)).eval x = x * (ascPochhammer ℂ n).eval (x + 1) := by
    simp [ascPochhammer_succ_left]
  simp only [regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, div_eq_mul_inv,
    mul_inv]
  rw [ascPochhammer_succ_eval n (a + 1), ascPochhammer_succ_eval n (b + 1),
    ascPochhammer_succ_eval n (c + 1), hp a, hp b, hp c, Nat.factorial_succ,
    hΓ (s := d + ((n + 1 : ℕ) : ℂ)) (t := d + 1 + ((n + 1 : ℕ) : ℂ)) (by ring),
    hΓ (s := e + ((n + 1 : ℕ) : ℂ)) (t := e + 1 + ((n + 1 : ℕ) : ℂ)) (by ring),
    hΓ (s := d + 1 + (n : ℂ)) (t := d + 1 + ((n + 1 : ℕ) : ℂ)) (by push_cast; ring),
    hΓ (s := e + 1 + (n : ℂ)) (t := e + 1 + ((n + 1 : ℕ) : ℂ)) (by push_cast; ring)]
  push_cast
  field_simp
  ring

/-- The constant terms of the three series of `regularizedHGFun_one_eq_three_term`. -/
private theorem regularizedHGFunCoeff_three_term_zero (a b c d e : ℂ) :
    regularizedHGFunCoeff {a, b, c} {d, e} 0 -
      c * (e - a) * regularizedHGFunCoeff {a, b + 1, c + 1} {d + 1, e + 1} 0 -
      (d - c) * regularizedHGFunCoeff {a, b + 1, c} {d + 1, e} 0 =
      a * c * regularizedHGFunCoeff {a + 1, b + 1, c + 1} {d + 1, e + 1} 0 := by
  simp only [regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, div_eq_mul_inv,
    mul_inv]
  simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_zero,
    add_zero, Nat.cast_one, inv_one, one_mul, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one d,
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one e]
  ring

/-- The coefficients of the three series of `regularizedHGFun_one_three_term_lower` telescope:
their combination is `d (Tₙ₊₁ - Tₙ)` with `Tₙ = n (e + n - 1) Cₙ`, `Cₙ` the coefficients of
`𝐅({a, b, c}; {d, e})`. -/
private theorem regularizedHGFunCoeff_three_term_lower (a b c d e : ℂ) (n : ℕ) :
    (a - d) * (b - d) * (c - d) * (d * regularizedHGFunCoeff {a, b, c} {d + 1, e} n -
        regularizedHGFunCoeff {a, b, c} {d, e} n) +
      a * b * c * regularizedHGFunCoeff {a, b, c} {d, e} n -
      d * (a + b + c - d - e + 1) * ((d - 1) * regularizedHGFunCoeff {a, b, c} {d, e} n -
        regularizedHGFunCoeff {a, b, c} {d - 1, e} n) =
      d * ((n + 1) * (e + n) * regularizedHGFunCoeff {a, b, c} {d, e} (n + 1) -
        n * (e + n - 1) * regularizedHGFunCoeff {a, b, c} {d, e} n) := by
  have hΓ {s t : ℂ} (h : s + 1 = t) : (Gamma s)⁻¹ = s * (Gamma t)⁻¹ :=
    h ▸ one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s
  simp only [regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, div_eq_mul_inv,
    mul_inv]
  rw [ascPochhammer_succ_eval n a, ascPochhammer_succ_eval n b, ascPochhammer_succ_eval n c,
    Nat.factorial_succ, hΓ (s := d - 1 + (n : ℂ)) (t := d + n) (by ring),
    hΓ (s := d + (n : ℂ)) (t := d + 1 + n) (by ring),
    hΓ (s := e + (n : ℂ)) (t := e + ((n + 1 : ℕ) : ℂ)) (by push_cast; ring),
    show d + ((n + 1 : ℕ) : ℂ) = d + 1 + n by push_cast; ring]
  push_cast
  field_simp
  ring

/-- The series of `𝐅({x, y, z}; {u, v}; 1)` converges to its value when
`Re(u + v - x - y - z) > 0`. -/
private theorem hasSum_regularizedHGFunCoeff_one {x y z u v : ℂ}
    (h : 0 < (u + v - x - y - z).re) :
    HasSum (regularizedHGFunCoeff {x, y, z} {u, v}) (regularizedHGFun {x, y, z} {u, v} 1) := by
  have hγ : 0 < (({u, v} : Multiset ℂ).sum - ({x, y, z} : Multiset ℂ).sum).re := by
    convert h using 2
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    ring
  simpa using hasSum_regularizedHGFun_of_re_pos (by simp) hγ (z := 1) (by simp)

/-- **DLMF 16.4.13 for the regularized function.** For `Re(d + e - a - b - c) > 0`,
`𝐅({a, b, c}; {d, e}; 1) = c (e - a) 𝐅({a, b + 1, c + 1}; {d + 1, e + 1}; 1) +
(d - c) 𝐅({a, b + 1, c}; {d + 1, e}; 1)`, for all complex parameters. -/
theorem regularizedHGFun_one_eq_three_term {a b c d e : ℂ} (h : 0 < (d + e - a - b - c).re) :
    regularizedHGFun {a, b, c} {d, e} 1 =
      c * (e - a) * regularizedHGFun {a, b + 1, c + 1} {d + 1, e + 1} 1 +
        (d - c) * regularizedHGFun {a, b + 1, c} {d + 1, e} 1 := by
  have h0 := hasSum_regularizedHGFunCoeff_one h
  have h1 := hasSum_regularizedHGFunCoeff_one (x := a) (y := b + 1) (z := c + 1) (u := d + 1)
    (v := e + 1) (by convert h using 2; ring)
  have h2 := hasSum_regularizedHGFunCoeff_one (x := a) (y := b + 1) (z := c) (u := d + 1) (v := e)
    (by convert h using 2; ring)
  have hD := ((h0.sub (h1.mul_left (c * (e - a)))).sub (h2.mul_left (d - c))).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  -- The partial sums telescope to `a c` times a coefficient of a series whose terms tend to `0`.
  have hsum (N : ℕ) : ∑ n ∈ range (N + 1), (regularizedHGFunCoeff {a, b, c} {d, e} n -
      c * (e - a) * regularizedHGFunCoeff {a, b + 1, c + 1} {d + 1, e + 1} n -
      (d - c) * regularizedHGFunCoeff {a, b + 1, c} {d + 1, e} n) =
      a * c * regularizedHGFunCoeff {a + 1, b + 1, c + 1} {d + 1, e + 1} N := by
    induction N with
    | zero => simpa using regularizedHGFunCoeff_three_term_zero a b c d e
    | succ N ih =>
      rw [sum_range_succ, ih, regularizedHGFunCoeff_three_term_succ]
      ring
  have hT := (tendsto_regularizedHGFunCoeff_atTop_nhds_zero (a := {a + 1, b + 1, c + 1})
    (b := {d + 1, e + 1}) (by simp) ?_).const_mul (a * c)
  · rw [mul_zero] at hT
    have := tendsto_nhds_unique (hD.congr fun N ↦ hsum N) hT
    linear_combination this
  · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, sub_re,
      add_re, one_re] at h ⊢
    linarith

/-- For `Re(d + e - a - b - c) > 1` the boundary terms `N (e + N - 1) C_N` of
`regularizedHGFun_one_three_term_lower`, with `C_N` the coefficients of `𝐅({a, b, c}; {d, e})`,
tend to `0`. -/
private theorem tendsto_boundary_regularizedHGFunCoeff {a b c d e : ℂ}
    (h : 1 < (d + e - a - b - c).re) :
    Tendsto (fun N : ℕ ↦ N * (e + N - 1) * regularizedHGFunCoeff {a, b, c} {d, e} N) atTop
      (𝓝 0) := by
  -- `(e - 1 + N) C_N` lowers `e` by one, then `N C_N` raises every parameter by one.
  have key (m : ℕ) : ((m + 1 : ℕ) : ℂ) * (e + ((m + 1 : ℕ) : ℂ) - 1) *
      regularizedHGFunCoeff {a, b, c} {d, e} (m + 1) =
      a * b * c * regularizedHGFunCoeff {a + 1, b + 1, c + 1} {e, d + 1} m := by
    have h1 := mul_regularizedHGFunCoeff_of_mem_right {a, b, c} (m + 1) (u := e) (b := {e, d})
      (by simp)
    have h2 := mul_regularizedHGFunCoeff (a := {a, b, c}) (b := {e - 1, d}) m
    rw [Multiset.pair_comm d e]
    simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, sub_add_cancel]
      at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    linear_combination (↑m + 1 : ℂ) * h1 + h2
  have hT := (tendsto_regularizedHGFunCoeff_atTop_nhds_zero (a := {a + 1, b + 1, c + 1})
    (b := {e, d + 1}) (by simp) ?_).const_mul (a * b * c)
  · rw [mul_zero] at hT
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hT.congr fun m ↦ (key m).symm
  · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, sub_re,
      add_re, one_re] at h ⊢
    linarith

/-- **DLMF 16.4.12 for the regularized function.** For `Re(d + e - a - b - c) > 1`, with
`𝐅(d') = 𝐅({a, b, c}; {d', e}; 1)`,
`(a - d)(b - d)(c - d)(d 𝐅(d + 1) - 𝐅(d)) + a b c 𝐅(d) =
d (a + b + c - d - e + 1)((d - 1) 𝐅(d) - 𝐅(d - 1))`, for all complex parameters. -/
theorem regularizedHGFun_one_three_term_lower {a b c d e : ℂ}
    (h : 1 < (d + e - a - b - c).re) :
    (a - d) * (b - d) * (c - d) * (d * regularizedHGFun {a, b, c} {d + 1, e} 1 -
        regularizedHGFun {a, b, c} {d, e} 1) + a * b * c * regularizedHGFun {a, b, c} {d, e} 1 =
      d * (a + b + c - d - e + 1) * ((d - 1) * regularizedHGFun {a, b, c} {d, e} 1 -
        regularizedHGFun {a, b, c} {d - 1, e} 1) := by
  have hre : (d + e - a - b - c).re = d.re + e.re - a.re - b.re - c.re := by simp
  have hp := hasSum_regularizedHGFunCoeff_one (x := a) (y := b) (z := c) (u := d + 1) (v := e)
    (by simp only [add_re, sub_re, one_re] at hre h ⊢; linarith)
  have h0 := hasSum_regularizedHGFunCoeff_one (x := a) (y := b) (z := c) (u := d) (v := e)
    (by linarith)
  have hm := hasSum_regularizedHGFunCoeff_one (x := a) (y := b) (z := c) (u := d - 1) (v := e)
    (by simp only [add_re, sub_re, one_re] at hre h ⊢; linarith)
  have hD := ((((hp.mul_left d).sub h0).mul_left ((a - d) * (b - d) * (c - d))).add
    (h0.mul_left (a * b * c))).sub (((h0.mul_left (d - 1)).sub hm).mul_left
      (d * (a + b + c - d - e + 1)))
  -- The partial sums telescope to the boundary term `d N (e + N - 1) C_N`.
  have hsum (N : ℕ) : ∑ n ∈ range N, ((a - d) * (b - d) * (c - d) *
      (d * regularizedHGFunCoeff {a, b, c} {d + 1, e} n -
        regularizedHGFunCoeff {a, b, c} {d, e} n) +
      a * b * c * regularizedHGFunCoeff {a, b, c} {d, e} n -
      d * (a + b + c - d - e + 1) * ((d - 1) * regularizedHGFunCoeff {a, b, c} {d, e} n -
        regularizedHGFunCoeff {a, b, c} {d - 1, e} n)) =
      d * (N * (e + N - 1) * regularizedHGFunCoeff {a, b, c} {d, e} N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, regularizedHGFunCoeff_three_term_lower]
      push_cast
      ring
  have hT := (tendsto_boundary_regularizedHGFunCoeff h).const_mul d
  rw [mul_zero] at hT
  have := tendsto_nhds_unique (hD.tendsto_sum_nat.congr fun N ↦ hsum N) hT
  linear_combination this

/-- **DLMF 16.4.12**, with `₃F₂(a, b, c; d', e; 1)` written as
`F(d') = Γ(d') Γ(e) 𝐅({a, b, c}; {d', e}; 1)`: for `d ≠ 0, 1` and `Re(d + e - a - b - c) > 1`,
`(a - d)(b - d)(c - d)(F(d + 1) - F(d)) + a b c F(d) =
d (d - 1)(a + b + c - d - e + 1)(F(d) - F(d - 1))`. When `e` is a pole of `Γ` both sides are
`0`. -/
theorem regularizedHGFun_three_term_16_4_12 {a b c d e : ℂ} (hd₀ : d ≠ 0) (hd₁ : d ≠ 1)
    (h : 1 < (d + e - a - b - c).re) :
    let F : ℂ → ℂ := fun d' => Gamma d' * Gamma e * regularizedHGFun {a, b, c} {d', e} 1
    (a - d) * (b - d) * (c - d) * (F (d + 1) - F d) + a * b * c * F d =
      d * (d - 1) * (a + b + c - d - e + 1) * (F d - F (d - 1)) := by
  intro F
  have hd : Gamma d = (d - 1) * Gamma (d - 1) := by
    simpa using Gamma_add_one (d - 1) (sub_ne_zero.2 hd₁)
  simp only [F, Gamma_add_one d hd₀, hd]
  linear_combination (d - 1) * Gamma (d - 1) * Gamma e * regularizedHGFun_one_three_term_lower h

/-- **DLMF 16.4.13**, with `₃F₂(a, b, c; d, e; 1)` written as `Γ(d) Γ(e) 𝐅({a, b, c}; {d, e}; 1)`:
for `Re(d + e - a - b - c) > 0`,
`₃F₂(a, b, c; d, e; 1) = c (e - a) / (d e) ₃F₂(a, b + 1, c + 1; d + 1, e + 1; 1) +
(d - c) / d ₃F₂(a, b + 1, c; d + 1, e; 1)`. When `d` or `e` is a pole of `Γ` both sides are
`0`. -/
theorem regularizedHGFun_three_term_16_4_13 {a b c d e : ℂ} (h : 0 < (d + e - a - b - c).re) :
    Gamma d * Gamma e * regularizedHGFun {a, b, c} {d, e} 1 =
      c * (e - a) / (d * e) *
          (Gamma (d + 1) * Gamma (e + 1) * regularizedHGFun {a, b + 1, c + 1} {d + 1, e + 1} 1) +
        (d - c) / d * (Gamma (d + 1) * Gamma e * regularizedHGFun {a, b + 1, c} {d + 1, e} 1) := by
  -- `Γ(s + 1) / s = Γ(s)`, also at `s = 0` where both sides are `0`.
  have hΓ (s : ℂ) : Gamma (s + 1) / s = Gamma s := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · rw [Gamma_add_one s hs, mul_div_cancel_left₀ _ hs]
  calc _ = Gamma d * Gamma e * (c * (e - a) * regularizedHGFun {a, b + 1, c + 1} {d + 1, e + 1} 1 +
        (d - c) * regularizedHGFun {a, b + 1, c} {d + 1, e} 1) := by
          rw [regularizedHGFun_one_eq_three_term h]
    _ = _ := by
      rw [← hΓ d, ← hΓ e]
      ring

end Complex
