/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.UnitCircle
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Gauss.Series
import TauCeti.NumberTheory.Harmonic.Basic
import TauCeti.NumberTheory.Harmonic.Asymptotics
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# Gauss's digamma theorem

For integers `0 < p ≤ q`, the digamma function at the rational point `p/q` is (Gauss's digamma
theorem; Andrews–Askey–Roy, Thm. 1.2.7, (1.2.16); DLMF 5.4.19)

  `ψ(p/q) = -γ - log q - (π/2) cot(πp/q) + ½ ∑_{k=1}^{q-1} cos(2πkp/q) log(2 - 2 cos(2πk/q))`.

At `p = q` the Fourier weights are one and the real sum, including its factor `½`, is
`log q`, which cancels `-log q`; Lean's `cot π = 0` then gives `ψ(1) = -γ`.
It comes from the complex form
`ψ(p/q) = -γ - log q + ∑_{k=1}^{q-1} e^{-2πikp/q} log(1 - e^{2πik/q})`, which is obtained from
Gauss's series `ψ(s) + γ = ∑_{n ≥ 0} (1/(n + 1) - 1/(s + n))` at `s = p/q`: the roots-of-unity
filter `IsPrimitiveRoot.natCast_mul_sum_range_mul_add` writes `∑_{n < N} q/(qn + p)` through the
partial sums of the logarithmic series `∑ ωʲ/j` at the `q`-th roots of unity `ω`; at `ω = 1` they
are harmonic numbers, with `H_N - H_{qN} → -log q`, and at `ω ≠ 1` they tend to `-log(1 - ω)` on
the unit circle (`Complex.tendsto_sum_range_taylorSeries_neg_log`). Adding the complex forms at
`p` and `q - p` and the reflection formula `ψ(1 - s) - ψ(s) = π cot(πs)` gives the real form
for `0 < p < q` (Jensen's argument, Andrews–Askey–Roy, pp. 14–15). The endpoint follows
separately from the complex form at `ψ(1)`, whose logarithmic sum equals `log q`.

## Main results

* `Complex.digamma_rat_eq_neg_eulerMascheroniConstant_sub_log_add_sum`: the complex form,
  for `0 < p ≤ q`.
* `Complex.digamma_rat`: Gauss's digamma theorem, for `0 < p ≤ q`.

## Attribution

Adapted from B. Braams, `lean-DLMF` (https://github.com/bjbraams/lean-DLMF),
`DLMF/Gamma/SpecialValues.lean` (`digamma_rat_complex`, `digamma_rat`, `gaussRoot_pow_add_pow`,
`log_one_sub_gaussRoot_pow_re`), where the theorem is stated for the real digamma function and
`p < q`. The general filter in Tau Ceti generalizes Braams’s `sum_gaussRoot_block` and
`sum_gaussRoot_filtered`; the limit on the unit circle is taken from Tau Ceti’s general lemmas.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge, 1999, Theorem 1.2.7,
  pp. 13–15.
* NIST *Digital Library of Mathematical Functions*, 5.4.19.
-/

public section

open Filter Finset Topology
open scoped Real

namespace Complex

/-! ### The complex form -/

/-- The partial sums of Gauss's series at `p/q`, split by the roots-of-unity filter into a
difference of harmonic numbers and the partial sums of the logarithmic series at the `q`-th
roots of unity `ζᵏ ≠ 1`. -/
private theorem sum_range_gaussSeries_div_eq {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (N : ℕ) :
    ∑ n ∈ range N, (1 / ((n : ℂ) + 1) - 1 / ((p : ℂ) / q + n)) =
      (harmonic N : ℂ) - harmonic (q * N) -
        ∑ k ∈ Ico 1 q, cexp (2 * π * I / q) ^ (k * (q - p)) *
          (cexp (2 * π * I / q) ^ k *
            ∑ j ∈ range (q * N), cexp (2 * π * I / q) ^ (k * j) * ((j : ℂ) + 1)⁻¹) := by
  set ζ := cexp (2 * π * I / q)
  have hq : q ≠ 0 := by omega
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hfilt := (isPrimitiveRoot_exp q hq).natCast_mul_sum_range_mul_add
    (fun j ↦ ((j : ℂ) + 1)⁻¹) (r := p - 1) (by omega) N
  rw [sum_range_eq_add_Ico (fun k ↦ ζ ^ (k * (q - (p - 1))) *
    ∑ j ∈ range (q * N), ζ ^ (k * j) * ((j : ℂ) + 1)⁻¹) (by omega)] at hfilt
  have hsub : q - (p - 1) = q - p + 1 := by omega
  simp only [zero_mul, pow_zero, one_mul, hsub, mul_add, mul_one, pow_add] at hfilt
  have hterm (n : ℕ) : 1 / ((p : ℂ) / q + n) = q * (((q * n + (p - 1) : ℕ) : ℂ) + 1)⁻¹ := by
    have h : ((q * n + (p - 1) : ℕ) : ℂ) + 1 = q * n + p := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      ring
    have h' : (p : ℂ) / q + n = (q * n + p) / q := by
      simpa only [add_comm, mul_comm] using div_add' (p : ℂ) (n : ℂ) (q : ℂ) hq0
    rw [h, h', one_div_div, div_eq_mul_inv]
  simp only [sum_sub_distrib, hterm, ← mul_sum, hfilt, TauCeti.cast_harmonic_eq_sum_range]
  simp only [one_div, Nat.cast_add_one, mul_assoc, sub_add_eq_sub_sub]

/-- **Gauss's digamma theorem, complex form**: for integers `0 < p ≤ q`,
`ψ(p/q) = -γ - log q + ∑_{k=1}^{q-1} e^{-2πikp/q} log(1 - e^{2πik/q})` (Andrews–Askey–Roy,
(1.2.15)). At `p = q` the Fourier weights are one and the logarithmic sum equals `log q`,
cancelling `-log q` to give `ψ(1) = -γ`. -/
theorem digamma_rat_eq_neg_eulerMascheroniConstant_sub_log_add_sum {p q : ℕ}
    (hp : 0 < p) (hpq : p ≤ q) :
    digamma ((p : ℂ) / q) = -Real.eulerMascheroniConstant - Real.log q +
      ∑ k ∈ Ico 1 q, cexp (-(2 * π * I * k * p / q)) * log (1 - cexp (2 * π * I * k / q)) := by
  have hq : q ≠ 0 := by omega
  have hζ := isPrimitiveRoot_exp q hq
  set ζ := cexp (2 * π * I / q)
  have hs : ∀ m : ℕ, (p : ℂ) / q ≠ -m := ne_neg_natCast_of_re_pos (by
    rw [div_natCast_re, natCast_re]
    positivity)
  have h₁ : Tendsto (fun N ↦ ∑ n ∈ range N, (1 / ((n : ℂ) + 1) - 1 / ((p : ℂ) / q + n))) atTop
      (𝓝 (digamma ((p : ℂ) / q) + Real.eulerMascheroniConstant)) :=
    (hasSum_gaussSeries hs).tendsto_sum_nat
  have h₂ : Tendsto (fun N ↦ ∑ n ∈ range N, (1 / ((n : ℂ) + 1) - 1 / ((p : ℂ) / q + n))) atTop
      (𝓝 (((Real.log 1 - Real.log q : ℝ) : ℂ) -
        ∑ k ∈ Ico 1 q, ζ ^ (k * (q - p)) * -log (1 - ζ ^ k))) := by
    simp only [sum_range_gaussSeries_div_eq hp hpq]
    refine Tendsto.sub ?_ (tendsto_finsetSum _ fun k hk ↦ tendsto_const_nhds.mul ?_)
    · simpa only [one_mul, ofReal_sub, ofReal_ratCast, Nat.cast_one] using
        (TauCeti.tendsto_harmonic_mul_sub_harmonic_mul one_pos (Nat.pos_of_ne_zero hq)).ofReal
    have hk := mem_Ico.1 hk
    have hz : ‖ζ ^ k‖ ≤ 1 := by rw [norm_pow, hζ.norm'_eq_one hq, one_pow]
    have hz1 : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hk.1) hk.2
    have hM : Tendsto (fun N : ℕ ↦ q * N + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp
      (tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hq))
    refine ((tendsto_sum_range_taylorSeries_neg_log hz hz1).comp hM).congr fun N ↦ ?_
    simp only [Function.comp_apply, sum_range_succ', pow_zero, Nat.cast_zero, div_zero, add_zero,
      mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast
    rw [pow_succ', pow_mul, div_eq_mul_inv, mul_assoc]
  have hphase (k : ℕ) : ζ ^ (k * (q - p)) = cexp (-(2 * π * I * k * p / q)) :=
    Nat.exp_two_pi_I_div_pow_mul_sub q k p hpq
  have hroot (k : ℕ) : ζ ^ k = cexp (2 * π * I * k / q) := by
    rw [TauCeti.exp_two_pi_I_div_pow]
    congr 1
    ring
  have h := tendsto_nhds_unique h₁ h₂
  simp only [hphase, hroot, mul_neg, sum_neg_distrib, sub_neg_eq_add,
    Real.log_one, zero_sub, ofReal_neg] at h
  linear_combination h

/-! ### The real form -/

/-- Reflection relates the two Fourier sums also at the endpoint, where both phases are one
and `cot π = 0`. -/
private theorem sum_cexp_mul_log_reflection {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    ∑ k ∈ Ico 1 q, cexp (-(2 * π * I * k * ((q : ℂ) - p) / q)) *
        log (1 - cexp (2 * π * I * k / q)) =
      (∑ k ∈ Ico 1 q, cexp (-(2 * π * I * k * p / q)) *
        log (1 - cexp (2 * π * I * k / q))) + π * cot (π * ((p : ℂ) / q)) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rcases hpq.lt_or_eq with hpq | rfl
  · have hs : ∀ n : ℤ, (p : ℂ) / q ≠ n := by
      have hmem : (p : ℝ) / q ∈ Set.Ioo 0 1 :=
        ⟨by positivity, (div_lt_one (by positivity)).2 (by exact_mod_cast hpq)⟩
      intro n h
      apply TauCeti.ne_intCast_of_mem_Ioo_zero_one hmem n
      simpa only [div_natCast_re, natCast_re, intCast_re] using congrArg re h
    have hA := digamma_rat_eq_neg_eulerMascheroniConstant_sub_log_add_sum hp hpq.le
    have hB := digamma_rat_eq_neg_eulerMascheroniConstant_sub_log_add_sum
      (p := q - p) (q := q) (by omega) (by omega)
    rw [Nat.cast_sub hpq.le, sub_div, div_self hq', digamma_one_sub hs] at hB
    linear_combination hA - hB
  · have hexp (k : ℕ) : cexp (-(2 * π * I * k * p / p)) = 1 := by
      simpa using (Nat.exp_two_pi_I_div_pow_mul_sub p k p le_rfl).symm
    simp only [sub_self, mul_zero, zero_div, neg_zero, exp_zero, one_mul, hexp,
      div_self hq', mul_one, cot_eq_cos_div_sin, sin_pi, div_zero, mul_zero, add_zero]

/-- The real part of Gauss's theorem, from the paired phases and reflection. -/
private theorem re_digamma_rat {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    (digamma ((p : ℂ) / q)).re =
      -Real.eulerMascheroniConstant - Real.log q - π / 2 * Real.cot (π * p / q) +
        1 / 2 * ∑ k ∈ Ico 1 q,
          Real.cos (2 * π * k * p / q) * Real.log (2 - 2 * Real.cos (2 * π * k / q)) := by
  have hA := digamma_rat_eq_neg_eulerMascheroniConstant_sub_log_add_sum hp hpq
  have hB := sum_cexp_mul_log_reflection hp hpq
  have hcot : (π : ℂ) * cot (π * ((p : ℂ) / q)) = ((π * Real.cot (π * p / q) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cot]
    push_cast
    ring_nf
  have key : digamma ((p : ℂ) / q) + digamma ((p : ℂ) / q) + π * cot (π * ((p : ℂ) / q)) =
      ((-2 * Real.eulerMascheroniConstant - 2 * Real.log q : ℝ) : ℂ) + ∑ k ∈ Ico 1 q,
        ((2 * Real.cos (2 * π * k * p / q) : ℝ) : ℂ) * log (1 - cexp (2 * π * I * k / q)) := by
    have hpair :
        (∑ k ∈ Ico 1 q, cexp (-(2 * π * I * k * p / q)) *
          log (1 - cexp (2 * π * I * k / q))) +
        (∑ k ∈ Ico 1 q, cexp (-(2 * π * I * k * ((q : ℂ) - p) / q)) *
          log (1 - cexp (2 * π * I * k / q))) =
        ∑ k ∈ Ico 1 q, (2 * cos (2 * π * k * p / q)) *
          log (1 - cexp (2 * π * I * k / q)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul, Nat.exp_neg_two_pi_I_mul_sub_div, two_cos, add_comm]
      ring_nf
    have hcos (k : ℕ) : 2 * cos (2 * π * k * (p : ℂ) / q) =
        ((2 * Real.cos (2 * π * k * p / q) : ℝ) : ℂ) := by
      simp only [ofReal_mul, ofReal_cos, ofReal_div, ofReal_natCast, ofReal_ofNat]
    simp only [hcos] at hpair
    rw [← hpair, ofReal_sub, ofReal_mul, ofReal_mul, ofReal_neg, ofReal_ofNat]
    linear_combination 2 * hA - hB
  have hre := congrArg re (hcot ▸ key)
  simp only [add_re, ofReal_re, re_sum, re_ofReal_mul] at hre
  have hlog (k : ℕ) := Real.re_log_one_sub_exp_ofReal_mul_I_eq_inv_two_mul_log
    (2 * π * k / q)
  simp only [ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_natCast] at hlog
  have hphase (k : ℕ) : 2 * (π : ℂ) * I * k / q = (2 * π * k / q) * I := by ring
  simp_rw [hphase, hlog] at hre
  have h2 : ∑ k ∈ Ico 1 q, 2 * Real.cos (2 * π * k * p / q) *
      (2⁻¹ * Real.log (2 - 2 * Real.cos (2 * π * k / q))) = 2 * ∑ k ∈ Ico 1 q,
        1 / 2 * (Real.cos (2 * π * k * p / q) * Real.log (2 - 2 * Real.cos (2 * π * k / q))) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [mul_sum]
  linarith

/-- **Gauss's digamma theorem** (Andrews–Askey–Roy, Theorem 1.2.7, (1.2.16); DLMF 5.4.19): for
integers `0 < p ≤ q`,
`ψ(p/q) = -γ - log q - (π/2) cot(πp/q) + ½ ∑_{k=1}^{q-1} cos(2πkp/q) log(2 - 2 cos(2πk/q))`.
At `p = q` the cosine weights are one and the sum, including the factor `½`, equals `log q`.
It cancels `-log q`, and Lean's `cot π = 0` gives `ψ(1) = -γ`. -/
theorem digamma_rat {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    digamma ((p : ℂ) / q) =
      ((-Real.eulerMascheroniConstant - Real.log q - π / 2 * Real.cot (π * p / q) +
        1 / 2 * ∑ k ∈ Icc 1 (q - 1),
          Real.cos (2 * π * k * p / q) * Real.log (2 - 2 * Real.cos (2 * π * k / q)) : ℝ) : ℂ) := by
  have hI : Icc 1 (q - 1) = Ico 1 q :=
    Icc_sub_one_right_eq_Ico_of_not_isMin (not_isMin_of_lt (lt_of_lt_of_le hp hpq)) 1
  -- `ψ(p/q)` is real, so it is the cast of its real part
  have hreal : digamma ((p : ℂ) / q) = ((digamma ((p : ℂ) / q)).re : ℂ) := by
    rw [← ofReal_natCast p, ← ofReal_natCast q, ← ofReal_div, digamma_ofReal, ofReal_re]
  rw [hreal, ofReal_inj, hI]
  exact re_digamma_rat hp hpq

end Complex
