/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Laguerre polynomials with degree-dependent parameter and their generating function

For natural numbers `k` and `l`, the Laguerre polynomial `L_l^{(k-l)}` has the binomial form
`L_l^{(k-l)}(x) = ∑_{s ≤ min(k, l)} C(k, s) (-x)^{l-s} / (l - s)!`, which makes sense also for
`l > k`, where the parameter `k - l` is a negative integer. The product of `e^{uz}` with
`(z + c)^k` has the Cauchy-product coefficients
`∑_{s ≤ min(k, l)} C(k, s) c^{k-s} u^{l-s} / (l - s)!`, and at `c = 1`, `u = -x` this gives the
generating function `e^{-xz} (1 + z)^m = ∑ₙ L_n^{(m-n)}(x) zⁿ` (Miller, *Lie Theory and Special
Functions*, §4-2 (4.27), p. 87; Wawrzyńczyk (12.2.1), p. 429).

## Main results

* `TauCeti.hasSum_exp_mul_mul_add_pow`: the power series of `e^{uz} (z + c)^k`.
* `Polynomial.eval_laguerre_natCast_sub`: the binomial form of `L_l^{(k-l)}`.
* `Polynomial.hasSum_laguerre_generating`: `e^{-xz} (1 + z)^m = ∑ₙ L_n^{(m-n)}(x) zⁿ` for all
  complex `x`, `z`.

The results are adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/AffineHeisenberg/Miller.lean` (`hasSum_exp_mul_add_pow`, `laguerreExtended_eq_choose_sum`,
`hasSum_laguerre_generating`), rewritten for `Polynomial.laguerre`.
-/

public section

open scoped Nat

namespace TauCeti

/-- The power series of `e^{uz} (z + c)^k`: its coefficient of `zˡ` is
`∑_{s ≤ min(k, l)} C(k, s) c^{k-s} u^{l-s} / (l - s)!`. -/
theorem hasSum_exp_mul_mul_add_pow (k : ℕ) (c u z : ℂ) :
    HasSum (fun l : ℕ ↦
      (∑ j ∈ Finset.range (min k l + 1),
        (k.choose j : ℂ) * c ^ (k - j) * u ^ (l - j) / (l - j)!) * z ^ l)
      (Complex.exp (u * z) * (z + c) ^ k) := by
  let b (j : ℕ) := (k.choose j : ℂ) * c ^ (k - j) * z ^ j
  let e (j : ℕ) := (u * z) ^ j / (j ! : ℂ)
  have hz (j : ℕ) (hj : j ∉ Finset.range (k + 1)) : b j = 0 := by
    have hkj : k < j := by simpa using hj
    simp [b, Nat.choose_eq_zero_of_lt hkj]
  have hb : HasSum b ((z + c) ^ k) := by
    have hb' : HasSum b (∑ j ∈ Finset.range (k + 1), b j) := hasSum_sum_of_ne_finset_zero hz
    rw [add_pow]
    convert hb' using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b]
    ring
  have he : HasSum e (Complex.exp (u * z)) := by
    simpa only [e, Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (u * z)
  have h := hasSum_sum_range_mul_of_summable_norm hb.summable.norm he.summable.norm
  rw [hb.tsum_eq, he.tsum_eq, mul_comm] at h
  refine h.congr_fun fun l ↦ ?_
  rw [Finset.sum_mul]
  have hsubset : Finset.range (min k l + 1) ⊆ Finset.range (l + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))
  rw [← Finset.sum_subset hsubset]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjl : j ≤ l := by have := Finset.mem_range.mp hj; omega
    have hp : z ^ l = z ^ j * z ^ (l - j) := by rw [← pow_add, Nat.add_sub_of_le hjl]
    simp only [b, e]
    rw [hp, mul_pow]
    ring
  · intro j hj hj'
    have hkj : k < j := by simp only [Finset.mem_range] at hj hj'; omega
    simp [b, Nat.choose_eq_zero_of_lt hkj]

end TauCeti

namespace Polynomial

/-- **The binomial form of `L_l^{(k-l)}`**: for natural numbers `k` and `l`,
`L_l^{(k-l)}(x) = ∑_{s ≤ min(k, l)} C(k, s) (-x)^{l-s} / (l - s)!`. -/
theorem eval_laguerre_natCast_sub (k l : ℕ) (x : ℂ) :
    (laguerre ((k : ℂ) - l) l).eval x =
      ∑ s ∈ Finset.range (min k l + 1), (k.choose s : ℂ) * (-x) ^ (l - s) / (l - s)! := by
  have hdeg : (laguerre ((k : ℂ) - l) l).natDegree < l + 1 :=
    Nat.lt_succ_of_le (natDegree_laguerre_le _ l)
  rw [eval_eq_sum_range' hdeg, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  -- the coefficient of `x^{l-s}`, with `(k - s + 1)_s = k (k - 1) ⋯ (k - s + 1)`
  have hterm (s : ℕ) (hs : s ≤ l) :
      (laguerre ((k : ℂ) - l) l).coeff (l - s) * x ^ (l - s) =
        (k.choose s : ℂ) * (-x) ^ (l - s) / (l - s)! := by
    have hls : l - (l - s) = s := by omega
    have hpoch : (ascPochhammer ℂ s).eval ((k : ℂ) - l + ((l - s : ℕ) : ℂ) + 1) =
        (k.descFactorial s : ℂ) := by
      rw [Nat.cast_sub hs, show (k : ℂ) - l + (l - s) + 1 = (k : ℂ) - s + 1 by ring,
        ← descPochhammer_eval_eq_ascPochhammer, descPochhammer_eval_eq_descFactorial]
    rw [coeff_laguerre_of_le_eq_algebraMap_mul_eval _ (Nat.sub_le l s), hls, hpoch,
      Nat.descFactorial_eq_factorial_mul_choose, neg_pow x, map_div₀, map_one, map_mul,
      map_natCast, map_natCast]
    have hsf : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    have hlf : ((l - s)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (l - s).factorial_ne_zero
    push_cast
    field_simp
  have hsubset : Finset.range (min k l + 1) ⊆ Finset.range (l + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))
  rw [← Finset.sum_subset hsubset]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have := Finset.mem_range.mp hs
    exact hterm s (by omega)
  · intro s hs hs'
    have hsl : s ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hks : k < s := by simp only [Finset.mem_range] at hs'; omega
    rw [hterm s hsl, Nat.choose_eq_zero_of_lt hks]
    simp

/-- **The generating function of `L_n^{(m-n)}`**: `e^{-xz} (1 + z)^m = ∑ₙ L_n^{(m-n)}(x) zⁿ` for
all complex `x` and `z` (Miller (4.27); Wawrzyńczyk (12.2.1)). -/
theorem hasSum_laguerre_generating (m : ℕ) (x z : ℂ) :
    HasSum (fun n : ℕ ↦ (laguerre ((m : ℂ) - n) n).eval x * z ^ n)
      (Complex.exp (-x * z) * (1 + z) ^ m) := by
  have h := TauCeti.hasSum_exp_mul_mul_add_pow m 1 (-x) z
  rw [add_comm z 1] at h
  refine h.congr_fun fun n ↦ ?_
  simp [eval_laguerre_natCast_sub]

end Polynomial
