/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-!
# Valuations of the factors of a prime power

Let `K` be a number field and `v` a height-one prime of the ring of integers `𝓞 K`.
If integers `x` and `y` satisfy `x * y = p ^ n` and `p ∉ v.asIdeal`, the quotient
`(x : K) / (y : K)` has `v`-adic valuation one. This file defines no new notions.

## Main definitions

None.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.valuation_div_eq_one_of_mul_eq_pow_of_notMem`:
  for `x * y = p ^ n` and `p ∉ v.asIdeal`, the quotient `(x : K) / (y : K)` has valuation
  one at `v`.
-/

public section

open scoped NumberField

/-- Let `K` be a number field, `v` a height-one prime of `𝓞 K`, and `x`, `y`, `p` elements
of `𝓞 K` with `x * y = p ^ n` and `p ∉ v.asIdeal`. Then the quotient `(x : K) / (y : K)` has
`v`-adic valuation one. -/
theorem IsDedekindDomain.HeightOneSpectrum.valuation_div_eq_one_of_mul_eq_pow_of_notMem
    {K : Type*} [Field K] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x y p : 𝓞 K) (n : ℕ) (hprod : x * y = p ^ n) (hp : p ∉ v.asIdeal) :
    v.valuation K ((x : K) / (y : K)) = 1 := by
  -- A prime ideal that contains `p ^ n` contains `p`, so `x * y` lies outside `v.asIdeal`.
  have hxy : x * y ∉ v.asIdeal := by
    rw [hprod]
    exact fun h => hp (v.isPrime.mem_of_pow_mem n h)
  have hx : x ∉ v.asIdeal := fun h => hxy (v.asIdeal.mul_mem_right y h)
  have hy : y ∉ v.asIdeal := fun h => hxy (v.asIdeal.mul_mem_left x h)
  -- The membership in `v.asIdeal.primeCompl` is `x ∉ v.asIdeal` by definitional unfolding.
  have hx1 : v.intValuation x = 1 :=
    (v.intValuation_eq_one_iff_mem_primeCompl x).mpr hx
  have hy1 : v.intValuation y = 1 :=
    (v.intValuation_eq_one_iff_mem_primeCompl y).mpr hy
  -- The coercion `𝓞 K → K` is `algebraMap` by definitional unfolding.
  have hxK : v.valuation K (x : K) = 1 :=
    (v.valuation_of_algebraMap (K := K) x).trans hx1
  have hyK : v.valuation K (y : K) = 1 :=
    (v.valuation_of_algebraMap (K := K) y).trans hy1
  rw [Valuation.map_div, hxK, hyK, div_one]
