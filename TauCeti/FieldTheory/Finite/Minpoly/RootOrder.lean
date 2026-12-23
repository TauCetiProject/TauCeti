/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# Orders of the roots of polynomials over finite fields

Let `k` be a finite field with `q` elements and `x ≠ 0` a root of a nonzero polynomial `c` over
`k` in a field extension of `k`. Then `x ^ (q ^ d - 1) = 1` for some `1 ≤ d ≤ deg c`, the degree of
the minimal polynomial of `x`; so `x ^ (q ^ r! - 1) = 1` for every `r ≥ deg c`.

## Main results

* `TauCeti.FiniteField.exists_pow_card_pow_sub_one_eq_one`: `x ^ (q ^ d - 1) = 1` for some
  `1 ≤ d ≤ deg c`.
* `TauCeti.FiniteField.pow_card_pow_factorial_sub_one_eq_one`: `x ^ (q ^ r! - 1) = 1` when
  `deg c ≤ r`.
-/

public section

open Polynomial

namespace TauCeti.FiniteField

variable {k L : Type*} [Field k] [Finite k] [Field L] [Algebra k L] {c : k[X]} {x : L}

/-- A nonzero root `x` of a nonzero polynomial `c` over a finite field `k` with `q` elements has
`x ^ (q ^ d - 1) = 1` for some `1 ≤ d ≤ deg c`: the degree of its minimal polynomial. -/
theorem exists_pow_card_pow_sub_one_eq_one (hc : c ≠ 0) (hx : aeval x c = 0) (hx0 : x ≠ 0) :
    ∃ d ∈ Finset.Icc 1 c.natDegree, x ^ (Nat.card k ^ d - 1) = 1 := by
  have := Fintype.ofFinite k
  have hint : IsIntegral k x := (show IsAlgebraic k x from ⟨c, hc, hx⟩).isIntegral
  refine ⟨(minpoly k x).natDegree, Finset.mem_Icc.2 ⟨minpoly.natDegree_pos hint,
    natDegree_le_of_dvd (minpoly.dvd k x hx) hc⟩, ?_⟩
  have h := pow_card_pow_natDegree_minpoly k hint
  rw [← Nat.card_eq_fintype_card] at h
  refine mul_right_cancel₀ hx0 ?_
  rw [pow_sub_one_mul (pow_ne_zero _ Nat.card_pos.ne'), h, one_mul]

/-- A nonzero root `x` of a nonzero polynomial `c` of degree at most `r` over a finite field `k`
with `q` elements has `x ^ (q ^ r! - 1) = 1`. -/
theorem pow_card_pow_factorial_sub_one_eq_one (hc : c ≠ 0) (hx : aeval x c = 0) (hx0 : x ≠ 0)
    {r : ℕ} (hr : c.natDegree ≤ r) : x ^ (Nat.card k ^ r.factorial - 1) = 1 := by
  obtain ⟨d, hd, hxd⟩ := exists_pow_card_pow_sub_one_eq_one hc hx hx0
  obtain ⟨hd1, hdc⟩ := Finset.mem_Icc.1 hd
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hd1 (hdc.trans hr)
  obtain ⟨t, ht⟩ : Nat.card k ^ d - 1 ∣ Nat.card k ^ r.factorial - 1 := by
    simpa only [hm, pow_mul, one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card k ^ d) 1 m
  rw [ht, pow_mul, hxd, one_pow]

end TauCeti.FiniteField
