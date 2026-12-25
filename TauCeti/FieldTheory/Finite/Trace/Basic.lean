/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The trace of an extension of finite fields

For an extension `L / K` of finite fields, every element of `K` is the trace of the same number
`Nat.card L / Nat.card K` of elements of `L`. The rest of the file is about the absolute trace.
Let `F` be a field with `p ^ m` elements, `p` prime. The map `T x = ∑_{i < m} x ^ (p ^ i)` is the
absolute trace from `F` to its prime field: it is additive, `T x` lies in the prime field, so
`T x ^ p = T x`, and every value in the prime field is taken by exactly `p ^ (m - 1)` elements.

## Main results

* `TauCeti.FiniteField.ncard_trace_eq_mul`: for `L / K` finite fields and `t : K`, the number of
  `x : L` of trace `t`, multiplied by `Nat.card K`, is `Nat.card L`.
* `TauCeti.FiniteField.algebraMap_trace_eq_sum_pow_pow`: in a field with `p ^ m` elements, the
  trace to `ZMod p` is `∑_{i < m} x ^ (p ^ i)`.
* `TauCeti.FiniteField.sum_pow_pow_pow_eq`: `T x ^ p = T x`.
* `TauCeti.FiniteField.ncard_sum_pow_pow_eq_mul`: for `c ^ p = c`, the fibre of `T` over `c`
  has `p ^ m / p` elements, stated as `#{x | T x = c} * p = p ^ m`.
* `TauCeti.FiniteField.sum_pow_two_pow_eq_zero_or_eq_one`: for `p = 2`, `T x` is `0` or `1`.

## Implementation notes

The trace of `L / K` is surjective, so its fibres are cosets of its kernel. The map `T` is
identified with Mathlib's trace `Algebra.trace (ZMod p) F`, and its fibres are counted by the case
`K = ZMod p`.

## References

Both treat the case `p = 2`.

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, Exercise 14.16, pp. 423–424.
* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, version 2, 2008,
  §20.4.2, (20.4), p. 532.
-/

public section

open Finset

namespace TauCeti.FiniteField

/-- **The fibres of the trace.** For an extension `L / K` of finite fields, every `t : K` is the
trace of exactly `Nat.card L / Nat.card K` elements of `L`. -/
theorem ncard_trace_eq_mul (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] (t : K) :
    {x : L | Algebra.trace K L x = t}.ncard * Nat.card K = Nat.card L := by
  have : Finite K := .of_injective _ (algebraMap K L).injective
  let tr : L →+ K := (Algebra.trace K L).toAddMonoidHom
  have htr : Function.Surjective tr := Algebra.trace_surjective K L
  obtain ⟨a, ha⟩ := htr t
  rw [← AddSubgroup.card_ker_mul_card_of_surjective htr, ← tr.card_fiber_eq_card_ker ha,
    ← Nat.card_coe_set_eq, Set.coe_ofPred]
  simp only [tr, LinearMap.toAddMonoidHom_coe]

variable {F : Type*} [Field F] {p m : ℕ} [hp : Fact p.Prime]

/-- **The absolute trace of a finite field.** In a field with `p ^ m` elements, `p` prime, the
trace to `ZMod p` is `∑_{i < m} x ^ (p ^ i)`. -/
theorem algebraMap_trace_eq_sum_pow_pow [Algebra (ZMod p) F] (hF : Nat.card F = p ^ m) (x : F) :
    algebraMap (ZMod p) F (Algebra.trace (ZMod p) F x) = ∑ i ∈ range m, x ^ p ^ i := by
  have := TauCeti.finite_of_natCard_eq_pow hp.out.ne_zero hF
  have hm : Module.finrank (ZMod p) F = m := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hF
    exact Nat.pow_right_injective hp.out.two_le hF
  rw [_root_.FiniteField.algebraMap_trace_eq_sum_pow, hm, Nat.card_zmod]

/-- In a field with `p ^ m` elements, `p` prime, `T x = ∑_{i < m} x ^ (p ^ i)` satisfies
`T x ^ p = T x`: it lies in the prime field. -/
theorem sum_pow_pow_pow_eq (hF : Nat.card F = p ^ m) (x : F) :
    (∑ i ∈ range m, x ^ p ^ i) ^ p = ∑ i ∈ range m, x ^ p ^ i := by
  have := charP_of_natCard_eq_prime_pow hF
  let := ZMod.algebra F p
  rw [← algebraMap_trace_eq_sum_pow_pow hF, ← map_pow, ZMod.pow_card]

/-- **The fibres of the absolute trace.** In a field with `p ^ m` elements, `p` prime, every `c`
with `c ^ p = c` is the value of `T x = ∑_{i < m} x ^ (p ^ i)` at exactly `p ^ m / p` elements
`x`. -/
theorem ncard_sum_pow_pow_eq_mul (hF : Nat.card F = p ^ m) {c : F} (hc : c ^ p = c) :
    {x : F | ∑ i ∈ range m, x ^ p ^ i = c}.ncard * p = p ^ m := by
  have := TauCeti.finite_of_natCard_eq_pow hp.out.ne_zero hF
  have := charP_of_natCard_eq_prime_pow hF
  let := ZMod.algebra F p
  -- `c` lies in the prime field, so it is the image of some `t : ZMod p`.
  obtain ⟨t, rfl⟩ : c ∈ Set.range (algebraMap (ZMod p) F) := by
    rwa [← pow_card_eq_self_iff_mem_range_algebraMap, ZMod.card]
  simp only [← algebraMap_trace_eq_sum_pow_pow hF, (algebraMap (ZMod p) F).injective.eq_iff]
  simpa only [Nat.card_zmod, hF] using ncard_trace_eq_mul (ZMod p) F t

omit hp in
/-- In a field with `2 ^ m` elements, `T x = ∑_{i < m} x ^ (2 ^ i)` is `0` or `1`. -/
theorem sum_pow_two_pow_eq_zero_or_eq_one (hF : Nat.card F = 2 ^ m) (x : F) :
    ∑ i ∈ range m, x ^ 2 ^ i = 0 ∨ ∑ i ∈ range m, x ^ 2 ^ i = 1 := by
  have h := sum_pow_pow_pow_eq hF x
  rw [sq, ← isIdempotentElem_iff] at h
  exact IsIdempotentElem.iff_eq_zero_or_one.mp h

end TauCeti.FiniteField
