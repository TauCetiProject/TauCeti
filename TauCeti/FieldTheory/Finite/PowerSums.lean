/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.FieldTheory.Finite.Trace

/-!
# Power sums over finite fields

Let `F` be a finite field with `q` elements. Mathlib computes `∑ x, x ^ m = 0` for `m < q - 1`
(`FiniteField.sum_pow_lt_card_sub_one`) and the sums of powers over the units
(`FiniteField.sum_pow_units`). This file computes `∑ x, x ^ m` for every `0 < m`: the sum is `-1`
when `q - 1` divides `m` and `0` otherwise. In particular for `m < 2 (q - 1)` the sum is `-1`
at `m = q - 1` and `0` otherwise. Consequently the sum of the values of a polynomial of degree
below `2 (q - 1)` is minus its coefficient of `X ^ (q - 1)`; this computes point counts of curves
modulo the characteristic. The power sums also give two sums used for Jacobi and Gauss sums.

## Main results

* `TauCeti.FiniteField.sum_pow_of_pos`: `∑ x, x ^ m = if q - 1 ∣ m then -1 else 0` for `0 < m`.
* `TauCeti.FiniteField.sum_pow_of_lt`: `∑ x, x ^ m = if m = q - 1 then -1 else 0` for
  `m < 2 (q - 1)`.
* `TauCeti.FiniteField.sum_eval_of_natDegree_lt`: `∑ x, g(x) = -g.coeff (q - 1)` for a polynomial
  `g` of degree below `2 (q - 1)`.
* `TauCeti.FiniteField.injective_iff_sum_pow`: a map `a : F → F` is injective exactly when
  `∑ c, a c ^ t = 0` for `t < q - 1` and `∑ c, a c ^ (q - 1) ≠ 0` (Lidl and Niederreiter,
  *Finite Fields*, 2nd ed., Lemma 7.3, p. 349, with the weaker last condition).
* `TauCeti.FiniteField.sum_pow_eq_zero_of_not_dvd`: for `p` the characteristic, the power sums
  `∑ c, a c ^ t` with `1 ≤ t ≤ q - 2` and `p ∤ t` determine whether all `∑ c, a c ^ t` with
  `t < q - 1` vanish.
* `TauCeti.FiniteField.sum_pow_mul_one_sub_pow`: `∑ y, y ^ (q - 2) (1 - y) ^ n = n` for
  `n ≤ q - 1`.
* `TauCeti.FiniteField.sum_pow_mul_trace`: `∑ x, x ^ (q - 2) Tr(x) = -1`, where `Tr` is the trace
  to the prime field `𝔽_p`. Since `x ^ (q - 2) = x⁻¹` for `x ≠ 0` and `Tr(0) = 0`, this is
  `∑ x⁻¹ Tr(x) = -1`.
-/

public section

open Finset

namespace TauCeti

namespace FiniteField

variable {F : Type*} [Field F] [Fintype F]

/-- The power sums `∑ x, x ^ m` of a finite field of cardinality `q`, for `0 < m`: the sum is `-1`
when `q - 1` divides `m` and `0` otherwise. -/
theorem sum_pow_of_pos {m : ℕ} (hm : 0 < m) :
    ∑ x : F, x ^ m = if Fintype.card F - 1 ∣ m then -1 else 0 := by
  classical
  rw [← _root_.FiniteField.sum_pow_units]
  let ι : Fˣ ↪ F := ⟨(↑), Units.val_injective⟩
  refine Eq.trans ?_ (Finset.sum_map univ ι (· ^ m))
  refine (Finset.sum_subset (subset_univ _) fun x _ hx ↦ ?_).symm
  have : x = 0 := by
    by_contra h
    exact hx (mem_map.2 ⟨Units.mk0 x h, mem_univ _, rfl⟩)
  simp [this, hm.ne']

/-- The power sums `∑ x, x ^ m` of a finite field of cardinality `q`, for `m < 2 (q - 1)`. -/
theorem sum_pow_of_lt {m : ℕ} (hm' : m < 2 * (Fintype.card F - 1)) :
    ∑ x : F, x ^ m = if m = Fintype.card F - 1 then -1 else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := Fintype.one_lt_card (α := F)
    rw [_root_.FiniteField.sum_pow_lt_card_sub_one _ _ (by omega), ite_eq_right (by omega)]
  rw [sum_pow_of_pos hm]
  congr 1
  refine propext ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h ▸ dvd_rfl⟩
  have hk1 : k = 1 := by
    rcases k with _ | _ | k
    · omega
    · rfl
    · nlinarith
  rw [hk, hk1, mul_one]

/-- The sum of the values of a polynomial `g` of degree below `2 (q - 1)` over a finite field with
`q` elements is `-g.coeff (q - 1)`: of the power sums `∑ x, x ^ m` with `m < 2 (q - 1)`, only the
one with `m = q - 1` is nonzero, and it is `-1`. -/
theorem sum_eval_of_natDegree_lt {g : Polynomial F}
    (hg : g.natDegree < 2 * (Fintype.card F - 1)) :
    ∑ x : F, g.eval x = -g.coeff (Fintype.card F - 1) := by
  simp_rw [Polynomial.eval_eq_sum_range' hg]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem (Fintype.card F - 1) (mem_range.2 (by omega))]
  · rw [sum_pow_of_lt (by omega), ite_eq_left rfl, mul_neg_one]
  · intro m hm hm'
    rw [sum_pow_of_lt (mem_range.1 hm), ite_eq_right hm', mul_zero]

/-- Let `a : F → F` be a map whose power sums `∑ c, a c ^ t` vanish for `t < q - 1`. Then for
every `b`, the power sum `∑ c, (a c - b) ^ (q - 1)` equals `∑ c, a c ^ (q - 1)`. -/
theorem sum_sub_pow_card_sub_one {a : F → F}
    (h : ∀ t < Fintype.card F - 1, ∑ c, a c ^ t = 0) (b : F) :
    ∑ c, (a c - b) ^ (Fintype.card F - 1) = ∑ c, a c ^ (Fintype.card F - 1) := by
  simp_rw [sub_eq_add_neg, add_pow]
  rw [sum_comm, sum_range_succ, sum_eq_zero, zero_add]
  · simp
  · intro m hm
    rw [← sum_mul, ← sum_mul, h m (mem_range.1 hm), zero_mul, zero_mul]

/-- **Power sum criterion** for injectivity: a map `a` of a finite field with `q` elements to
itself is injective exactly when `∑ c, a c ^ t = 0` for `t < q - 1` and
`∑ c, a c ^ (q - 1) ≠ 0`. -/
theorem injective_iff_sum_pow {a : F → F} :
    Function.Injective a ↔ (∀ t < Fintype.card F - 1, ∑ c, a c ^ t = 0) ∧
      ∑ c, a c ^ (Fintype.card F - 1) ≠ 0 := by
  have hq := Fintype.one_lt_card (α := F)
  constructor
  · intro hinj
    have hS : ∀ t, ∑ c, a c ^ t = ∑ c : F, c ^ t :=
      fun t ↦ (Finite.injective_iff_bijective.1 hinj).sum_comp (· ^ t)
    simp only [hS]
    refine ⟨fun t ht ↦ _root_.FiniteField.sum_pow_lt_card_sub_one _ t ht, ?_⟩
    rw [sum_pow_of_lt (by omega), ite_eq_left rfl]
    exact neg_ne_zero.2 one_ne_zero
  · rintro ⟨h0, h1⟩
    refine Finite.injective_iff_surjective.2 fun b ↦ ?_
    by_contra hb
    push Not at hb
    have h1' : ∀ c, (a c - b) ^ (Fintype.card F - 1) = 1 :=
      fun c ↦ _root_.FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.2 (hb c))
    apply h1
    rw [← sum_sub_pow_card_sub_one h0 b]
    simp [h1']

/-- Let `p` be the characteristic of a finite field with `q` elements, and let `a : F → F` be a
map with `∑ c, a c ^ t = 0` for `1 ≤ t ≤ q - 2` with `p ∤ t`. Then `∑ c, a c ^ t = 0` for every
`t < q - 1`: the case `t = 0` is `q = 0` in `F`, and `∑ c, a c ^ (p s) = (∑ c, a c ^ s) ^ p`. -/
theorem sum_pow_eq_zero_of_not_dvd {a : F → F}
    (h : ∀ t, 1 ≤ t → t ≤ Fintype.card F - 2 → ¬ ringChar F ∣ t → ∑ c, a c ^ t = 0) :
    ∀ t < Fintype.card F - 1, ∑ c, a c ^ t = 0 := by
  have hp := CharP.char_is_prime F (ringChar F)
  have : ExpChar F (ringChar F) := ExpChar.prime hp
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp
    by_cases hdvd : ringChar F ∣ t
    · obtain ⟨s, rfl⟩ := hdvd
      have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hs : s < ringChar F * s := lt_mul_left hs0 hp.one_lt
      have ihs := ih s hs (by omega)
      simp_rw [mul_comm (ringChar F) s, pow_mul]
      rw [← sum_pow_char, ihs, zero_pow hp.ne_zero]
    · exact h t ht0 (by omega) hdvd

/-- The finite-field sum `∑ y, y ^ (q - 2) (1 - y) ^ n` equals `n` for `n ≤ q - 1`. -/
theorem sum_pow_mul_one_sub_pow {n : ℕ} (hn : n ≤ Fintype.card F - 1) :
    ∑ y : F, y ^ (Fintype.card F - 2) * (1 - y) ^ n = n := by
  have hq := Fintype.one_lt_card (α := F)
  have h : ∀ y : F, y ^ (Fintype.card F - 2) * (1 - y) ^ n =
      ∑ m ∈ range (n + 1), (-1) ^ m * (n.choose m : F) * y ^ (Fintype.card F - 2 + m) := by
    intro y
    rw [sub_eq_neg_add, add_pow, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [neg_pow, one_pow, pow_add]
    ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single 1]
  · rw [sum_pow_of_lt (by omega), ite_eq_left (by omega)]
    simp
  · intro m hm hm1
    rw [mem_range] at hm
    rw [sum_pow_of_lt (by omega), ite_eq_right (by omega), mul_zero]
  · intro h1
    rw [mem_range, not_lt] at h1
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- `∑ x, x ^ (q - 2) Tr(x) = -1` for the trace `Tr` to the prime field. Since
`x ^ (q - 2) = x⁻¹` for `x ≠ 0` and the `x = 0` term vanishes as `Tr(0) = 0`, this is
`∑ x, x⁻¹ Tr(x) = -1`. -/
theorem sum_pow_mul_trace {p : ℕ} [hp : Fact p.Prime] [Algebra (ZMod p) F] :
    ∑ x : F, x ^ (Fintype.card F - 2) * algebraMap (ZMod p) F (Algebra.trace (ZMod p) F x) =
      -1 := by
  have hq := Fintype.one_lt_card (α := F)
  have hcard : Fintype.card F = p ^ Module.finrank (ZMod p) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hn : 0 < Module.finrank (ZMod p) F := by
    rcases Nat.eq_zero_or_pos (Module.finrank (ZMod p) F) with h | h
    · rw [h, pow_zero] at hcard; omega
    · exact h
  simp_rw [_root_.FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, mul_sum, ← pow_add]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 hn)]
  · rw [pow_zero, sum_pow_of_lt (by omega), ite_eq_left (by omega)]
  · intro i hi hi0
    have hlt : p ^ i < Fintype.card F := hcard ▸ Nat.pow_lt_pow_right hp.out.one_lt (mem_range.1 hi)
    have hge : 2 ≤ p ^ i := le_trans hp.out.two_le (Nat.le_self_pow hi0 p)
    rw [sum_pow_of_lt (by omega), ite_eq_right (by omega)]

end FiniteField

end TauCeti
