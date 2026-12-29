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
import TauCeti.Algebra.BigOperators.Ring.PowerSum
import TauCeti.FieldTheory.Finite.Card

/-!
# Power sums over finite fields

Let `F` be a finite field with `q` elements. Mathlib computes `∑ x, x ^ m = 0` for `m < q - 1`
(`FiniteField.sum_pow_lt_card_sub_one`) and, for every `m ≠ 0`, shows that the sum is `-1` when
`q - 1` divides `m` and `0` otherwise (`FiniteField.sum_pow_of_ne_zero`). This file deduces that
for `m < 2 (q - 1)` the sum is `-1` at `m = q - 1` and `0` otherwise. Consequently the sum of the
values of a polynomial of degree below `2 (q - 1)` is minus its coefficient of `X ^ (q - 1)`; this
computes point counts of curves modulo the characteristic. The power sums also give two sums used
for Jacobi and Gauss sums.

## Main results

* `TauCeti.FiniteField.sum_pow_of_lt`: `∑ x, x ^ m = if m = q - 1 then -1 else 0` for
  `m < 2 (q - 1)`.
* `TauCeti.FiniteField.sum_algebraMap_add_inv_pow_of_le_card` computes the reciprocal power
  sums on a translate of the field, as used in Carlitz's power-sum identity.
* `TauCeti.FiniteField.sum_eval_of_natDegree_lt`: `∑ x, g(x) = -g.coeff (q - 1)` for a polynomial
  `g` of degree below `2 (q - 1)`.
* `TauCeti.FiniteField.injective_iff_sum_pow`: a map `a : F → F` is injective exactly when
  `∑ c, a c ^ t = 0` for `t < q - 1` and `∑ c, a c ^ (q - 1) ≠ 0` (Lidl and Niederreiter,
  *Finite Fields*, 2nd ed., Lemma 7.3, p. 349, with the weaker last condition).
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

/-- The power sums `∑ x, x ^ m` of a finite field of cardinality `q`, for `m < 2 (q - 1)`. -/
theorem sum_pow_of_lt {m : ℕ} (hm' : m < 2 * (Fintype.card F - 1)) :
    ∑ x : F, x ^ m = if m = Fintype.card F - 1 then -1 else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := Fintype.one_lt_card (α := F)
    rw [_root_.FiniteField.sum_pow_lt_card_sub_one _ _ (by omega), ite_eq_right (by omega)]
  rw [_root_.FiniteField.sum_pow_of_ne_zero F m hm.ne']
  congr 1
  refine propext ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h ▸ dvd_rfl⟩
  have hk1 : k = 1 := by
    rcases k with _ | _ | k
    · omega
    · rfl
    · nlinarith
  rw [hk, hk1, mul_one]

/-- Translating a finite field inside an algebra preserves its power sums through exponent
`q - 1`. The sum vanishes below that exponent and is `-1` at the endpoint. -/
theorem sum_algebraMap_add_pow_of_lt_card {A : Type*} [CommRing A] [Algebra F A]
    (x : A) {n : ℕ} (hn : n < Fintype.card F) :
    ∑ c : F, (algebraMap F A c + x) ^ n = if n = Fintype.card F - 1 then -1 else 0 := by
  have hq := Fintype.one_lt_card (α := F)
  have h (t : ℕ) (ht : t < n) : ∑ c : F, algebraMap F A c ^ t = 0 := by
    simp_rw [← map_pow, ← map_sum,
      _root_.FiniteField.sum_pow_lt_card_sub_one F t (by omega), map_zero]
  simpa only [sub_neg_eq_add, ← map_pow, ← map_sum, sum_pow_of_lt (F := F) (m := n) (by omega),
    apply_ite (algebraMap F A), map_neg, map_one, map_zero] using
    sum_sub_pow_eq_sum_pow_of_sum_pow_eq_zero univ h (-x)

/-- Reciprocal power sums on a translate of the finite field avoiding zero.
For `1 ≤ k ≤ q`, the sum of the inverse `k`-th powers is `(x - x ^ q)⁻ᵏ`. -/
theorem sum_algebraMap_add_inv_pow_of_le_card {K : Type*} [Field K] [Algebra F K]
    {x : K} (hx : x - x ^ Fintype.card F ≠ 0) {k : ℕ} (hk : 0 < k)
    (hle : k ≤ Fintype.card F) :
    ∑ c : F, (algebraMap F K c + x)⁻¹ ^ k = (x - x ^ Fintype.card F)⁻¹ ^ k := by
  have hshift (c : F) :
      algebraMap F K c + x - (algebraMap F K c + x) ^ Fintype.card F =
        x - x ^ Fintype.card F := by
    have h := map_add (_root_.FiniteField.frobeniusAlgHom F K) (algebraMap F K c) x
    simp only [AlgHom.commutes, _root_.FiniteField.coe_frobeniusAlgHom] at h
    rw [h, add_sub_add_left_eq_sub]
  -- Multiplication by the common difference lowers the inverse exponent by one.
  induction k with
  | zero => omega
  | succ n ih =>
    have hterm (c : F) :
        (x - x ^ Fintype.card F) * (algebraMap F K c + x)⁻¹ ^ (n + 1) =
          (algebraMap F K c + x)⁻¹ ^ n -
            (algebraMap F K c + x) ^ (Fintype.card F - (n + 1)) := by
      have hne : algebraMap F K c + x ≠ 0 := by
        intro he
        apply hx
        rw [← hshift c, he, zero_pow Fintype.card_pos.ne', sub_zero]
      rw [← hshift c, sub_mul, pow_sub₀ _ hne hle, ← inv_pow, pow_succ', ← mul_assoc,
        mul_inv_cancel₀ hne, one_mul]
    apply mul_left_cancel₀ hx
    rw [mul_sum]
    simp_rw [hterm]
    rw [sum_sub_distrib, sum_algebraMap_add_pow_of_lt_card x (by omega), pow_succ',
      ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [← Nat.card_eq_fintype_card, natCast_natCard_eq_zero F K]
    · rw [ite_eq_right (by omega), sub_zero, ih hn (by omega)]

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
    rw [← Finset.sum_sub_pow_eq_sum_pow_of_sum_pow_eq_zero univ h0 b]
    simp [h1']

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
