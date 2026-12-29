/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Terminating generalized hypergeometric sums

Permuting the upper or lower parameters preserves the sum. For very-well-poised sums,
clearing denominators lets us deduce closed forms from denominator-free identities.

## Reversal of summation

For lists `a = (a₁, …, a_p)` and `b = (b₁, …, b_q)` of parameters in a field of characteristic
zero (for example `ℚ`, `ℝ` or `ℂ`), write
`(a)ₖ = (a₁)ₖ ⋯ (a_p)ₖ` for the product of rising factorials. Reversing the order of summation,
`k ↦ m − k`, in a terminating series gives (DLMF 16.2.3)

`∑_{k ≤ m} (−m)ₖ (a)ₖ/((b)ₖ k!) zᵏ
  = ((a)ₘ (−z)ᵐ/(b)ₘ) ∑_{k ≤ m} (−m)ₖ (1 − m − b)ₖ/((1 − m − a)ₖ k!) ((−1)^{p+q}/z)ᵏ`,

for `z ≠ 0`, `(b)ₘ ≠ 0` and `(1 − m − a)ₘ ≠ 0`, and likewise every partial sum of a series
(DLMF 16.2.4):

`∑_{k ≤ m} (a)ₖ/((b)ₖ k!) zᵏ
  = ((a)ₘ zᵐ/((b)ₘ m!)) ∑_{k ≤ m} (−m)ₖ (1)ₖ (1 − m − b)ₖ/((1 − m − a)ₖ k!) ((−1)^{p+q+1}/z)ᵏ`.

The statements here are identities of finite sums. Over `ℂ`, when moreover no lower parameter
`bᵢ` is a nonpositive integer, the left side of 16.2.3 is Mathlib's series
`Complex.regularizedHGFun` with upper parameters `{−m} + a` and lower parameters `b`, multiplied
by `Γ(b₁) ⋯ Γ(b_q)` (`Complex.prod_map_Gamma_mul_regularizedHGFun_neg_natCast_cons`); without
that restriction a factor `Γ(bᵢ)` may be the junk value `0` while the finite sum is not (for
`m = 1`, `a = []`, `b = [-2]` and `z = 1` the sum is `3/2`). The hypothesis on `1 − m − a` is
equivalent to `(a)ₘ ≠ 0`, and with the one on `b` it makes every denominator nonzero.

## Main definitions

* `List.terminatingSum a b n`: the finite sum `∑_{k ≤ n} (a)ₖ/((b)ₖ k!)`. When `−n` is among
  the upper parameters `a` and the lower Pochhammer factors are nonzero, it is the value at `1`
  of the terminating series.

## Main results

* `List.terminatingSum_reverse_16_2_3`: DLMF 16.2.3.
* `List.partialSum_reverse_16_2_4`: DLMF 16.2.4.
* `List.Perm.terminatingSum_eq`: a terminating sum does not depend on the order of the parameters.
* `List.terminatingSum_neg_natCast_cons_mul_prod`: a terminating sum with upper parameter `−n`,
  multiplied by `(b)ₙ`, as a sum without denominators.
* `List.terminatingSum_veryWellPoised_mul`: the same for a very-well-poised parameter list.
* `List.terminatingSum_veryWellPoised_of_cleared`: the value of a very-well-poised terminating sum
  from the value of its sum without denominators.

## Implementation notes

The two reversal proofs compare terms using the reflection
`(x)ⱼ (1 − m − x)ₘ₋ⱼ = (−1)^{m−j} (x)ₘ`
(`TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub`) and
`(−m)ⱼ = (−1)ʲ j! C(m, j)`. These proofs are adapted from
`generalizedHypergeometricTruncated_inversion` and
`generalizedHypergeometricTruncated_partial_sum_inversion` in
`DLMF/GeneralizedHypergeometric/Basic/SeriesProperties.lean` of B. Braams' lean-DLMF
(Apache-2.0).

## References

* NIST *Digital Library of Mathematical Functions*, 16.2.3–16.2.4,
  <https://dlmf.nist.gov/16.2>.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace List

variable {K : Type*} [Field K] [CharZero K]

/-- **Reversal of a terminating series** (DLMF 16.2.3), for lists `a` and `b` of any lengths
`p` and `q` over a field of characteristic zero: if `(b)ₘ ≠ 0`, `(1 − m − a)ₘ ≠ 0` and `z ≠ 0`,
then
`∑_{k ≤ m} (−m)ₖ (a)ₖ/((b)ₖ k!) zᵏ
  = ((a)ₘ (−z)ᵐ/(b)ₘ) ∑_{k ≤ m} (−m)ₖ (1 − m − b)ₖ/((1 − m − a)ₖ k!) ((−1)^{p+q}/z)ᵏ`. -/
theorem terminatingSum_reverse_16_2_3 (a b : List K) (m : ℕ)
    (hb : (b.map fun x => (ascPochhammer K m).eval x).prod ≠ 0)
    (ha : (a.map fun x => (ascPochhammer K m).eval (1 - (m : K) - x)).prod ≠ 0) {z : K}
    (hz : z ≠ 0) :
    ∑ k ∈ Finset.range (m + 1), (ascPochhammer K k).eval (-(m : K)) *
          (a.map fun x => (ascPochhammer K k).eval x).prod /
        ((b.map fun x => (ascPochhammer K k).eval x).prod * (k ! : K)) * z ^ k =
      (a.map fun x => (ascPochhammer K m).eval x).prod * (-z) ^ m /
          (b.map fun x => (ascPochhammer K m).eval x).prod *
        ∑ k ∈ Finset.range (m + 1), (ascPochhammer K k).eval (-(m : K)) *
            (b.map fun x => (ascPochhammer K k).eval (1 - (m : K) - x)).prod /
          ((a.map fun x => (ascPochhammer K k).eval (1 - (m : K) - x)).prod * (k ! : K)) *
            ((-1) ^ (a.length + b.length) / z) ^ k := by
  have hσ (r : ℕ) : ((-1 : K) ^ r) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  -- For `j ≤ m` and a list `l` with `(l)ₘ ≠ 0`: `(l)ₘ = (−1)^{(m−j)|l|} (l)ⱼ (1 − m − l)ₘ₋ⱼ`,
  -- and both factors on the right are nonzero.
  have split (l : List K) (hl : (l.map fun x => (ascPochhammer K m).eval x).prod ≠ 0) {j : ℕ}
      (hj : j ≤ m) :
      (l.map fun x => (ascPochhammer K m).eval x).prod =
          (-1) ^ ((m - j) * l.length) * ((l.map fun x => (ascPochhammer K j).eval x).prod *
            (l.map fun x => (ascPochhammer K (m - j)).eval (1 - (m : K) - x)).prod) ∧
        (l.map fun x => (ascPochhammer K j).eval x).prod ≠ 0 ∧
        (l.map fun x => (ascPochhammer K (m - j)).eval (1 - (m : K) - x)).prod ≠ 0 := by
    have h := prod_map_ascPochhammer_eval_mul_prod_map_ascPochhammer_eval_one_sub_sub l hj
    have h0 := h ▸ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hl
    refine ⟨?_, left_ne_zero_of_mul h0, right_ne_zero_of_mul h0⟩
    rw [h, ← mul_assoc, ← sq, hσ, one_mul]
  -- `(a)ₘ ≠ 0` follows from `(1 − m − a)ₘ ≠ 0`: the case `j = 0` of the reflection.
  have hA : (a.map fun x => (ascPochhammer K m).eval x).prod ≠ 0 := by
    have h := prod_map_ascPochhammer_eval_mul_prod_map_ascPochhammer_eval_one_sub_sub a
      (Nat.zero_le m)
    simp only [ascPochhammer_zero, eval_one, List.map_const', List.prod_replicate, one_pow,
      one_mul, Nat.sub_zero] at h
    exact right_ne_zero_of_mul (h ▸ ha)
  rw [Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hidx : m + 1 - 1 - j = m - j := by omega
  rw [hidx, TauCeti.ascPochhammer_eval_neg_natCast, TauCeti.ascPochhammer_eval_neg_natCast,
    Nat.choose_symm hjm]
  obtain ⟨hA', hAj, hAn⟩ := split a hA hjm
  obtain ⟨hB', hBj, hBn⟩ := split b hb hjm
  have hc (k : ℕ) : (k ! : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  set n := m - j
  have hpm : (-1 : K) ^ m = (-1) ^ j * (-1) ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjm]
  have hzm : z ^ m = z ^ j * z ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjm]
  -- the sign and power bookkeeping of the reversed term
  have hsign : ((-1 : K) ^ (a.length + b.length) / z) ^ n =
      (-1) ^ (n * a.length) * (-1) ^ (n * b.length) / z ^ n := by
    ring
  rw [neg_pow z, hpm, hzm, hsign, hA', hB']
  field_simp [hAj, hAn, hBj, hBn, hc]
  simp only [hσ, mul_one]

/-- **Reversal of a partial sum** (DLMF 16.2.4), for lists `a` and `b` of any lengths `p` and
`q` over a field of characteristic zero: if `(b)ₘ ≠ 0`, `(1 − m − a)ₘ ≠ 0` and `z ≠ 0`, then
`∑_{k ≤ m} (a)ₖ/((b)ₖ k!) zᵏ = ((a)ₘ zᵐ/((b)ₘ m!)) S`, where
`S = ∑_{k ≤ m} (−m)ₖ (1)ₖ (1 − m − b)ₖ/((1 − m − a)ₖ k!) ((−1)^{p+q+1}/z)ᵏ`. The right side is
the displayed prefactor times the finite sum `S`, taken only over `0 ≤ k ≤ m`; `S` is the
terminating hypergeometric sum `_{q+2}F_p(−m, 1, 1 − m − b; 1 − m − a; (−1)^{p+q+1}/z)`. -/
theorem partialSum_reverse_16_2_4 (a b : List K) (m : ℕ)
    (hb : (b.map fun x => (ascPochhammer K m).eval x).prod ≠ 0)
    (ha : (a.map fun x => (ascPochhammer K m).eval (1 - (m : K) - x)).prod ≠ 0) {z : K}
    (hz : z ≠ 0) :
    ∑ k ∈ Finset.range (m + 1), (a.map fun x => (ascPochhammer K k).eval x).prod /
        ((b.map fun x => (ascPochhammer K k).eval x).prod * (k ! : K)) * z ^ k =
      (a.map fun x => (ascPochhammer K m).eval x).prod * z ^ m /
          ((b.map fun x => (ascPochhammer K m).eval x).prod * (m ! : K)) *
        ∑ k ∈ Finset.range (m + 1),
            (ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval 1 *
            (b.map fun x => (ascPochhammer K k).eval (1 - (m : K) - x)).prod /
          ((a.map fun x => (ascPochhammer K k).eval (1 - (m : K) - x)).prod * (k ! : K)) *
            ((-1) ^ (a.length + b.length + 1) / z) ^ k := by
  have hm (k : ℕ) (hk : k ≤ m) : (ascPochhammer K k).eval (-(m : K)) ≠ 0 :=
    TauCeti.ascPochhammer_eval_neg_natCast_ne_zero hk
  have h := terminatingSum_reverse_16_2_3 a (-(m : K) :: b) m
    (by simpa only [List.map_cons, List.prod_cons] using mul_ne_zero (hm m le_rfl) hb) ha hz
  simp only [List.map_cons, List.prod_cons, List.length_cons] at h
  have hone : (1 : K) - m - -m = 1 := by ring
  rw [hone, ← add_assoc] at h
  convert h using 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_assoc (ascPochhammer K k |>.eval (-(m : K))), mul_div_mul_left _ _
      (hm k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))]
  · rw [TauCeti.ascPochhammer_eval_neg_natCast (R := K) m m, Nat.choose_self, neg_pow z]
    simp only [mul_assoc]
    field_simp
    ring

end List

namespace List

/-! ### Terminating sums as finite sums -/

variable {K : Type*} [DivisionRing K]

/-- The terminating sum `∑_{k ≤ n} (a)ₖ/((b)ₖ k!)` for lists `a` and `b` of parameters, where
`(a)ₖ` is the product of the rising factorials `(aᵢ)ₖ` over the list. When one upper parameter is
`−n`, this is the value at `1` of the terminating generalized hypergeometric series; the sum is
cut off at `n` in every case, and a term whose denominator vanishes has the value `0`. -/
def terminatingSum (a b : List K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n + 1),
    (a.map fun x => (ascPochhammer K k).eval x).prod /
      ((b.map fun x => (ascPochhammer K k).eval x).prod * (k ! : K))

/-- The defining formula of `List.terminatingSum`. -/
theorem terminatingSum_def (a b : List K) (n : ℕ) :
    terminatingSum a b n = ∑ k ∈ Finset.range (n + 1),
      (a.map fun x => (ascPochhammer K k).eval x).prod /
        ((b.map fun x => (ascPochhammer K k).eval x).prod * (k ! : K)) := (rfl)

/-- The terminating sum cut off at `0` is its constant term `1`. -/
@[simp]
theorem terminatingSum_zero (a b : List K) : terminatingSum a b 0 = 1 := by
  simp [terminatingSum]

/-- The terminating sum cut off at `n + 1` adds the term of index `n + 1`. -/
theorem terminatingSum_succ (a b : List K) (n : ℕ) :
    terminatingSum a b (n + 1) = terminatingSum a b n +
      (a.map fun x => (ascPochhammer K (n + 1)).eval x).prod /
        ((b.map fun x => (ascPochhammer K (n + 1)).eval x).prod * ((n + 1)! : K)) :=
  Finset.sum_range_succ _ _

/-- A terminating sum over a field does not depend on the order of its upper parameters nor on that
of its lower ones. -/
theorem Perm.terminatingSum_eq {K : Type*} [Field K] {a a' b b' : List K} (ha : a.Perm a')
    (hb : b.Perm b') (n : ℕ) : terminatingSum a b n = terminatingSum a' b' n := by
  simp only [terminatingSum_def, (ha.map _).prod_eq, (hb.map _).prod_eq]

/-- **Clearing the lower parameters** of a terminating sum with upper parameter `−n`: over a field
of characteristic zero, if `(b)ₙ ≠ 0`, then
`(∑_{j ≤ n} (−n)ⱼ (a)ⱼ/((b)ⱼ j!)) (b)ₙ = ∑_{j ≤ n} (−1)ʲ C(n, j) (a)ⱼ (b + j)ₙ₋ⱼ`, where
`(b + j)ₙ₋ⱼ` is the product of the `(bᵢ + j)ₙ₋ⱼ` over the list `b`. -/
theorem terminatingSum_neg_natCast_cons_mul_prod {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (a b : List K) (hb : (b.map fun x => (ascPochhammer K n).eval x).prod ≠ 0) :
    terminatingSum (-(n : K) :: a) b n * (b.map fun x => (ascPochhammer K n).eval x).prod =
      ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (n.choose j : K) *
        (a.map fun x => (ascPochhammer K j).eval x).prod *
          (b.map fun x => (ascPochhammer K (n - j)).eval (x + (j : K))).prod := by
  rw [terminatingSum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  -- `(b)ₙ = (b)ⱼ (b + j)ₙ₋ⱼ` factor by factor
  have hsplit : (b.map fun x => (ascPochhammer K n).eval x).prod =
      (b.map fun x => (ascPochhammer K j).eval x).prod *
        (b.map fun x => (ascPochhammer K (n - j)).eval (x + (j : K))).prod := by
    rw [← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [← TauCeti.ascPochhammer_add_eval, Nat.add_sub_cancel' hjn]
  have hbj := left_ne_zero_of_mul (hsplit ▸ hb)
  have hfac : (j ! : K) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [map_cons, prod_cons, TauCeti.ascPochhammer_eval_neg_natCast, hsplit]
  field_simp

/-- Let `S` be the terminating very-well-poised sum with upper parameters `−n, a, a/2 + 1`
and `x ∈ l`, and lower parameters `a/2, a + n + 1` and `a − x + 1` for `x ∈ l`.
If `(a/2)ₙ`, `(a + n + 1)ₙ` and every `(a − x + 1)ₙ` for `x ∈ l` are nonzero, then

`S a (a + n + 1)ₙ ∏_{x ∈ l} (a − x + 1)ₙ
  = ∑_{k ≤ n} (−1)ᵏ C(n, k) (a + 2k) (a)ₖ (a + n + 1 + k)ₙ₋ₖ ∏_{x ∈ l} (x)ₖ (a − x + 1 + k)ₙ₋ₖ`. -/
theorem terminatingSum_veryWellPoised_mul {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a : K) (l : List K)
    (ha : (ascPochhammer K n).eval (a / 2) ≠ 0) (hn : (ascPochhammer K n).eval (a + n + 1) ≠ 0)
    (hl : (l.map fun x => (ascPochhammer K n).eval (a - x + 1)).prod ≠ 0) :
    terminatingSum (-(n : K) :: a :: (a / 2 + 1) :: l)
        (a / 2 :: (a + n + 1) :: l.map (a - · + 1)) n *
        (a * ((ascPochhammer K n).eval (a + n + 1) *
          (l.map fun x => (ascPochhammer K n).eval (a - x + 1)).prod)) =
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (n.choose k : K) * (a + 2 * k) *
        ((ascPochhammer K k).eval a * (l.map fun x => (ascPochhammer K k).eval x).prod) *
        ((ascPochhammer K (n - k)).eval (a + n + 1 + k) *
          (l.map fun x => (ascPochhammer K (n - k)).eval (a - x + 1 + k)).prod) := by
  have h := terminatingSum_neg_natCast_cons_mul_prod n (a :: (a / 2 + 1) :: l)
    (a / 2 :: (a + n + 1) :: l.map (a - · + 1))
    (by simpa only [map_cons, prod_cons, map_map, Function.comp_def] using
      mul_ne_zero ha (mul_ne_zero hn hl))
  simp only [map_cons, prod_cons, map_map, Function.comp_def] at h
  refine mul_left_cancel₀ ha ?_
  rw [mul_sum]
  calc _ = a * (terminatingSum (-(n : K) :: a :: (a / 2 + 1) :: l)
        (a / 2 :: (a + n + 1) :: l.map (a - · + 1)) n * ((ascPochhammer K n).eval (a / 2) *
          ((ascPochhammer K n).eval (a + n + 1) *
            (l.map fun x => (ascPochhammer K n).eval (a - x + 1)).prod))) := by ring
    _ = _ := by
      rw [h, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      linear_combination ((-1) ^ k * (n.choose k : K) * (ascPochhammer K k).eval a *
        (l.map fun x => (ascPochhammer K k).eval x).prod *
        (ascPochhammer K (n - k)).eval (a + n + 1 + k) *
        (l.map fun x => (ascPochhammer K (n - k)).eval (a - x + 1 + k)).prod) *
        TauCeti.mul_ascPochhammer_eval_half_add_one a (Nat.lt_succ_iff.1 (mem_range.1 hk))

/-- **A very-well-poised sum from its cleared identity**. Over a field of characteristic zero,
suppose that `a ≠ 0` and that `(a/2)ₙ`, `(a + n + 1)ₙ` and every `(a − x + 1)ₙ` for `x ∈ l`
are nonzero. If the sum without denominators in
`List.terminatingSum_veryWellPoised_mul` has the value `(a)₂ₙ₊₁ v`, then the terminating sum with
upper parameters `a, a/2 + 1`, `x ∈ l` and `−n`, and lower parameters `a/2`, `a − x + 1` for `x ∈ l`
and `a + n + 1`, multiplied by the product of the `(a − x + 1)ₙ`, is `(a + 1)ₙ v`. -/
theorem terminatingSum_veryWellPoised_of_cleared {K : Type*} [Field K] [CharZero K] (n : ℕ) (a : K)
    (l : List K) (v : K) (ha0 : a ≠ 0) (ha : (ascPochhammer K n).eval (a / 2) ≠ 0)
    (hn : (ascPochhammer K n).eval (a + n + 1) ≠ 0)
    (hl : (l.map fun x => (ascPochhammer K n).eval (a - x + 1)).prod ≠ 0)
    (hv : (∑ k ∈ Finset.range (n + 1), (-1) ^ k * (n.choose k : K) * (a + 2 * k) *
        ((ascPochhammer K k).eval a * (l.map fun x => (ascPochhammer K k).eval x).prod) *
        ((ascPochhammer K (n - k)).eval (a + n + 1 + k) *
          (l.map fun x => (ascPochhammer K (n - k)).eval (a - x + 1 + k)).prod)) =
          (ascPochhammer K (2 * n + 1)).eval a * v) :
    terminatingSum ((a :: (a / 2 + 1) :: l) ++ [-(n : K)])
        (a / 2 :: (l.map (a - · + 1) ++ [a + n + 1])) n *
        (l.map fun x => (ascPochhammer K n).eval (a - x + 1)).prod =
      (ascPochhammer K n).eval (a + 1) * v := by
  have hS := terminatingSum_veryWellPoised_mul n a l ha hn hl
  rw [hv, TauCeti.ascPochhammer_succ_eval_left, two_mul, TauCeti.ascPochhammer_add_eval,
    add_right_comm a 1] at hS
  have hup := perm_append_singleton (-(n : K)) (a :: (a / 2 + 1) :: l)
  have hlow := perm_append_singleton (a + n + 1) (l.map (a - · + 1))
  rw [hup.terminatingSum_eq (hlow.cons (a / 2))]
  refine mul_left_cancel₀ (mul_ne_zero ha0 hn) ?_
  linear_combination hS

end List
