/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Reversal of terminating generalized hypergeometric series

For lists `a = (a₁, …, a_p)` and `b = (b₁, …, b_q)` of complex parameters, write
`(a)ₖ = (a₁)ₖ ⋯ (a_p)ₖ` for the product of rising factorials. Reversing the order of summation,
`k ↦ m − k`, in a terminating series gives (DLMF 16.2.3)

`∑_{k ≤ m} (−m)ₖ (a)ₖ/((b)ₖ k!) zᵏ
  = ((a)ₘ (−z)ᵐ/(b)ₘ) ∑_{k ≤ m} (−m)ₖ (1 − m − b)ₖ/((1 − m − a)ₖ k!) ((−1)^{p+q}/z)ᵏ`,

for `z ≠ 0`, `(b)ₘ ≠ 0` and `(1 − m − a)ₘ ≠ 0`, and likewise every partial sum of a series
(DLMF 16.2.4):

`∑_{k ≤ m} (a)ₖ/((b)ₖ k!) zᵏ
  = ((a)ₘ zᵐ/((b)ₘ m!)) ∑_{k ≤ m} (−m)ₖ (1)ₖ (1 − m − b)ₖ/((1 − m − a)ₖ k!) ((−1)^{p+q+1}/z)ᵏ`.

The left side of 16.2.3 is Mathlib's series `Complex.regularizedHGFun` with upper parameters
`{−m} + a` and lower parameters `b`, multiplied by `Γ(b₁) ⋯ Γ(b_q)`; the statements here are
identities of finite sums. The hypothesis on `1 − m − a` is equivalent to `(a)ₘ ≠ 0`, and with
the one on `b` it makes every denominator nonzero.

## Main results

* `Complex.terminatingSum_reverse_16_2_3`: DLMF 16.2.3.
* `Complex.partialSum_reverse_16_2_4`: DLMF 16.2.4.

## Implementation notes

The term-by-term comparison uses the reflection `(x)ⱼ (1 − m − x)ₘ₋ⱼ = (−1)^{m−j} (x)ₘ`
(`TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub`) and
`(−m)ⱼ = (−1)ʲ j! C(m, j)`. The proof is adapted from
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

namespace Complex

/-- The reflection `(x)ⱼ (1 − m − x)ₘ₋ⱼ = (−1)^{m−j} (x)ₘ`, multiplied over a list of
parameters. -/
private theorem prod_map_mul_prod_map_one_sub_sub (l : List ℂ) {m j : ℕ} (hj : j ≤ m) :
    (l.map fun x => (ascPochhammer ℂ j).eval x).prod *
        (l.map fun x => (ascPochhammer ℂ (m - j)).eval (1 - (m : ℂ) - x)).prod =
      (-1) ^ ((m - j) * l.length) * (l.map fun x => (ascPochhammer ℂ m).eval x).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ, pow_add]
    linear_combination (l.map fun x => (ascPochhammer ℂ j).eval x).prod *
        (l.map fun x => (ascPochhammer ℂ (m - j)).eval (1 - (m : ℂ) - x)).prod *
        TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub x hj +
      (-1) ^ (m - j) * (ascPochhammer ℂ m).eval x * ih

/-- **Reversal of a terminating series** (DLMF 16.2.3), for lists `a` and `b` of any lengths
`p` and `q`: if `(b)ₘ ≠ 0`, `(1 − m − a)ₘ ≠ 0` and `z ≠ 0`, then
`∑_{k ≤ m} (−m)ₖ (a)ₖ/((b)ₖ k!) zᵏ
  = ((a)ₘ (−z)ᵐ/(b)ₘ) ∑_{k ≤ m} (−m)ₖ (1 − m − b)ₖ/((1 − m − a)ₖ k!) ((−1)^{p+q}/z)ᵏ`. -/
theorem terminatingSum_reverse_16_2_3 (a b : List ℂ) (m : ℕ)
    (hb : (b.map fun x => (ascPochhammer ℂ m).eval x).prod ≠ 0)
    (ha : (a.map fun x => (ascPochhammer ℂ m).eval (1 - (m : ℂ) - x)).prod ≠ 0) {z : ℂ}
    (hz : z ≠ 0) :
    ∑ k ∈ range (m + 1), (ascPochhammer ℂ k).eval (-(m : ℂ)) *
          (a.map fun x => (ascPochhammer ℂ k).eval x).prod /
        ((b.map fun x => (ascPochhammer ℂ k).eval x).prod * (k ! : ℂ)) * z ^ k =
      (a.map fun x => (ascPochhammer ℂ m).eval x).prod * (-z) ^ m /
          (b.map fun x => (ascPochhammer ℂ m).eval x).prod *
        ∑ k ∈ range (m + 1), (ascPochhammer ℂ k).eval (-(m : ℂ)) *
            (b.map fun x => (ascPochhammer ℂ k).eval (1 - (m : ℂ) - x)).prod /
          ((a.map fun x => (ascPochhammer ℂ k).eval (1 - (m : ℂ) - x)).prod * (k ! : ℂ)) *
            ((-1) ^ (a.length + b.length) / z) ^ k := by
  have hA0 := prod_map_mul_prod_map_one_sub_sub a (Nat.zero_le m)
  simp only [ascPochhammer_zero, eval_one, List.map_const', List.prod_replicate, one_pow,
    one_mul, Nat.sub_zero] at hA0
  have hA : (a.map fun x => (ascPochhammer ℂ m).eval x).prod ≠ 0 :=
    right_ne_zero_of_mul (hA0 ▸ ha)
  rw [mul_sum]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [show m + 1 - 1 - j = m - j by omega]
  have hσ (r : ℕ) : ((-1 : ℂ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hAj := prod_map_mul_prod_map_one_sub_sub a hjm
  have hBj := prod_map_mul_prod_map_one_sub_sub b hjm
  have hAj0 := hAj ▸ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hA
  have hBj0 := hBj ▸ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hb
  have hc (k : ℕ) : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [TauCeti.ascPochhammer_eval_neg_natCast, TauCeti.ascPochhammer_eval_neg_natCast,
    Nat.choose_symm hjm]
  set n := m - j
  have hpm : (-1 : ℂ) ^ m = (-1) ^ j * (-1) ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjm]
  have hzm : z ^ m = z ^ j * z ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjm]
  have hA' : (a.map fun x => (ascPochhammer ℂ m).eval x).prod =
      (-1) ^ (n * a.length) * ((a.map fun x => (ascPochhammer ℂ j).eval x).prod *
        (a.map fun x => (ascPochhammer ℂ n).eval (1 - (m : ℂ) - x)).prod) := by
    rw [hAj, ← mul_assoc, ← sq, hσ, one_mul]
  have hB' : (b.map fun x => (ascPochhammer ℂ m).eval x).prod =
      (-1) ^ (n * b.length) * ((b.map fun x => (ascPochhammer ℂ j).eval x).prod *
        (b.map fun x => (ascPochhammer ℂ n).eval (1 - (m : ℂ) - x)).prod) := by
    rw [hBj, ← mul_assoc, ← sq, hσ, one_mul]
  rw [neg_pow z, hpm, hzm, div_pow, ← pow_mul, add_mul, pow_add, mul_comm a.length,
    mul_comm b.length, hA', hB']
  field_simp [left_ne_zero_of_mul hAj0, right_ne_zero_of_mul hAj0, left_ne_zero_of_mul hBj0,
    right_ne_zero_of_mul hBj0, hc]
  rw [hσ, hσ, mul_one, mul_one]

/-- **Reversal of a partial sum** (DLMF 16.2.4), for lists `a` and `b` of any lengths `p` and
`q`: if `(b)ₘ ≠ 0`, `(1 − m − a)ₘ ≠ 0` and `z ≠ 0`, then
`∑_{k ≤ m} (a)ₖ/((b)ₖ k!) zᵏ = ((a)ₘ zᵐ/((b)ₘ m!))
  ∑_{k ≤ m} (−m)ₖ (1)ₖ (1 − m − b)ₖ/((1 − m − a)ₖ k!) ((−1)^{p+q+1}/z)ᵏ`,
the terminating `_{q+2}F_p(−m, 1, 1 − m − b; 1 − m − a; (−1)^{p+q+1}/z)`. -/
theorem partialSum_reverse_16_2_4 (a b : List ℂ) (m : ℕ)
    (hb : (b.map fun x => (ascPochhammer ℂ m).eval x).prod ≠ 0)
    (ha : (a.map fun x => (ascPochhammer ℂ m).eval (1 - (m : ℂ) - x)).prod ≠ 0) {z : ℂ}
    (hz : z ≠ 0) :
    ∑ k ∈ range (m + 1), (a.map fun x => (ascPochhammer ℂ k).eval x).prod /
        ((b.map fun x => (ascPochhammer ℂ k).eval x).prod * (k ! : ℂ)) * z ^ k =
      (a.map fun x => (ascPochhammer ℂ m).eval x).prod * z ^ m /
          ((b.map fun x => (ascPochhammer ℂ m).eval x).prod * (m ! : ℂ)) *
        ∑ k ∈ range (m + 1), (ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval 1 *
            (b.map fun x => (ascPochhammer ℂ k).eval (1 - (m : ℂ) - x)).prod /
          ((a.map fun x => (ascPochhammer ℂ k).eval (1 - (m : ℂ) - x)).prod * (k ! : ℂ)) *
            ((-1) ^ (a.length + b.length + 1) / z) ^ k := by
  -- `(−m)ₖ = (−1)ᵏ k! C(m, k)` does not vanish for `k ≤ m`.
  have hm (k : ℕ) (hk : k ≤ m) : (ascPochhammer ℂ k).eval (-(m : ℂ)) ≠ 0 := by
    rw [TauCeti.ascPochhammer_eval_neg_natCast]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (Nat.cast_ne_zero.2 k.factorial_ne_zero)) (Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne')
  have h := terminatingSum_reverse_16_2_3 a (-(m : ℂ) :: b) m
    (by simpa only [List.map_cons, List.prod_cons] using mul_ne_zero (hm m le_rfl) hb) ha hz
  simp only [List.map_cons, List.prod_cons, List.length_cons] at h
  rw [show (1 : ℂ) - m - -m = 1 by ring, ← add_assoc] at h
  convert h using 1
  · refine sum_congr rfl fun k hk => ?_
    rw [mul_assoc (ascPochhammer ℂ k |>.eval (-(m : ℂ))), mul_div_mul_left _ _
      (hm k (Nat.lt_succ_iff.1 (mem_range.1 hk)))]
  · rw [TauCeti.ascPochhammer_eval_neg_natCast (R := ℂ) m m, Nat.choose_self, neg_pow z]
    simp only [mul_assoc]
    field_simp
    ring

end Complex
