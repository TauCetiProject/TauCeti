/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The terminating Dixon, Watson and Dzrbasjan sums

For `n : ℕ` and parameters in a field of characteristic zero, three terminating `₃F₂(1)` sums
(written with `List.terminatingSum`) have closed forms:

* the terminating Dixon sum (DLMF 16.4.5): the sum with upper parameters `−n, b, c` and lower
  parameters `1 − b − n, 1 − c − n` is `0` for odd `n`, and for `n = 2k` it is
  `(2k)! (b + c + k)ₖ/(k! (b + k)ₖ (c + k)ₖ)`, provided `(b)ₙ (c)ₙ ≠ 0`;
* the terminating Watson sum (DLMF 16.4.6 at `a = −n`): the sum with upper parameters `−n, b, c`
  and lower parameters `(b − n + 1)/2, 2c` is `0` for odd `n`, and for `n = 2k` it is
  `(1/2)ₖ (c + (1 − b)/2)ₖ/(((1 − b)/2)ₖ (c + 1/2)ₖ)`, provided the lower Pochhammer symbols
  `((b − n + 1)/2)ₙ (2c)ₙ` do not vanish;
* Dzrbasjan's sum (DLMF 16.4.8): the sum with upper parameters `−n, a, 1 − a` and lower
  parameters `d, 1 − d − 2n` is `((a + d)/2)ₙ ((d − a + 1)/2)ₙ/((d/2)ₙ ((d + 1)/2)ₙ)`, provided
  `(d)₂ₙ ≠ 0`.

Each follows from an identity without denominators, valid in every commutative ring, obtained by
multiplying the sum by its lower Pochhammer symbols of length `n`.

## Main results

* `TauCeti.sum_dixon_even`, `TauCeti.sum_dixon_odd`: the polynomial form of the Dixon sum,
  `∑_{j ≤ n} (−1)ʲ C(n, j) (b)ⱼ (b)ₙ₋ⱼ (c)ⱼ (c)ₙ₋ⱼ`.
* `TauCeti.sum_watson_even`, `TauCeti.sum_watson_odd`: the polynomial form of the Watson sum,
  `∑_{j ≤ n} (−1)ʲ C(n, j) (2l + n − 1)ⱼ (c)ⱼ (l + j)ₙ₋ⱼ (2c + j)ₙ₋ⱼ`.
* `TauCeti.sum_dzrbasjan`: the polynomial form of Dzrbasjan's sum,
  `∑_{k ≤ n} C(n, k) (a)ₖ (1 − a)ₖ (d + k)₂₍ₙ₋ₖ₎ = ∏_{i < n} (a + d + 2i) (d + 1 − a + 2i)`.
* `List.terminatingSum_dixon_even`, `List.terminatingSum_dixon_odd`: DLMF 16.4.5.
* `List.terminatingSum_watson_even`, `List.terminatingSum_watson_odd`: DLMF 16.4.6 at `a = −n`.
* `List.terminatingSum_dzrbasjan`: DLMF 16.4.8.

## Implementation notes

The polynomial forms are proved by Wilf–Zeilberger pairs (Koepf, Ch. 6): each summand, minus a
multiple of the summand of the shorter sum, is a difference `G(j + 1) − G(j)` of an explicit
certificate, so the sums satisfy a recursion in the length. The Dixon sums satisfy
`Lₙ₊₂(b, c) = (n + 1) b c (2b + 2c + n + 2) Lₙ(b + 1, c + 1)` and the Watson sums
`Lₙ₊₂(l, c) = −(n + 1) c (2c − 2l − n) (l + n + 1) Lₙ(l + 1, c + 1)`; the Watson sum vanishes
for `n = 1`, which gives its odd case. (The odd Dixon sum vanishes in every ring, because the
summands at `j` and `n − j` cancel.) The Dzrbasjan sums satisfy
`Pₙ₊₁ = (a + d + 2n) (d + 1 − a + 2n) Pₙ`, with the certificate `whippleWZ` of
`DLMF/GeneralizedHypergeometric/WhippleTerminating.lean` in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), multiplied by `(d)₂ₙ`.
The terminating sums are related to the polynomial forms by
`List.terminatingSum_neg_natCast_cons_mul_prod` and the reflection `(1 − x − n)ₙ = (−1)ⁿ (x)ₙ`.

## References

* NIST *Digital Library of Mathematical Functions*, 16.4.5, 16.4.6 and 16.4.8,
  <https://dlmf.nist.gov/16.4>.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, proof of Theorem 3.4.1.
* W. Koepf, *Hypergeometric Summation*, Example 2.6 and Table 6.2.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace TauCeti

section Ring

variable {R : Type*} [Ring R]

/-- **The polynomial Dixon sum, odd length**: in every ring,
`∑_{j ≤ 2k+1} (−1)ʲ C(2k + 1, j) (b)ⱼ (b)₂ₖ₊₁₋ⱼ (c)ⱼ (c)₂ₖ₊₁₋ⱼ = 0`, since the summands at `j` and
`2k + 1 − j` cancel. -/
theorem sum_dixon_odd (k : ℕ) (b c : R) :
    ∑ j ∈ range (2 * k + 1 + 1), (-1) ^ j * ((2 * k + 1).choose j : R) *
        (ascPochhammer R j).eval b * (ascPochhammer R (2 * k + 1 - j)).eval b *
        ((ascPochhammer R j).eval c * (ascPochhammer R (2 * k + 1 - j)).eval c) = 0 := by
  have hcomm (x : R) (i j : ℕ) :
      Commute ((ascPochhammer R i).eval x) ((ascPochhammer R j).eval x) := by
    rw [← ascPochhammer_smeval_eq_eval, ← ascPochhammer_smeval_eq_eval]
    exact smeval_commute ℕ _ _ (Commute.refl x)
  refine sum_involution (fun j _ => 2 * k + 1 - j) (fun j hj => ?_) (fun j hj _ => ?_)
    (fun j _ => ?_) (fun j hj => ?_)
  · have hj' : j ≤ 2 * k + 1 := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hs : ((-1 : R)) ^ (2 * k + 1 - j) = -(-1) ^ j := by
      rcases Nat.even_or_odd j with he | ho
      · rw [he.neg_one_pow, (Nat.Odd.sub_even hj' (odd_two_mul_add_one k) he).neg_one_pow]
      · rw [ho.neg_one_pow, (Nat.Odd.sub_odd (odd_two_mul_add_one k) ho).neg_one_pow, neg_neg]
    rw [Nat.sub_sub_self hj', Nat.choose_symm hj', hs, (hcomm c (2 * k + 1 - j) j).eq,
      mul_assoc (-(-1) ^ j * ((2 * k + 1).choose j : R)), (hcomm b (2 * k + 1 - j) j).eq]
    simp only [mul_assoc, neg_mul, add_neg_cancel]
  · have := Nat.lt_succ_iff.1 (mem_range.1 hj)
    omega
  · exact mem_range.2 (by omega)
  · exact Nat.sub_sub_self (Nat.lt_succ_iff.1 (mem_range.1 hj))

end Ring

variable {R : Type*} [CommRing R]

/-- The summand of the polynomial Dixon sum. -/
private def dixonTerm (n : ℕ) (b c : R) (j : ℕ) : R :=
  (-1) ^ j * n.choose j * (ascPochhammer R j).eval b * (ascPochhammer R (n - j)).eval b *
    ((ascPochhammer R j).eval c * (ascPochhammer R (n - j)).eval c)

/-- The telescoping certificate of the polynomial Dixon sum. -/
private def dixonCert (n : ℕ) (b c : R) : ℕ → R
  | 0 => 0
  | m + 1 => (-1) ^ m * (n + 1).choose m * (ascPochhammer R (m + 1)).eval b *
      (ascPochhammer R (n - m)).eval (b + 1) *
      ((ascPochhammer R (m + 1)).eval c * (ascPochhammer R (n - m)).eval (c + 1)) *
      (b * c - ((n - m : ℕ) + 1) * (b + c + m + 1))

/-- One step of the recursion `n ↦ n + 2`, as a telescoping difference of `dixonCert`. -/
private lemma dixon_step (n : ℕ) (b c : R) {j : ℕ} (hj : j ≤ n) :
    dixonTerm (n + 2) b c j -
        (n + 1) * b * c * (2 * b + 2 * c + n + 2) * dixonTerm n (b + 1) (c + 1) j =
      dixonCert n b c (j + 1) - dixonCert n b c j := by
  rcases j with _ | m
  · simp only [dixonTerm, dixonCert, Nat.sub_zero, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, ascPochhammer_zero, eval_one, Nat.cast_zero, add_zero, sub_zero, one_mul,
      mul_one, zero_add, ascPochhammer_one, eval_X]
    rw [show n + 2 = n + 1 + 1 from rfl, ascPochhammer_succ_eval (n + 1) b,
      ascPochhammer_succ_eval (n + 1) c, ascPochhammer_succ_eval n b, ← ascPochhammer_eval_succ n b,
      ascPochhammer_succ_eval n c, ← ascPochhammer_eval_succ n c]
    push_cast
    ring
  obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
  have e1 : m + 1 + r + 2 - (m + 1) = r + 1 + 1 := by omega
  have e2 : m + 1 + r - (m + 1) = r := by omega
  have e3 : m + 1 + r - m = r + 1 := by omega
  have hP := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_succ' (m + 1 + r + 1) m)
  have hW := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq (m + 1 + r) (m + 1))
  have hV := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq (m + 1 + r + 1) m)
  rw [show m + 1 + r + 1 - (m + 1) = r + 1 by omega] at hW
  rw [show m + 1 + r + 1 - m = r + 2 by omega] at hV
  push_cast at hP hW hV
  simp only [dixonTerm, dixonCert, e1, e2, e3]
  rw [ascPochhammer_succ_eval (m + 1) b, ascPochhammer_succ_eval (m + 1) c,
    ascPochhammer_succ_eval (r + 1) b, ascPochhammer_succ_eval (r + 1) c,
    ascPochhammer_succ_eval m b, ← ascPochhammer_eval_succ m b, ascPochhammer_succ_eval m c,
    ← ascPochhammer_eval_succ m c, ascPochhammer_succ_eval r b, ← ascPochhammer_eval_succ r b,
    ascPochhammer_succ_eval r c, ← ascPochhammer_eval_succ r c, ascPochhammer_succ_eval m (b + 1),
    ascPochhammer_succ_eval m (c + 1), ascPochhammer_succ_eval r (b + 1),
    ascPochhammer_succ_eval r (c + 1), pow_succ]
  push_cast
  linear_combination (-1) ^ m * (ascPochhammer R m).eval (b + 1) *
      (ascPochhammer R r).eval (b + 1) * (ascPochhammer R m).eval (c + 1) *
      (ascPochhammer R r).eval (c + 1) *
    (-(b ^ 2 * (b + 1 + r) * c ^ 2 * (c + 1 + r)) * hP +
      b * c * (b + r + 1) * (c + r + 1) * (b + c + m + 1) * hV +
      b * c * (b + m + 1) * (c + m + 1) * (2 * b + 2 * c + m + r + 3) * hW)

/-- The last two summands of the polynomial Dixon sum of length `n + 2` cancel the boundary
value of `dixonCert`. -/
private lemma dixonCert_add_dixonTerm (n : ℕ) (b c : R) :
    dixonCert n b c (n + 1) + dixonTerm (n + 2) b c (n + 1) + dixonTerm (n + 2) b c (n + 2) =
      0 := by
  have e1 : n + 2 - (n + 1) = 1 := by omega
  simp only [dixonTerm, dixonCert, e1, Nat.sub_self, Nat.choose_succ_self_right,
    Nat.choose_self, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    show n + 2 = n + 1 + 1 from rfl, ascPochhammer_succ_eval (n + 1), pow_succ]
  push_cast
  ring

/-- The polynomial Dixon sums satisfy
`Lₙ₊₂(b, c) = (n + 1) b c (2b + 2c + n + 2) Lₙ(b + 1, c + 1)`. -/
private lemma sum_dixonTerm_add_two (n : ℕ) (b c : R) :
    ∑ j ∈ range (n + 2 + 1), dixonTerm (n + 2) b c j =
      (n + 1) * b * c * (2 * b + 2 * c + n + 2) *
        ∑ j ∈ range (n + 1), dixonTerm n (b + 1) (c + 1) j := by
  have htel : ∑ j ∈ range (n + 1), (dixonTerm (n + 2) b c j -
      (n + 1) * b * c * (2 * b + 2 * c + n + 2) * dixonTerm n (b + 1) (c + 1) j) =
      dixonCert n b c (n + 1) := by
    rw [sum_congr rfl fun j hj => dixon_step n b c (Nat.lt_succ_iff.1 (mem_range.1 hj)),
      sum_range_sub, dixonCert, sub_zero]
  rw [sum_sub_distrib, ← mul_sum] at htel
  rw [sum_range_succ, sum_range_succ]
  linear_combination htel + dixonCert_add_dixonTerm n b c

/-- **The polynomial Dixon sum, even length**: in every commutative ring,
`∑_{j ≤ 2k} (−1)ʲ C(2k, j) (b)ⱼ (b)₂ₖ₋ⱼ (c)ⱼ (c)₂ₖ₋ⱼ = C(2k, k) k! (b)ₖ (c)ₖ (b + c + k)ₖ`, where
`C(2k, k) k! = (2k)!/k!`. -/
theorem sum_dixon_even (k : ℕ) (b c : R) :
    ∑ j ∈ range (2 * k + 1), (-1) ^ j * ((2 * k).choose j : R) *
        (ascPochhammer R j).eval b * (ascPochhammer R (2 * k - j)).eval b *
        ((ascPochhammer R j).eval c * (ascPochhammer R (2 * k - j)).eval c) =
      (k.centralBinom * k ! : ℕ) * (ascPochhammer R k).eval b * (ascPochhammer R k).eval c *
        (ascPochhammer R k).eval (b + c + k) := by
  induction k generalizing b c with
  | zero => simp
  | succ k ih =>
    have h := sum_dixonTerm_add_two (2 * k) b c
    simp only [dixonTerm] at h
    have hC := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hC
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, h, ih]
    rw [Nat.factorial_succ, ascPochhammer_succ_eval k b, ← ascPochhammer_eval_succ k b,
      ascPochhammer_succ_eval k c, ← ascPochhammer_eval_succ k c,
      ascPochhammer_succ_eval k (b + c + ((k + 1 : ℕ) : R)), ← ascPochhammer_eval_succ k]
    push_cast
    rw [show b + 1 + (c + 1) + (k : R) = b + c + (k + 1) + 1 by ring]
    linear_combination (-(b + c + k + 1)) * (k ! : R) * (ascPochhammer R k).eval (b + 1) *
      (ascPochhammer R k).eval (c + 1) * (ascPochhammer R k).eval (b + c + (k + 1) + 1) * b * c *
      hC

/-- The summand of the polynomial Watson sum. -/
private def watsonTerm (n : ℕ) (l c : R) (j : ℕ) : R :=
  (-1) ^ j * n.choose j * (ascPochhammer R j).eval (2 * l + n - 1) *
    (ascPochhammer R j).eval c *
    ((ascPochhammer R (n - j)).eval (l + j) * (ascPochhammer R (n - j)).eval (2 * c + j))

/-- The telescoping certificate of the polynomial Watson sum. -/
private def watsonCert (n : ℕ) (l c : R) : ℕ → R
  | 0 => 0
  | m + 1 => (-1) ^ m * (n + 1).choose m * (ascPochhammer R (m + 1)).eval (2 * l + n + 1) *
      (ascPochhammer R (m + 1)).eval c *
      ((ascPochhammer R (n - m)).eval (l + 1 + m) *
        (ascPochhammer R (n - m)).eval (2 * c + m + 2)) *
      ((l + 1 + n) * (2 * c - n + 2 * m))

/-- One step of the recursion `n ↦ n + 2`, as a telescoping difference of `watsonCert`. -/
private lemma watson_step (n : ℕ) (l c : R) {j : ℕ} (hj : j ≤ n) :
    watsonTerm (n + 2) l c j +
        (n + 1) * c * (2 * c - 2 * l - n) * (l + 1 + n) * watsonTerm n (l + 1) (c + 1) j =
      watsonCert n l c (j + 1) - watsonCert n l c j := by
  rcases j with _ | m
  · simp only [watsonTerm, watsonCert, Nat.sub_zero, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, ascPochhammer_zero, eval_one, Nat.cast_zero, add_zero, sub_zero, one_mul,
      mul_one, zero_add]
    rw [show n + 2 = n + 1 + 1 from rfl, ascPochhammer_succ_eval (n + 1) l,
      ascPochhammer_succ_eval n l, ← ascPochhammer_eval_succ n l,
      ascPochhammer_succ_eval (n + 1) (2 * c), ← ascPochhammer_eval_succ (n + 1) (2 * c),
      ascPochhammer_succ_eval n (2 * c + 1), ← ascPochhammer_eval_succ n (2 * c + 1),
      show 2 * c + 1 + 1 = 2 * (c + 1) by ring, show 2 * c + 2 = 2 * (c + 1) by ring]
    simp only [ascPochhammer_one, eval_X]
    push_cast
    ring
  obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
  have e1 : m + 1 + r + 2 - (m + 1) = r + 1 + 1 := by omega
  have e2 : m + 1 + r - (m + 1) = r := by omega
  have e3 : m + 1 + r - m = r + 1 := by omega
  have hP := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_succ' (m + 1 + r + 1) m)
  have hW := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq (m + 1 + r) (m + 1))
  have hV := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq (m + 1 + r + 1) m)
  rw [show m + 1 + r + 1 - (m + 1) = r + 1 by omega] at hW
  rw [show m + 1 + r + 1 - m = r + 2 by omega] at hV
  push_cast at hP hW hV
  simp only [watsonTerm, watsonCert, e1, e2, e3]
  push_cast
  rw [show 2 * l + ((m : R) + 1 + r + 2) - 1 = 2 * l + (m + 1 + r) + 1 by ring,
    show 2 * (l + 1) + ((m : R) + 1 + r) - 1 = 2 * l + (m + 1 + r) + 1 by ring,
    show l + ((m : R) + 1) = l + 1 + m by ring, show l + 1 + ((m : R) + 1) = l + 1 + m + 1 by ring,
    show 2 * c + ((m : R) + 1) + 2 = 2 * c + m + 1 + 1 + 1 by ring,
    show 2 * (c + 1) + ((m : R) + 1) = 2 * c + m + 1 + 1 + 1 by ring,
    show 2 * c + ((m : R) + 1) = 2 * c + m + 1 by ring,
    show 2 * c + (m : R) + 2 = 2 * c + m + 1 + 1 by ring,
    ascPochhammer_succ_eval (m + 1) (2 * l + ((m : R) + 1 + r) + 1),
    ascPochhammer_succ_eval m (2 * l + ((m : R) + 1 + r) + 1), ascPochhammer_succ_eval (m + 1) c,
    ascPochhammer_succ_eval m c, ← ascPochhammer_eval_succ m c, ascPochhammer_succ_eval m (c + 1),
    ascPochhammer_succ_eval (r + 1) (l + 1 + m), ascPochhammer_succ_eval r (l + 1 + m),
    ← ascPochhammer_eval_succ r (l + 1 + m), ascPochhammer_succ_eval (r + 1) (2 * c + m + 1),
    ← ascPochhammer_eval_succ (r + 1) (2 * c + m + 1),
    ascPochhammer_succ_eval r (2 * c + m + 1 + 1), ← ascPochhammer_eval_succ r (2 * c + m + 1 + 1),
    pow_succ]
  push_cast
  linear_combination (norm := ring_nf) (-1) ^ m *
      (ascPochhammer R m).eval (2 * l + ((m : R) + 1 + r) + 1) *
      (ascPochhammer R m).eval (c + 1) * (ascPochhammer R r).eval (l + 1 + m + 1) *
      (ascPochhammer R r).eval (2 * c + m + 1 + 1 + 1) *
    (-(c * (2 * c + m + 1) * (2 * c + m + 2) * (l + m + 1) * (l + m + r + 2) *
        (2 * l + 2 * m + r + 2)) * hP +
      c * (2 * c + m + 2) * (l + m + 1) * (l + m + r + 2) * (2 * l + 2 * m + r + 2) * hV +
      c * (c + m + 1) * (l + m + r + 2) * (2 * l + 2 * m + r + 2) * (-2 * c + 2 * l + m + r + 1) *
        hW)

/-- The last two summands of the polynomial Watson sum of length `n + 2` cancel the boundary
value of `watsonCert`. -/
private lemma watsonCert_add_watsonTerm (n : ℕ) (l c : R) :
    watsonCert n l c (n + 1) + watsonTerm (n + 2) l c (n + 1) + watsonTerm (n + 2) l c (n + 2) =
      0 := by
  have e1 : n + 2 - (n + 1) = 1 := by omega
  simp only [watsonTerm, watsonCert, e1, Nat.sub_self, Nat.choose_succ_self_right,
    Nat.choose_self, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    show n + 2 = n + 1 + 1 from rfl, ascPochhammer_succ_eval (n + 1), pow_succ]
  push_cast
  rw [show 2 * l + ((n : R) + 1 + 1) - 1 = 2 * l + n + 1 by ring]
  ring

/-- The polynomial Watson sums satisfy
`Lₙ₊₂(l, c) = −(n + 1) c (2c − 2l − n) (l + n + 1) Lₙ(l + 1, c + 1)`. -/
private lemma sum_watsonTerm_add_two (n : ℕ) (l c : R) :
    ∑ j ∈ range (n + 2 + 1), watsonTerm (n + 2) l c j =
      -((n + 1) * c * (2 * c - 2 * l - n) * (l + 1 + n)) *
        ∑ j ∈ range (n + 1), watsonTerm n (l + 1) (c + 1) j := by
  have htel : ∑ j ∈ range (n + 1), (watsonTerm (n + 2) l c j +
      (n + 1) * c * (2 * c - 2 * l - n) * (l + 1 + n) * watsonTerm n (l + 1) (c + 1) j) =
      watsonCert n l c (n + 1) := by
    rw [sum_congr rfl fun j hj => watson_step n l c (Nat.lt_succ_iff.1 (mem_range.1 hj)),
      sum_range_sub, watsonCert, sub_zero]
  rw [sum_add_distrib, ← mul_sum] at htel
  rw [sum_range_succ, sum_range_succ]
  linear_combination htel + watsonCert_add_watsonTerm n l c

/-- **The polynomial Watson sum, odd length**: in every commutative ring,
`∑_{j ≤ 2k+1} (−1)ʲ C(2k + 1, j) (2l + 2k)ⱼ (c)ⱼ (l + j)₂ₖ₊₁₋ⱼ (2c + j)₂ₖ₊₁₋ⱼ = 0`. -/
theorem sum_watson_odd (k : ℕ) (l c : R) :
    ∑ j ∈ range (2 * k + 1 + 1), (-1) ^ j * ((2 * k + 1).choose j : R) *
        (ascPochhammer R j).eval (2 * l + 2 * k) * (ascPochhammer R j).eval c *
        ((ascPochhammer R (2 * k + 1 - j)).eval (l + j) *
          (ascPochhammer R (2 * k + 1 - j)).eval (2 * c + j)) = 0 := by
  induction k generalizing l c with
  | zero =>
    simp [sum_range_succ]
    ring
  | succ k ih =>
    have h := sum_watsonTerm_add_two (2 * k + 1) l c
    have hu : 2 * l + ((2 * k + 1 + 2 : ℕ) : R) - 1 = 2 * l + 2 * ((k + 1 : ℕ) : R) := by
      push_cast; ring
    have hu' : 2 * (l + 1) + ((2 * k + 1 : ℕ) : R) - 1 = 2 * (l + 1) + 2 * k := by
      push_cast; ring
    simp only [watsonTerm, hu, hu'] at h
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, h, ih, mul_zero]

/-- **The polynomial Watson sum, even length**: in every commutative ring,
`∑_{j ≤ 2k} (−1)ʲ C(2k, j) (2l + 2k − 1)ⱼ (c)ⱼ (l + j)₂ₖ₋ⱼ (2c + j)₂ₖ₋ⱼ
  = C(2k, k) k! (c)ₖ (c + 1 − l − k)ₖ (1 − l − 2k)ₖ`, where `C(2k, k) k! = (2k)!/k!`. -/
theorem sum_watson_even (k : ℕ) (l c : R) :
    ∑ j ∈ range (2 * k + 1), (-1) ^ j * ((2 * k).choose j : R) *
        (ascPochhammer R j).eval (2 * l + 2 * k - 1) * (ascPochhammer R j).eval c *
        ((ascPochhammer R (2 * k - j)).eval (l + j) *
          (ascPochhammer R (2 * k - j)).eval (2 * c + j)) =
      (k.centralBinom * k ! : ℕ) * (ascPochhammer R k).eval c *
        (ascPochhammer R k).eval (c + 1 - l - k) * (ascPochhammer R k).eval (1 - l - 2 * k) := by
  induction k generalizing l c with
  | zero => simp
  | succ k ih =>
    have h := sum_watsonTerm_add_two (2 * k) l c
    have hu : 2 * l + ((2 * k + 2 : ℕ) : R) - 1 = 2 * l + 2 * ((k + 1 : ℕ) : R) - 1 := by
      push_cast; ring
    have hu' : 2 * (l + 1) + ((2 * k : ℕ) : R) - 1 = 2 * (l + 1) + 2 * k - 1 := by
      push_cast; ring
    simp only [watsonTerm, hu, hu'] at h
    have hC := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hC
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, h, ih]
    simp only [Nat.factorial_succ, ascPochhammer_succ_eval, ← ascPochhammer_eval_succ]
    push_cast
    linear_combination (norm := ring_nf) c * (c - l - k) * (l + 1 + 2 * k) * (k ! : R) *
      (ascPochhammer R k).eval (c + 1) * (ascPochhammer R k).eval (c + 1 + 1 - (l + 1) - k) *
      (ascPochhammer R k).eval (1 - (l + 1) - 2 * k) * hC

/-- The summand of the polynomial Dzrbasjan sum. -/
private def dzrbasjanTerm (n : ℕ) (a d : R) (k : ℕ) : R :=
  n.choose k * (ascPochhammer R k).eval a * (ascPochhammer R k).eval (1 - a) *
    (ascPochhammer R (2 * (n - k))).eval (d + k)

/-- The telescoping certificate of the polynomial Dzrbasjan sum. -/
private def dzrbasjanCert (n : ℕ) (a d : R) : ℕ → R
  | 0 => 0
  | k + 1 => -((a + k) * (1 - a + k)) * dzrbasjanTerm n a d k

/-- One step of the recursion `n ↦ n + 1`, as a telescoping difference of `dzrbasjanCert`. -/
private lemma dzrbasjan_step (n : ℕ) (a d : R) (k : ℕ) :
    dzrbasjanTerm (n + 1) a d k - (a + d + 2 * n) * (d + 1 - a + 2 * n) * dzrbasjanTerm n a d k =
      dzrbasjanCert n a d (k + 1) - dzrbasjanCert n a d k := by
  rcases k with _ | i
  · simp only [dzrbasjanTerm, dzrbasjanCert, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      ascPochhammer_zero, eval_one, Nat.cast_zero, add_zero, sub_zero, one_mul, mul_one,
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring, ascPochhammer_succ_eval (2 * n + 1),
      ascPochhammer_succ_eval (2 * n)]
    push_cast
    ring
  rcases Nat.lt_or_ge n (i + 1) with hn | hk
  · -- beyond the support only the last term survives, at `i = n`
    have h0 : dzrbasjanTerm n a d (i + 1) = 0 := by
      simp [dzrbasjanTerm, Nat.choose_eq_zero_of_lt hn]
    rw [dzrbasjanCert, dzrbasjanCert, h0]
    rcases Nat.lt_or_ge n i with hi | hi
    · have h1 : dzrbasjanTerm (n + 1) a d (i + 1) = 0 := by
        simp [dzrbasjanTerm, Nat.choose_eq_zero_of_lt (show n + 1 < i + 1 by omega)]
      have h2 : dzrbasjanTerm n a d i = 0 := by simp [dzrbasjanTerm, Nat.choose_eq_zero_of_lt hi]
      rw [h1, h2]
      ring
    obtain rfl : i = n := by omega
    simp only [dzrbasjanTerm, Nat.sub_self, Nat.choose_self, mul_zero, ascPochhammer_zero,
      eval_one, ascPochhammer_succ_eval i]
    push_cast
    ring
  obtain ⟨r, rfl⟩ : ∃ r, n = i + 1 + r := ⟨n - (i + 1), by omega⟩
  have e1 : i + 1 + r + 1 - (i + 1) = r + 1 := by omega
  have e2 : i + 1 + r - (i + 1) = r := by omega
  have e3 : i + 1 + r - i = r + 1 := by omega
  have hP := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_succ' (i + 1 + r) i)
  have hR := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq (i + 1 + r) i)
  rw [e3] at hR
  push_cast at hP hR
  simp only [dzrbasjanTerm, dzrbasjanCert, e1, e2, e3, show 2 * (r + 1) = 2 * r + 1 + 1 by ring]
  rw [ascPochhammer_succ_eval i a, ascPochhammer_succ_eval i (1 - a),
    ascPochhammer_succ_eval (2 * r + 1) (d + ((i + 1 : ℕ) : R)),
    ascPochhammer_succ_eval (2 * r) (d + ((i + 1 : ℕ) : R)),
    ascPochhammer_succ_eval (2 * r + 1) (d + i),
    ← ascPochhammer_eval_succ (2 * r + 1) (d + i),
    ascPochhammer_succ_eval (2 * r) (d + i + 1)]
  push_cast
  linear_combination (norm := ring_nf) (ascPochhammer R i).eval a *
      (ascPochhammer R i).eval (1 - a) * (ascPochhammer R (2 * r)).eval (d + i + 1) *
    ((a + i) * (1 - a + i) * (d + i + 1 + 2 * r) * (d + i + 2 + 2 * r) * hP +
      2 * (a + i) * (a - i - 1) * (d + i + 2 * r + 1) * hR)

/-- The polynomial Dzrbasjan sums satisfy `Pₙ₊₁ = (a + d + 2n) (d + 1 − a + 2n) Pₙ`. -/
private lemma sum_dzrbasjanTerm_succ (n : ℕ) (a d : R) :
    ∑ k ∈ range (n + 1 + 1), dzrbasjanTerm (n + 1) a d k =
      (a + d + 2 * n) * (d + 1 - a + 2 * n) * ∑ k ∈ range (n + 1), dzrbasjanTerm n a d k := by
  have h0 : dzrbasjanTerm n a d (n + 1) = 0 := by simp [dzrbasjanTerm]
  have htel : ∑ k ∈ range (n + 1 + 1), (dzrbasjanTerm (n + 1) a d k -
      (a + d + 2 * n) * (d + 1 - a + 2 * n) * dzrbasjanTerm n a d k) = 0 := by
    rw [sum_congr rfl fun k _ => dzrbasjan_step n a d k, sum_range_sub, dzrbasjanCert,
      dzrbasjanCert, h0, mul_zero, sub_zero]
  rw [sum_sub_distrib, ← mul_sum, sum_range_succ (fun k => dzrbasjanTerm n a d k) (n + 1), h0,
    add_zero] at htel
  linear_combination htel

/-- **The polynomial Dzrbasjan sum**: in every commutative ring,
`∑_{k ≤ n} C(n, k) (a)ₖ (1 − a)ₖ (d + k)₂₍ₙ₋ₖ₎ = ∏_{i < n} (a + d + 2i) (d + 1 − a + 2i)`. -/
theorem sum_dzrbasjan (n : ℕ) (a d : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (ascPochhammer R k).eval a *
        (ascPochhammer R k).eval (1 - a) * (ascPochhammer R (2 * (n - k))).eval (d + k) =
      ∏ i ∈ range n, ((a + d + 2 * i) * (d + 1 - a + 2 * i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := sum_dzrbasjanTerm_succ n a d
    simp only [dzrbasjanTerm] at h
    rw [h, ih, prod_range_succ, mul_comm]

end TauCeti

namespace List

variable {K : Type*} [Field K] [CharZero K]

/-- The terminating Dixon sum, multiplied by `(b)ₙ (c)ₙ`, is the polynomial Dixon sum. -/
private lemma terminatingSum_dixon_mul (n : ℕ) (b c : K) (hb : (ascPochhammer K n).eval b ≠ 0)
    (hc : (ascPochhammer K n).eval c ≠ 0) :
    terminatingSum [-(n : K), b, c] [1 - b - n, 1 - c - n] n *
        ((ascPochhammer K n).eval b * (ascPochhammer K n).eval c) =
      ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (n.choose j : K) *
        (ascPochhammer K j).eval b * (ascPochhammer K (n - j)).eval b *
        ((ascPochhammer K j).eval c * (ascPochhammer K (n - j)).eval c) := by
  -- the reflection `(1 − x − n + j)ₙ₋ⱼ = (−1)ⁿ⁻ʲ (x)ₙ₋ⱼ`, for `j ≤ n`
  have hr (x : K) {j : ℕ} (hj : j ≤ n) : (ascPochhammer K (n - j)).eval (1 - x - n + j) =
      (-1) ^ (n - j) * (ascPochhammer K (n - j)).eval x := by
    rw [← TauCeti.ascPochhammer_eval_neg_sub_add_one, Nat.cast_sub hj]
    ring_nf
  have hl : ([1 - b - n, 1 - c - n].map fun x => (ascPochhammer K n).eval x).prod =
      (ascPochhammer K n).eval b * (ascPochhammer K n).eval c := by
    simpa [TauCeti.neg_one_pow_mul_neg_one_pow, mul_mul_mul_comm] using
      congrArg₂ (· * ·) (hr b (Nat.zero_le n)) (hr c (Nat.zero_le n))
  have h := terminatingSum_neg_natCast_cons_mul_prod n [b, c] [1 - b - n, 1 - c - n]
    (hl ▸ mul_ne_zero hb hc)
  rw [hl] at h
  rw [h]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one, hr b hjn, hr c hjn]
  linear_combination ((-1) ^ j * (n.choose j : K) * (ascPochhammer K j).eval b *
    (ascPochhammer K j).eval c * (ascPochhammer K (n - j)).eval b *
    (ascPochhammer K (n - j)).eval c) * TauCeti.neg_one_pow_mul_neg_one_pow (α := K) (n - j)

/-- **The terminating Dixon sum, even length** (DLMF 16.4.5): over a field of characteristic
zero, if `(b)₂ₖ (c)₂ₖ (1 − b − 2k)₂ₖ (1 − c − 2k)₂ₖ ≠ 0`, then
`∑_{j ≤ 2k} (−2k)ⱼ (b)ⱼ (c)ⱼ/((1 − b − 2k)ⱼ (1 − c − 2k)ⱼ j!)
  = (2k)! (b + c + k)ₖ/(k! (b + k)ₖ (c + k)ₖ)`.
The hypothesis is equivalent to `(b)₂ₖ (c)₂ₖ ≠ 0`, since `(1 − x − 2k)₂ₖ = (x)₂ₖ`. -/
theorem terminatingSum_dixon_even (k : ℕ) (b c : K)
    (h : (ascPochhammer K (2 * k)).eval b * (ascPochhammer K (2 * k)).eval c *
      (ascPochhammer K (2 * k)).eval (1 - b - 2 * k) *
      (ascPochhammer K (2 * k)).eval (1 - c - 2 * k) ≠ 0) :
    terminatingSum [-(2 * k : K), b, c] [1 - b - 2 * k, 1 - c - 2 * k] (2 * k) =
      ((2 * k)! : K) * (ascPochhammer K k).eval (b + c + k) /
        ((k ! : K) * (ascPochhammer K k).eval (b + k) * (ascPochhammer K k).eval (c + k)) := by
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hD := terminatingSum_dixon_mul (2 * k) b c hb hc
  rw [TauCeti.sum_dixon_even] at hD
  push_cast at hD
  -- `(x)₂ₖ = (x)ₖ (x + k)ₖ`
  have hs (x : K) : (ascPochhammer K (2 * k)).eval x =
      (ascPochhammer K k).eval x * (ascPochhammer K k).eval (x + k) := by
    rw [two_mul, TauCeti.ascPochhammer_add_eval]
  simp only [hs] at hb hc hD
  have hfac : (((2 * k).choose k * k ! * k ! : ℕ) : K) = ((2 * k)! : K) := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega),
      show 2 * k - k = k by omega]
  rw [Nat.centralBinom_eq_two_mul_choose] at hD
  push_cast at hfac
  have hk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hk (right_ne_zero_of_mul hb))
    (right_ne_zero_of_mul hc))]
  refine mul_right_cancel₀ (mul_ne_zero (left_ne_zero_of_mul hb) (left_ne_zero_of_mul hc)) ?_
  rw [← hfac]
  linear_combination (k ! : K) * hD

/-- **The terminating Dixon sum, odd length** (DLMF 16.4.5): over a field of characteristic
zero, if `(b)₂ₖ₊₁ (c)₂ₖ₊₁ (1 − b − (2k + 1))₂ₖ₊₁ (1 − c − (2k + 1))₂ₖ₊₁ ≠ 0`, then
`∑_{j ≤ 2k+1} (−(2k + 1))ⱼ (b)ⱼ (c)ⱼ/((1 − b − (2k + 1))ⱼ (1 − c − (2k + 1))ⱼ j!) = 0`. -/
theorem terminatingSum_dixon_odd (k : ℕ) (b c : K)
    (h : (ascPochhammer K (2 * k + 1)).eval b * (ascPochhammer K (2 * k + 1)).eval c *
      (ascPochhammer K (2 * k + 1)).eval (1 - b - (2 * k + 1)) *
      (ascPochhammer K (2 * k + 1)).eval (1 - c - (2 * k + 1)) ≠ 0) :
    terminatingSum [-(2 * k + 1 : K), b, c] [1 - b - (2 * k + 1), 1 - c - (2 * k + 1)]
      (2 * k + 1) = 0 := by
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hD := terminatingSum_dixon_mul (2 * k + 1) b c hb hc
  rw [TauCeti.sum_dixon_odd] at hD
  push_cast at hD
  exact (mul_eq_zero.1 hD).resolve_right (mul_ne_zero hb hc)

/-- The terminating Watson sum with lower parameters `l, 2c`, multiplied by `(l)ₙ (2c)ₙ`, is the
polynomial Watson sum, for `n = 2k` or `n = 2k + 1` and the upper parameter `b = 2l + n − 1`. -/
private lemma terminatingSum_watson_mul (n : ℕ) (l c : K)
    (h : (ascPochhammer K n).eval l * (ascPochhammer K n).eval (2 * c) ≠ 0) :
    terminatingSum [-(n : K), 2 * l + n - 1, c] [l, 2 * c] n *
        ((ascPochhammer K n).eval l * (ascPochhammer K n).eval (2 * c)) =
      ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (n.choose j : K) *
        (ascPochhammer K j).eval (2 * l + n - 1) * (ascPochhammer K j).eval c *
        ((ascPochhammer K (n - j)).eval (l + j) * (ascPochhammer K (n - j)).eval (2 * c + j)) := by
  have h' := terminatingSum_neg_natCast_cons_mul_prod n [2 * l + n - 1, c] [l, 2 * c]
    (by simpa using h)
  simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one] at h'
  rw [h']
  exact sum_congr rfl fun j _ => by ring

/-- **The terminating Watson sum, even length** (DLMF 16.4.6 at `a = −2k`): over a field of
characteristic zero, if `((b − 2k + 1)/2)₂ₖ (2c)₂ₖ ≠ 0`, then
`∑_{j ≤ 2k} (−2k)ⱼ (b)ⱼ (c)ⱼ/(((b − 2k + 1)/2)ⱼ (2c)ⱼ j!)
  = (1/2)ₖ (c + (1 − b)/2)ₖ/(((1 − b)/2)ₖ (c + 1/2)ₖ)`.
No condition on `2c + 2k − b` is needed. -/
theorem terminatingSum_watson_even (k : ℕ) (b c : K)
    (h : (ascPochhammer K (2 * k)).eval ((b - 2 * k + 1) / 2) *
      (ascPochhammer K (2 * k)).eval (2 * c) ≠ 0) :
    terminatingSum [-(2 * k : K), b, c] [(b - 2 * k + 1) / 2, 2 * c] (2 * k) =
      (ascPochhammer K k).eval (1 / 2) * (ascPochhammer K k).eval (c + (1 - b) / 2) /
        ((ascPochhammer K k).eval ((1 - b) / 2) * (ascPochhammer K k).eval (c + 1 / 2)) := by
  set l := (b - 2 * k + 1) / 2 with hl
  have hb : b = 2 * l + 2 * k - 1 := by rw [hl]; ring
  have hW := terminatingSum_watson_mul (2 * k) l c h
  push_cast at hW
  rw [TauCeti.sum_watson_even, ← hb] at hW
  -- `(l)₂ₖ = (1 − l − 2k)ₖ (1 − l − k)ₖ`, by reflection
  have hL : (ascPochhammer K (2 * k)).eval l =
      (ascPochhammer K k).eval (1 - l - 2 * k) * (ascPochhammer K k).eval (1 - l - k) := by
    have hr := TauCeti.ascPochhammer_eval_neg_sub_add_one (1 - l - 2 * k) (2 * k)
    rw [show -(1 - l - 2 * k) - ((2 * k : ℕ) : K) + 1 = l by push_cast; ring, pow_mul,
      neg_one_sq, one_pow, one_mul] at hr
    rw [hr, show 2 * k = k + k by ring, TauCeti.ascPochhammer_add_eval,
      show 1 - l - 2 * k + (k : K) = 1 - l - k by ring]
  -- the duplication formula `(2x)₂ₖ = 4ᵏ (x)ₖ (x + 1/2)ₖ`
  have hD (x : K) : (ascPochhammer K (2 * k)).eval (2 * x) =
      4 ^ k * (ascPochhammer K k).eval x * (ascPochhammer K k).eval (x + 1 / 2) := by
    have h := TauCeti.prod_ascPochhammer_eval_div (2 * x) 2 k
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero,
      Nat.cast_one, Nat.cast_ofNat] at h
    rw [show 2 * x / 2 = x by ring, show (2 * x + 1) / 2 = x + 1 / 2 by ring, mul_comm k 2,
      eq_div_iff (pow_ne_zero _ two_ne_zero), pow_mul] at h
    linear_combination -h
  -- `(1/2)ₖ 4ᵏ k! = (2k)!`
  have hH := hD (1 / 2)
  rw [show (2 : K) * (1 / 2) = 1 by norm_num, show (1 / 2 : K) + 1 / 2 = 1 by norm_num,
    ascPochhammer_eval_one, ascPochhammer_eval_one] at hH
  have hfac : (((2 * k).choose k * k ! * k ! : ℕ) : K) = ((2 * k)! : K) := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega),
      show 2 * k - k = k by omega]
  rw [Nat.centralBinom_eq_two_mul_choose] at hW
  push_cast at hfac hW
  rw [hL, hD] at h hW
  rw [show (1 - b) / 2 = 1 - l - k by rw [hl]; ring, show c + (1 - l - k) = c + 1 - l - k by ring]
  have hP1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hP2 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hC1 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  have hC2 := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  have hk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [eq_div_iff (mul_ne_zero hP2 hC2)]
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hP1
    (pow_ne_zero k (by norm_num : (4 : K) ≠ 0))) hC1) hk) ?_
  linear_combination (k ! : K) * hW - (ascPochhammer K k).eval (c + 1 - l - k) *
    (ascPochhammer K k).eval (1 - l - 2 * k) * (ascPochhammer K k).eval c *
      (hH.symm.trans hfac.symm)

/-- **The terminating Watson sum, odd length** (DLMF 16.4.6 at `a = −(2k + 1)`): over a field
of characteristic zero, if `((b − (2k + 1) + 1)/2)₂ₖ₊₁ (2c)₂ₖ₊₁ ≠ 0`, then
`∑_{j ≤ 2k+1} (−(2k + 1))ⱼ (b)ⱼ (c)ⱼ/(((b − (2k + 1) + 1)/2)ⱼ (2c)ⱼ j!) = 0`. -/
theorem terminatingSum_watson_odd (k : ℕ) (b c : K)
    (h : (ascPochhammer K (2 * k + 1)).eval ((b - (2 * k + 1) + 1) / 2) *
      (ascPochhammer K (2 * k + 1)).eval (2 * c) ≠ 0) :
    terminatingSum [-(2 * k + 1 : K), b, c] [(b - (2 * k + 1) + 1) / 2, 2 * c] (2 * k + 1) =
      0 := by
  set l := (b - (2 * k + 1) + 1) / 2 with hl
  have hb : b = 2 * l + 2 * k := by rw [hl]; ring
  have hW := terminatingSum_watson_mul (2 * k + 1) l c h
  push_cast at hW
  rw [show 2 * l + (2 * k + 1) - 1 = 2 * l + 2 * (k : K) by ring, TauCeti.sum_watson_odd,
    ← hb] at hW
  exact (mul_eq_zero.1 hW).resolve_right h

/-- **Dzrbasjan's sum** (DLMF 16.4.8): over a field of characteristic zero, if `(d)₂ₙ ≠ 0`, then
`∑_{k ≤ n} (−n)ₖ (a)ₖ (1 − a)ₖ/((d)ₖ (1 − d − 2n)ₖ k!)
  = ((a + d)/2)ₙ ((d − a + 1)/2)ₙ/((d/2)ₙ ((d + 1)/2)ₙ)`.
The single hypothesis suffices, since `(1 − d − 2n)ₙ = (−1)ⁿ (d + n)ₙ` and
`(d/2)ₙ ((d + 1)/2)ₙ = (d)₂ₙ/4ⁿ`. -/
theorem terminatingSum_dzrbasjan (n : ℕ) (a d : K)
    (hd : (ascPochhammer K (2 * n)).eval d ≠ 0) :
    terminatingSum [-(n : K), a, 1 - a] [d, 1 - d - 2 * n] n =
      (ascPochhammer K n).eval ((a + d) / 2) * (ascPochhammer K n).eval ((d - a + 1) / 2) /
        ((ascPochhammer K n).eval (d / 2) * (ascPochhammer K n).eval ((d + 1) / 2)) := by
  -- the reflection `(1 − d − 2n + j)ₙ₋ⱼ = (−1)ⁿ⁻ʲ (d + n)ₙ₋ⱼ`, for `j ≤ n`
  have hr {j : ℕ} (hj : j ≤ n) : (ascPochhammer K (n - j)).eval (1 - d - 2 * n + j) =
      (-1) ^ (n - j) * (ascPochhammer K (n - j)).eval (d + n) := by
    rw [← TauCeti.ascPochhammer_eval_neg_sub_add_one, Nat.cast_sub hj]
    ring_nf
  -- `(d + j)ₙ₋ⱼ (d + n)ₙ₋ⱼ = (d + j)₂₍ₙ₋ⱼ₎`, for `j ≤ n`
  have hs {j : ℕ} (hj : j ≤ n) : (ascPochhammer K (n - j)).eval (d + j) *
      (ascPochhammer K (n - j)).eval (d + n) = (ascPochhammer K (2 * (n - j))).eval (d + j) := by
    rw [two_mul, TauCeti.ascPochhammer_add_eval, add_assoc, ← Nat.cast_add,
      Nat.add_sub_cancel' hj]
  have hlow : ([d, 1 - d - 2 * n].map fun x => (ascPochhammer K n).eval x).prod =
      (-1) ^ n * (ascPochhammer K (2 * n)).eval d := by
    have h0 := hs (Nat.zero_le n)
    have h1 := hr (Nat.zero_le n)
    simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at h0 h1
    simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one, h1, ← h0]
    ring
  have hS := terminatingSum_neg_natCast_cons_mul_prod n [a, 1 - a] [d, 1 - d - 2 * n]
    (by rw [hlow]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hd)
  rw [hlow] at hS
  have hsum : ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (n.choose j : K) *
      ([a, 1 - a].map fun x => (ascPochhammer K j).eval x).prod *
      ([d, 1 - d - 2 * n].map fun x => (ascPochhammer K (n - j)).eval (x + (j : K))).prod =
      (-1) ^ n * ∏ i ∈ Finset.range n, ((a + d + 2 * i) * (d + 1 - a + 2 * i)) := by
    rw [← TauCeti.sum_dzrbasjan, Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one, hr hjn, ← hs hjn]
    rw [← Nat.add_sub_cancel' hjn, pow_add, Nat.add_sub_cancel_left]
    ring
  rw [hsum] at hS
  -- `2ⁿ ((a + d)/2)ₙ` and `2ⁿ ((d − a + 1)/2)ₙ` are the two products, and
  -- `(d/2)ₙ ((d + 1)/2)ₙ = (d)₂ₙ/4ⁿ`
  have h1 := TauCeti.two_pow_mul_ascPochhammer_eval_div_two (a + d) n
  have h2 := TauCeti.two_pow_mul_ascPochhammer_eval_div_two (d - a + 1) n
  have h3 := TauCeti.prod_ascPochhammer_eval_div d 2 n
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero,
    Nat.cast_one, Nat.cast_ofNat, mul_comm n 2] at h3
  have hP : ∏ i ∈ Finset.range n, ((a + d + 2 * i) * (d + 1 - a + 2 * i)) =
      2 ^ n * (ascPochhammer K n).eval ((a + d) / 2) *
        (2 ^ n * (ascPochhammer K n).eval ((d - a + 1) / 2)) := by
    rw [h1, h2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  have h4 : (2 : K) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hS' : terminatingSum [-(n : K), a, 1 - a] [d, 1 - d - 2 * n] n *
      (ascPochhammer K (2 * n)).eval d =
      ∏ i ∈ Finset.range n, ((a + d + 2 * i) * (d + 1 - a + 2 * i)) :=
    mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.2 one_ne_zero)) (by linear_combination hS)
  rw [h3, eq_div_iff (div_ne_zero hd h4), mul_div_assoc', div_eq_iff h4]
  linear_combination hS' + hP

end List
