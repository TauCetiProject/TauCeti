/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Whipple's and Sheppard's transformations of terminating series

For `n : ℕ` and parameters in a field of characteristic zero, write `(x)ₖ` for the rising
factorial. Whipple's transformation of a balanced terminating `₄F₃(1)` (DLMF 16.4.14) states that
if `a + b + c − n + 1 = d + e + f`, then

`∑_{k ≤ n} (−n)ₖ (a)ₖ (b)ₖ (c)ₖ/((d)ₖ (e)ₖ (f)ₖ k!)
  = ((e − a)ₙ (f − a)ₙ/((e)ₙ (f)ₙ)) ∑_{k ≤ n} (−n)ₖ (a)ₖ (d − b)ₖ (d − c)ₖ
      /((d)ₖ (a − e − n + 1)ₖ (a − f − n + 1)ₖ k!)`,

provided `(d)ₙ (e)ₙ (f)ₙ (a − e − n + 1)ₙ (a − f − n + 1)ₙ ≠ 0`. Sheppard's transformation of a
terminating `₃F₂(1)` states that

`∑_{k ≤ n} (−n)ₖ (a)ₖ (b)ₖ/((d)ₖ (e)ₖ k!)
  = ((d − a)ₙ (e − a)ₙ/((d)ₙ (e)ₙ)) ∑_{k ≤ n} (−n)ₖ (a)ₖ (a + b − n − d − e + 1)ₖ
      /((a − n − d + 1)ₖ (a − n − e + 1)ₖ k!)`,

provided `(d)ₙ (e)ₙ (a − n − d + 1)ₙ (a − n − e + 1)ₙ ≠ 0`; no balance condition is needed. Both
sums are written with `List.terminatingSum`.

Each follows from an identity without denominators, valid for all parameters in every
commutative ring, obtained by multiplying the sums by their lower Pochhammer symbols of length
`n`.

## Main results

* `TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_whipple`: Whipple's transformation with
  cleared denominators.
* `TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_sheppard`: Sheppard's transformation with
  cleared denominators.
* `List.terminatingSum_whipple_4F3`: Whipple's transformation, DLMF 16.4.14.
* `List.terminatingSum_sheppard`: Sheppard's transformation.

## Implementation notes

In the cleared form, the right side is expanded by the Pfaff–Saalschütz sum in polynomial form
(Whipple) or by the Chu–Vandermonde identity (Sheppard), the two finite sums are interchanged,
and the inner sum is a balanced terminating `₃F₂(1)` with cleared denominators, evaluated by the
Pfaff–Saalschütz sum. This is the proof of Andrews–Askey–Roy, read backwards. The statements
follow the cleared forms `generalizedClearedFiniteHG_whipple` and
`generalizedClearedFiniteHG_sheppard` and their consequences
`balanced_fourFThree_of_finite_regular` and `sheppard_of_finite_regular` in
`DLMF/GeneralizedHypergeometric/ClearedTerminating.lean` and
`DLMF/GeneralizedHypergeometric/FiniteBalancedTransformations.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0); the proofs here are direct and work over
every commutative ring.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications 71, Cambridge University Press, 1999, Thm. 3.3.3, p. 140, and Cor. 3.3.4, p. 141.
* NIST *Digital Library of Mathematical Functions*, 16.4.14, <https://dlmf.nist.gov/16.4>.
-/

public section

noncomputable section

open Finset Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The double sum in the cleared forms of Whipple's and Sheppard's transformations: for weights
`w`, `∑_{j ≤ n} (−1)ʲ C(n, j) (a)ⱼ (a − n − e + 1 + j)ₙ₋ⱼ (a − n − f + 1 + j)ₙ₋ⱼ
∑_{k ≤ j} C(j, k) wₖ (a − n − e − f + 1)ⱼ₋ₖ` is
`∑_{k ≤ n} (−1)ᵏ C(n, k) (a)ₖ wₖ (e + k)ₙ₋ₖ (f + k)ₙ₋ₖ`. -/
private theorem sum_neg_one_pow_mul_choose_sum_choose (n : ℕ) (a e f : R) (w : ℕ → R) :
    ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j : R) * (ascPochhammer R j).eval a *
        (ascPochhammer R (n - j)).eval (a - n - e + 1 + j) *
        (ascPochhammer R (n - j)).eval (a - n - f + 1 + j) *
        ∑ k ∈ range (j + 1), (j.choose k : R) * w k *
          (ascPochhammer R (j - k)).eval (a - n - e - f + 1) =
      ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : R) * (ascPochhammer R k).eval a * w k *
        (ascPochhammer R (n - k)).eval (e + k) * (ascPochhammer R (n - k)).eval (f + k) := by
  simp only [mul_sum, range_eq_Ico]
  rw [← sum_Ico_Ico_comm]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_Ico.1 hk).2
  rw [sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
  -- the term of index `j = k + m` is `(−1)ᵏ C(n, k) (a)ₖ wₖ` times the `m`-th term of a
  -- balanced Pfaff–Saalschütz sum of length `n − k`
  have hterm (m : ℕ) : (-1) ^ (k + m) * ((n.choose (k + m) : ℕ) : R) *
      (ascPochhammer R (k + m)).eval a *
      (ascPochhammer R (n - (k + m))).eval (a - n - e + 1 + ((k + m : ℕ) : R)) *
      (ascPochhammer R (n - (k + m))).eval (a - n - f + 1 + ((k + m : ℕ) : R)) *
      (((k + m).choose k : ℕ) * w k * (ascPochhammer R (k + m - k)).eval (a - n - e - f + 1)) =
      (-1) ^ k * (n.choose k : R) * (ascPochhammer R k).eval a * w k *
        ((-1) ^ m * ((n - k).choose m : R) * (ascPochhammer R m).eval (a + k) *
          (ascPochhammer R m).eval (a - n - e - f + 1) *
          (ascPochhammer R (n - k - m)).eval (a - n - e + 1 + k + m) *
          (ascPochhammer R (n - k - m)).eval (a - n - f + 1 + k + m)) := by
    have hch : ((n.choose (k + m) : ℕ) : R) * ((k + m).choose k : ℕ) =
        (n.choose k : R) * ((n - k).choose m : ℕ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul (Nat.le_add_right k m),
        Nat.add_sub_cancel_left]
    rw [Nat.add_sub_cancel_left, ascPochhammer_add_eval, Nat.sub_add_eq, Nat.cast_add, pow_add,
      ← add_assoc, ← add_assoc]
    linear_combination ((-1) ^ k * (-1) ^ m * (ascPochhammer R k).eval a *
      (ascPochhammer R m).eval (a + k) *
      (ascPochhammer R (n - k - m)).eval (a - n - e + 1 + k + m) *
      (ascPochhammer R (n - k - m)).eval (a - n - f + 1 + k + m) * w k *
      (ascPochhammer R m).eval (a - n - e - f + 1)) * hch
  rw [sum_congr rfl fun m _ => hterm m, ← mul_sum]
  have hbal : a - n - e + 1 + k + (a - n - f + 1 + k) =
      a + k + (a - n - e - f + 1) + 1 - ((n - k : ℕ) : R) := by
    rw [Nat.cast_sub hkn]
    ring
  rw [sum_neg_one_pow_mul_choose_ascPochhammer_saalschutz (n - k) hbal,
    show a - n - e + 1 + k - (a + k) = 1 - (e + k) - n + k by ring,
    show a - n - e + 1 + k - (a - n - e - f + 1) = f + k by ring,
    ascPochhammer_eval_one_sub_sub_add]
  linear_combination ((-1) ^ k * (n.choose k : R) * (ascPochhammer R k).eval a * w k *
    (ascPochhammer R (n - k)).eval (e + k) * (ascPochhammer R (n - k)).eval (f + k)) *
    neg_one_pow_mul_neg_one_pow (α := R) (n - k)

/-- **Whipple's transformation with cleared denominators**: in every commutative ring, if
`a + b + c − n + 1 = d + e + f`, then
`∑_{k ≤ n} (−1)ᵏ C(n, k) (a)ₖ (b)ₖ (c)ₖ (d + k)ₙ₋ₖ (e + k)ₙ₋ₖ (f + k)ₙ₋ₖ` equals
`∑_{j ≤ n} (−1)ʲ C(n, j) (a)ⱼ (d − b)ⱼ (d − c)ⱼ (d + j)ₙ₋ⱼ (a − e − n + 1 + j)ₙ₋ⱼ
(a − f − n + 1 + j)ₙ₋ⱼ`. Over a field where the lower Pochhammer symbols do not vanish, this is
DLMF 16.4.14 multiplied by `(d)ₙ (e)ₙ (f)ₙ`; here no parameter is excluded. -/
theorem sum_neg_one_pow_mul_choose_ascPochhammer_whipple (n : ℕ) {a b c d e f : R}
    (h : a + b + c - n + 1 = d + e + f) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : R) * (ascPochhammer R k).eval a *
        (ascPochhammer R k).eval b * (ascPochhammer R k).eval c *
        (ascPochhammer R (n - k)).eval (d + k) * (ascPochhammer R (n - k)).eval (e + k) *
        (ascPochhammer R (n - k)).eval (f + k) =
      ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j : R) * (ascPochhammer R j).eval a *
        (ascPochhammer R j).eval (d - b) * (ascPochhammer R j).eval (d - c) *
        (ascPochhammer R (n - j)).eval (d + j) *
        (ascPochhammer R (n - j)).eval (a - e - n + 1 + j) *
        (ascPochhammer R (n - j)).eval (a - f - n + 1 + j) := by
  -- the Pfaff–Saalschütz sum expands `(d − b)ⱼ (d − c)ⱼ (d + j)ₙ₋ⱼ`
  have hexp (j : ℕ) (hj : j ≤ n) : (ascPochhammer R j).eval (d - b) *
      (ascPochhammer R j).eval (d - c) * (ascPochhammer R (n - j)).eval (d + j) =
      ∑ k ∈ range (j + 1), (j.choose k : R) * ((ascPochhammer R k).eval b *
        (ascPochhammer R k).eval c * (ascPochhammer R (n - k)).eval (d + k)) *
        (ascPochhammer R (j - k)).eval (a - n - e - f + 1) := by
    have hP := sum_choose_mul_ascPochhammer_saalschutz j (a - n - e - f + 1) b c
    rw [show a - n - e - f + 1 + b + c = d by linear_combination h,
      show a - n - e - f + 1 + b = d - c by linear_combination h,
      show a - n - e - f + 1 + c = d - b by linear_combination h] at hP
    rw [mul_comm ((ascPochhammer R j).eval (d - b)), ← hP, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hsplit : (ascPochhammer R (n - k)).eval (d + k) =
        (ascPochhammer R (j - k)).eval (d + k) * (ascPochhammer R (n - j)).eval (d + j) := by
      have hs := ascPochhammer_add_eval (d + k) (j - k) (n - j)
      rwa [show j - k + (n - j) = n - k by omega, Nat.cast_sub hkj, add_add_sub_cancel] at hs
    rw [hsplit]
    ring
  have hcore := sum_neg_one_pow_mul_choose_sum_choose n a e f
    fun k => (ascPochhammer R k).eval b * (ascPochhammer R k).eval c *
      (ascPochhammer R (n - k)).eval (d + k)
  refine ((sum_congr rfl fun k _ => by ring).trans hcore.symm).trans
    (sum_congr rfl fun j hj => ?_)
  rw [← hexp j (Nat.lt_succ_iff.1 (mem_range.1 hj)), sub_right_comm a (n : R) e,
    sub_right_comm a (n : R) f]
  ring

/-- **Sheppard's transformation with cleared denominators**: in every commutative ring,
`∑_{k ≤ n} (−1)ᵏ C(n, k) (a)ₖ (b)ₖ (d + k)ₙ₋ₖ (e + k)ₙ₋ₖ` equals
`∑_{j ≤ n} (−1)ʲ C(n, j) (a)ⱼ (a + b − n − d − e + 1)ⱼ (a − n − d + 1 + j)ₙ₋ⱼ
(a − n − e + 1 + j)ₙ₋ⱼ`, for all parameters. -/
theorem sum_neg_one_pow_mul_choose_ascPochhammer_sheppard (n : ℕ) (a b d e : R) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : R) * (ascPochhammer R k).eval a *
        (ascPochhammer R k).eval b * (ascPochhammer R (n - k)).eval (d + k) *
        (ascPochhammer R (n - k)).eval (e + k) =
      ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j : R) * (ascPochhammer R j).eval a *
        (ascPochhammer R j).eval (a + b - n - d - e + 1) *
        (ascPochhammer R (n - j)).eval (a - n - d + 1 + j) *
        (ascPochhammer R (n - j)).eval (a - n - e + 1 + j) := by
  -- the Chu–Vandermonde identity `(b + g)ⱼ = ∑_{k ≤ j} C(j, k) (b)ₖ (g)ⱼ₋ₖ`, from its
  -- alternating form by the reflections `(1 − g − j + k)ⱼ₋ₖ = (−1)ʲ⁻ᵏ (g)ⱼ₋ₖ`
  have hexp (j : ℕ) : (ascPochhammer R j).eval (a + b - n - d - e + 1) =
      ∑ k ∈ range (j + 1), (j.choose k : R) * (ascPochhammer R k).eval b *
        (ascPochhammer R (j - k)).eval (a - n - d - e + 1) := by
    set g := a - n - d - e + 1
    have hV := sum_neg_one_pow_mul_choose_ascPochhammer j b (1 - g - j)
    rw [show 1 - g - j - b = -(a + b - n - d - e + 1) - j + 1 by ring,
      ascPochhammer_eval_neg_sub_add_one] at hV
    rw [← neg_one_pow_mul_neg_one_pow_mul j ((ascPochhammer R j).eval _), ← hV, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [ascPochhammer_eval_one_sub_sub_add, ← neg_one_pow_add_eq_sub (Nat.lt_succ_iff.1
      (mem_range.1 hk)), pow_add]
    linear_combination ((j.choose k : R) * (ascPochhammer R k).eval b *
      (ascPochhammer R (j - k)).eval g) * ((-1) ^ j * (-1) ^ j *
        neg_one_pow_mul_neg_one_pow (α := R) k + neg_one_pow_mul_neg_one_pow (α := R) j)
  have hcore := sum_neg_one_pow_mul_choose_sum_choose n a d e fun k => (ascPochhammer R k).eval b
  refine ((sum_congr rfl fun k _ => by ring).trans hcore.symm).trans
    (sum_congr rfl fun j _ => ?_)
  rw [hexp j]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  ring

end TauCeti

namespace List

variable {K : Type*} [Field K] [CharZero K]

/-- **Whipple's transformation of a balanced terminating `₄F₃(1)`** (DLMF 16.4.14): for `n : ℕ`
and parameters in a field of characteristic zero with `a + b + c − n + 1 = d + e + f` and
`(d)ₙ (e)ₙ (f)ₙ (a − e − n + 1)ₙ (a − f − n + 1)ₙ ≠ 0`, the terminating sum with upper
parameters `−n, a, b, c` and lower parameters `d, e, f` is `(e − a)ₙ (f − a)ₙ/((e)ₙ (f)ₙ)` times
the one with upper parameters `−n, a, d − b, d − c` and lower parameters
`d, a − e − n + 1, a − f − n + 1`. -/
theorem terminatingSum_whipple_4F3 (n : ℕ) (a b c d e f : K)
    (hbal : a + b + c - n + 1 = d + e + f)
    (h : (ascPochhammer K n).eval d * (ascPochhammer K n).eval e * (ascPochhammer K n).eval f *
      (ascPochhammer K n).eval (a - e - n + 1) * (ascPochhammer K n).eval (a - f - n + 1) ≠ 0) :
    terminatingSum [-(n : K), a, b, c] [d, e, f] n =
      (ascPochhammer K n).eval (e - a) * (ascPochhammer K n).eval (f - a) /
          ((ascPochhammer K n).eval e * (ascPochhammer K n).eval f) *
        terminatingSum [-(n : K), a, d - b, d - c] [d, a - e - n + 1, a - f - n + 1] n := by
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨hd, he⟩, hf⟩, hA⟩, hB⟩ := h
  have hL := terminatingSum_neg_natCast_cons_mul_prod n [a, b, c] [d, e, f]
    (by simpa using mul_ne_zero hd (mul_ne_zero he hf))
  have hR := terminatingSum_neg_natCast_cons_mul_prod n [a, d - b, d - c]
    [d, a - e - n + 1, a - f - n + 1] (by simpa using mul_ne_zero hd (mul_ne_zero hA hB))
  simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one] at hL hR
  -- the cleared identity, with the reflections `(a − e − n + 1)ₙ = (−1)ⁿ (e − a)ₙ`
  have key : terminatingSum [-(n : K), a, b, c] [d, e, f] n *
      ((ascPochhammer K n).eval d * ((ascPochhammer K n).eval e * (ascPochhammer K n).eval f)) =
      terminatingSum [-(n : K), a, d - b, d - c] [d, a - e - n + 1, a - f - n + 1] n *
      ((ascPochhammer K n).eval d * ((ascPochhammer K n).eval (a - e - n + 1) *
        (ascPochhammer K n).eval (a - f - n + 1))) := by
    rw [hL, hR]
    refine (sum_congr rfl fun _ _ => ?_).trans
      ((TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_whipple n hbal).trans
        (sum_congr rfl fun _ _ => ?_)) <;> ring
  have hrefl (x : K) : (ascPochhammer K n).eval (a - x - n + 1) =
      (-1) ^ n * (ascPochhammer K n).eval (x - a) := by
    rw [← TauCeti.ascPochhammer_eval_neg_sub_add_one, neg_sub]
  rw [hrefl e, hrefl f] at key
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero he hf)]
  refine mul_left_cancel₀ hd ?_
  linear_combination key + ((ascPochhammer K n).eval d * (ascPochhammer K n).eval (e - a) *
    (ascPochhammer K n).eval (f - a) *
    terminatingSum [-(n : K), a, d - b, d - c] [d, a - e - n + 1, a - f - n + 1] n) *
    TauCeti.neg_one_pow_mul_neg_one_pow (α := K) n

/-- **Sheppard's transformation of a terminating `₃F₂(1)`**: for `n : ℕ` and parameters in a
field of characteristic zero with `(d)ₙ (e)ₙ (a − n − d + 1)ₙ (a − n − e + 1)ₙ ≠ 0`, the
terminating sum with upper parameters `−n, a, b` and lower parameters `d, e` is
`(d − a)ₙ (e − a)ₙ/((d)ₙ (e)ₙ)` times the one with upper parameters
`−n, a, a + b − n − d − e + 1` and lower parameters `a − n − d + 1, a − n − e + 1`. -/
theorem terminatingSum_sheppard (n : ℕ) (a b d e : K)
    (h : (ascPochhammer K n).eval d * (ascPochhammer K n).eval e *
      (ascPochhammer K n).eval (a - n - d + 1) * (ascPochhammer K n).eval (a - n - e + 1) ≠ 0) :
    terminatingSum [-(n : K), a, b] [d, e] n =
      (ascPochhammer K n).eval (d - a) * (ascPochhammer K n).eval (e - a) /
          ((ascPochhammer K n).eval d * (ascPochhammer K n).eval e) *
        terminatingSum [-(n : K), a, a + b - n - d - e + 1] [a - n - d + 1, a - n - e + 1] n := by
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨hd, he⟩, hD⟩, hE⟩ := h
  have hL := terminatingSum_neg_natCast_cons_mul_prod n [a, b] [d, e]
    (by simpa using mul_ne_zero hd he)
  have hR := terminatingSum_neg_natCast_cons_mul_prod n [a, a + b - n - d - e + 1]
    [a - n - d + 1, a - n - e + 1] (by simpa using mul_ne_zero hD hE)
  simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one] at hL hR
  -- the cleared identity, with the reflections `(a − n − d + 1)ₙ = (−1)ⁿ (d − a)ₙ`
  have key : terminatingSum [-(n : K), a, b] [d, e] n *
      ((ascPochhammer K n).eval d * (ascPochhammer K n).eval e) =
      terminatingSum [-(n : K), a, a + b - n - d - e + 1] [a - n - d + 1, a - n - e + 1] n *
      ((ascPochhammer K n).eval (a - n - d + 1) * (ascPochhammer K n).eval (a - n - e + 1)) := by
    rw [hL, hR]
    refine (sum_congr rfl fun _ _ => ?_).trans
      ((TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_sheppard n a b d e).trans
        (sum_congr rfl fun _ _ => ?_)) <;> ring
  have hrefl (x : K) : (ascPochhammer K n).eval (a - n - x + 1) =
      (-1) ^ n * (ascPochhammer K n).eval (x - a) := by
    rw [← TauCeti.ascPochhammer_eval_neg_sub_add_one, neg_sub, sub_right_comm]
  rw [hrefl d, hrefl e] at key
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hd he)]
  linear_combination key + ((ascPochhammer K n).eval (d - a) * (ascPochhammer K n).eval (e - a) *
    terminatingSum [-(n : K), a, a + b - n - d - e + 1] [a - n - d + 1, a - n - e + 1] n) *
    TauCeti.neg_one_pow_mul_neg_one_pow (α := K) n

end List
