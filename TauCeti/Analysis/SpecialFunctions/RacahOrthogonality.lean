/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Racah
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating.Transformations
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating.Dougall
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Orthogonality of the Racah polynomials

For real `β`, `γ`, `δ` the Racah polynomials `R_n(λ(y); -N - 1, β, γ, δ)`, `n ≤ N`
(`TauCeti.racahPolynomial`), with `λ(y) = y (y + γ + δ + 1)`, are orthogonal for the weight

`w_y = (γ + δ + 1 + 2y) / (γ + δ + 1 + y) ·
  (-N)_y (β + δ + 1)_y (γ + 1)_y (γ + δ + 2)_y /
    ((N + γ + δ + 2)_y (γ - β + 1)_y (δ + 1)_y y!)`

on the points `y = 0, …, N`, as long as the denominators do not vanish (DLMF 18.25.9 in the case
`α + 1 = -N` of 18.25.10, with the weight 18.25.11 and the norm 18.25.12). No sign of the weight
is assumed.

The proof is by finite sums, after multiplication by all denominators. The definition expands
`R_n` in the products `(-y)ₖ (y + γ + δ + 1)ₖ`, `k ≤ n`, and Whipple's transformation expands `R_m`
in the products `(γ + 1 + y)ⱼ (-δ - y)ⱼ`, `j ≤ m`. The weighted sum of a product of the two kinds is
the very well poised sum of Rogers and Dougall, and the remaining sum over `k` is a Saalschütz sum,
which vanishes for `j < n`.

## Main results

* `TauCeti.sum_racahPolynomial_mul_of_ne`: orthogonality for different degrees.
* `TauCeti.sum_racahPolynomial_mul_self`: the norm, without a division by `(β - N + 1)₂ₙ`.
* `TauCeti.sum_racahPolynomial_mul`: both, with the norm of DLMF 18.25.12.

## References

* NIST *Digital Library of Mathematical Functions*, 18.25.9–18.25.12,
  <https://dlmf.nist.gov/18.25>.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.5.4, pp. 552–553.

The statement of `TauCeti.sum_racahPolynomial_mul` is adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/ClebschGordan/Polynomials.lean`, where it is
stated without proof.
-/

public section

noncomputable section

open Finset Polynomial

namespace TauCeti

/-- The Racah polynomial `R_n(λ(y); -N - 1, β, γ, δ)` multiplied by
`(-N)ₙ (β + δ + 1)ₙ (γ + 1)ₙ`, with the denominators cancelled. -/
private def racahCleared (N n : ℕ) (β γ δ y : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (-1) ^ k * n.choose k * (ascPochhammer ℝ k).eval (n + β - N) *
    (ascPochhammer ℝ k).eval (-y) * (ascPochhammer ℝ k).eval (y + γ + δ + 1) *
    (ascPochhammer ℝ (n - k)).eval (γ + 1 + k) * (ascPochhammer ℝ (n - k)).eval (-(N : ℝ) + k) *
    (ascPochhammer ℝ (n - k)).eval (β + δ + 1 + k)

/-- `TauCeti.racahCleared` is `(-N)ₙ (β + δ + 1)ₙ (γ + 1)ₙ R_n(λ(y); -N - 1, β, γ, δ)`. -/
private theorem ascPochhammer_eval_mul_racahPolynomial {N n : ℕ} (hn : n ≤ N) {β γ δ : ℝ}
    (hβ : (ascPochhammer ℝ n).eval (β + δ + 1) ≠ 0) (hγ : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0)
    (y : ℝ) :
    (ascPochhammer ℝ n).eval (-(N : ℝ)) * (ascPochhammer ℝ n).eval (β + δ + 1) *
        (ascPochhammer ℝ n).eval (γ + 1) * racahPolynomial n (-(N : ℝ) - 1) β γ δ y =
      racahCleared N n β γ δ y := by
  have h := List.terminatingSum_neg_natCast_cons_mul_prod n
    [n + (-(N : ℝ) - 1) + β + 1, -y, y + γ + δ + 1] [-(N : ℝ) - 1 + 1, β + δ + 1, γ + 1]
    (by simp [ascPochhammer_eval_neg_natCast_ne_zero (R := ℝ) hn, hβ, hγ])
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    sub_add_cancel] at h
  rw [racahPolynomial_def, sub_add_cancel, mul_comm, mul_assoc (eval _ _), h, racahCleared]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show n + (-(N : ℝ) - 1) + β + 1 = n + β - N by ring]
  ring

/-- Whipple's transformation expands the cleared Racah polynomial in the products
`(γ + 1 + y)ⱼ (-δ - y)ⱼ`. -/
private theorem racahCleared_eq_sum (N n : ℕ) (β γ δ y : ℝ) :
    racahCleared N n β γ δ y =
      ∑ j ∈ range (n + 1), (-1) ^ j * n.choose j * (ascPochhammer ℝ j).eval (n + β - N) *
        (ascPochhammer ℝ j).eval (γ + 1 + y) * (ascPochhammer ℝ j).eval (-δ - y) *
        (ascPochhammer ℝ (n - j)).eval (γ + 1 + j) * (ascPochhammer ℝ (n - j)).eval (β + 1 + j) *
        (ascPochhammer ℝ (n - j)).eval (-(N : ℝ) - δ + j) := by
  rw [racahCleared, sum_neg_one_pow_mul_choose_ascPochhammer_whipple n (by ring)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show γ + 1 - -y = γ + 1 + y by ring, show γ + 1 - (y + γ + δ + 1) = -δ - y by ring,
    show n + β - N - -(N : ℝ) - n + 1 + j = β + 1 + j by ring,
    show n + β - N - (β + δ + 1) - n + 1 + j = -(N : ℝ) - δ + j by ring]

/-- The weight of the Racah polynomials multiplied by
`(γ + δ + 1) (N + γ + δ + 2)_N (γ - β + 1)_N (δ + 1)_N`, with the denominators cancelled. -/
private def racahWeight (N : ℕ) (β γ δ : ℝ) (y : ℕ) : ℝ :=
  (-1) ^ y * N.choose y * (γ + δ + 1 + 2 * y) * ((ascPochhammer ℝ y).eval (γ + δ + 1) *
    (ascPochhammer ℝ y).eval (β + δ + 1) * (ascPochhammer ℝ y).eval (γ + 1)) *
    ((ascPochhammer ℝ (N - y)).eval (γ + δ + 1 + N + 1 + y) *
      (ascPochhammer ℝ (N - y)).eval (γ - β + 1 + y) * (ascPochhammer ℝ (N - y)).eval (δ + 1 + y))

/-- The cleared weight on `0, …, k + i + l` at the point `k + i`, with the parameters shifted
by `k`. -/
private theorem racahWeight_add (k i l : ℕ) (β γ δ : ℝ) :
    racahWeight (k + (i + l)) β γ δ (k + i) =
      (-1) ^ (k + i) * (k + (i + l)).choose (k + i) * (γ + δ + 1 + 2 * k + 2 * i) *
        ((ascPochhammer ℝ (k + i)).eval (γ + δ + 1) *
          ((ascPochhammer ℝ k).eval (β + δ + 1) * (ascPochhammer ℝ i).eval (β + δ + 1 + k)) *
          (ascPochhammer ℝ (k + i)).eval (γ + 1)) *
        ((ascPochhammer ℝ l).eval (γ + δ + 1 + 2 * k + (i + l : ℕ) + 1 + i) *
          (ascPochhammer ℝ l).eval (γ + δ + 1 + 2 * k - (β + δ + 1 + k) + 1 + i) *
          (ascPochhammer ℝ l).eval (δ + 1 + (k + i : ℕ))) := by
  rw [racahWeight, show k + (i + l) - (k + i) = l by omega,
    ascPochhammer_add_eval (β + δ + 1) k i,
    show γ + δ + 1 + (k + (i + l) : ℕ) + 1 + ((k + i : ℕ) : ℝ) =
      γ + δ + 1 + 2 * k + (i + l : ℕ) + 1 + i by push_cast; ring,
    show γ - β + 1 + ((k + i : ℕ) : ℝ) = γ + δ + 1 + 2 * k - (β + δ + 1 + k) + 1 + i by
      push_cast; ring,
    show γ + δ + 1 + 2 * ((k + i : ℕ) : ℝ) = γ + δ + 1 + 2 * k + 2 * i by push_cast; ring]

/-- The cleared weight at `y = k + i` times `(-y)ₖ (y + γ + δ + 1)ₖ (γ + 1 + y)ⱼ (-δ - y)ⱼ` is, up
to a factor that does not depend on `i`, the `i`-th term of a Rogers–Dougall sum of length `M`. -/
private theorem racahWeight_mul (i M k j : ℕ) (β γ δ : ℝ) :
    racahWeight (k + M) β γ δ (k + i) *
        ((ascPochhammer ℝ k).eval (-((k + i : ℕ) : ℝ)) *
          (ascPochhammer ℝ k).eval (((k + i : ℕ) : ℝ) + γ + δ + 1) *
          ((ascPochhammer ℝ j).eval (γ + 1 + (k + i : ℕ)) *
            (ascPochhammer ℝ j).eval (-δ - (k + i : ℕ)))) =
      (-1) ^ (j + k) * (ascPochhammer ℝ k).eval (-((k + M : ℕ) : ℝ)) *
        (ascPochhammer ℝ k).eval (β + δ + 1) * (ascPochhammer ℝ (j + k)).eval (γ + 1) *
        (ascPochhammer ℝ j).eval (δ + 1 - j + (k + M : ℕ)) *
        (ascPochhammer ℝ (2 * k)).eval (γ + δ + 1) *
        ((-1) ^ i * M.choose i * (γ + δ + 1 + 2 * k + 2 * i) *
          ((ascPochhammer ℝ i).eval (γ + δ + 1 + 2 * k) *
            (ascPochhammer ℝ i).eval (β + δ + 1 + k) *
            (ascPochhammer ℝ i).eval (γ + 1 + (j + k : ℕ))) *
          ((ascPochhammer ℝ (M - i)).eval (γ + δ + 1 + 2 * k + M + 1 + i) *
            (ascPochhammer ℝ (M - i)).eval (γ + δ + 1 + 2 * k - (β + δ + 1 + k) + 1 + i) *
            (ascPochhammer ℝ (M - i)).eval
              (γ + δ + 1 + 2 * k - (γ + 1 + (j + k : ℕ)) + 1 + i))) := by
  rcases lt_or_ge M i with hi | hi
  · simp [racahWeight, Nat.choose_eq_zero_of_lt, hi]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hchoose : ((k + (i + l)).choose (k + i) * (k + i).choose k : ℝ) =
      (k + (i + l)).choose k * (i + l).choose i := by
    have := Nat.choose_mul (n := k + (i + l)) (k := k + i) (s := k) (Nat.le_add_right k i)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have hg : (ascPochhammer ℝ (k + i)).eval (γ + δ + 1) *
      (ascPochhammer ℝ k).eval (((k + i : ℕ) : ℝ) + γ + δ + 1) =
      (ascPochhammer ℝ (2 * k)).eval (γ + δ + 1) *
        (ascPochhammer ℝ i).eval (γ + δ + 1 + 2 * k) := by
    rw [show ((k + i : ℕ) : ℝ) + γ + δ + 1 = γ + δ + 1 + (k + i : ℕ) by ring,
      ← ascPochhammer_add_eval, show k + i + k = 2 * k + i by ring, ascPochhammer_add_eval,
      Nat.cast_mul, Nat.cast_ofNat]
  have hc : (ascPochhammer ℝ (k + i)).eval (γ + 1) *
      (ascPochhammer ℝ j).eval (γ + 1 + (k + i : ℕ)) =
      (ascPochhammer ℝ (j + k)).eval (γ + 1) *
        (ascPochhammer ℝ i).eval (γ + 1 + (j + k : ℕ)) := by
    rw [← ascPochhammer_add_eval, ← ascPochhammer_add_eval, show k + i + j = j + k + i by ring]
  -- the reflected factor shifts the lower parameter `δ + 1` to `δ + 1 - j`
  have hd : (ascPochhammer ℝ l).eval (δ + 1 + (k + i : ℕ)) *
      (ascPochhammer ℝ j).eval (-δ - (k + i : ℕ)) =
      (-1) ^ j * (ascPochhammer ℝ j).eval (δ + 1 - j + (k + (i + l) : ℕ)) *
        (ascPochhammer ℝ l).eval (δ + 1 - j + (k + i : ℕ)) := by
    have h₁ := ascPochhammer_eval_neg_sub_add_one (δ + 1 - j + (k + i : ℕ)) j
    have h₂ := ascPochhammer_add_eval (δ + 1 - j + (k + i : ℕ)) j l
    rw [add_comm j l, ascPochhammer_add_eval,
      show δ + 1 - j + (k + i : ℕ) + (l : ℝ) = δ + 1 - j + (k + (i + l) : ℕ) by push_cast; ring,
      show δ + 1 - j + (k + i : ℕ) + (j : ℝ) = δ + 1 + (k + i : ℕ) by ring] at h₂
    rw [show -δ - ((k + i : ℕ) : ℝ) = -(δ + 1 - j + (k + i : ℕ)) - j + 1 by ring, h₁]
    linear_combination -(-1 : ℝ) ^ j * h₂
  rw [racahWeight_add, Nat.add_sub_cancel_left, ascPochhammer_eval_neg_natCast,
    ascPochhammer_eval_neg_natCast,
    show γ + δ + 1 + 2 * k - (γ + 1 + (j + k : ℕ)) + 1 + (i : ℝ) = δ + 1 - j + (k + i : ℕ) by
      push_cast; ring]
  calc _ = (-1) ^ (k + i) * (-1) ^ k * k.factorial *
        ((k + (i + l)).choose (k + i) * (k + i).choose k) * (γ + δ + 1 + 2 * k + 2 * i) *
        ((ascPochhammer ℝ k).eval (β + δ + 1) * (ascPochhammer ℝ i).eval (β + δ + 1 + k)) *
        ((ascPochhammer ℝ l).eval (γ + δ + 1 + 2 * k + (i + l : ℕ) + 1 + i) *
          (ascPochhammer ℝ l).eval (γ + δ + 1 + 2 * k - (β + δ + 1 + k) + 1 + i)) *
        ((ascPochhammer ℝ (k + i)).eval (γ + δ + 1) *
          (ascPochhammer ℝ k).eval (((k + i : ℕ) : ℝ) + γ + δ + 1)) *
        ((ascPochhammer ℝ (k + i)).eval (γ + 1) *
          (ascPochhammer ℝ j).eval (γ + 1 + (k + i : ℕ))) *
        ((ascPochhammer ℝ l).eval (δ + 1 + (k + i : ℕ)) *
          (ascPochhammer ℝ j).eval (-δ - (k + i : ℕ))) := by ring
    _ = _ := by
      rw [hchoose, hg, hc, hd]
      ring

/-- The moments of the cleared weight against `(-y)ₖ (y + γ + δ + 1)ₖ (γ + 1 + y)ⱼ (-δ - y)ⱼ`, by
the Rogers–Dougall sum. -/
private theorem sum_racahWeight_mul (N k j : ℕ) (β γ δ : ℝ) :
    ∑ y ∈ range (N + 1), racahWeight N β γ δ y *
        ((ascPochhammer ℝ k).eval (-(y : ℝ)) * (ascPochhammer ℝ k).eval (y + γ + δ + 1) *
          ((ascPochhammer ℝ j).eval (γ + 1 + y) * (ascPochhammer ℝ j).eval (-δ - y))) =
      (-1) ^ (j + k) * (ascPochhammer ℝ k).eval (-(N : ℝ)) *
        (ascPochhammer ℝ k).eval (β + δ + 1) * (ascPochhammer ℝ (j + k)).eval (γ + 1) *
        (ascPochhammer ℝ j).eval (δ + 1 - j + N) *
        (ascPochhammer ℝ (2 * N + 1)).eval (γ + δ + 1) *
        (ascPochhammer ℝ (N - k)).eval (-β - j) := by
  rcases lt_or_ge N k with hk | hk
  · rw [ascPochhammer_eval_neg_natCast_of_lt hk, sum_eq_zero fun y hy ↦ by
      rw [ascPochhammer_eval_neg_natCast_of_lt ((mem_range_succ_iff.1 hy).trans_lt hk)]; ring]
    ring
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_assoc, sum_range_add,
    sum_eq_zero fun y hy ↦ by rw [ascPochhammer_eval_neg_natCast_of_lt (mem_range.1 hy)]; ring,
    zero_add]
  rw [sum_congr rfl fun i _ ↦ racahWeight_mul i M k j β γ δ,
    ← mul_sum, sum_neg_one_pow_mul_choose_ascPochhammer_rogersDougall,
    Nat.add_sub_cancel_left, show 2 * (k + M) + 1 = 2 * k + (2 * M + 1) by ring,
    ascPochhammer_add_eval _ (2 * k),
    show γ + δ + 1 + 2 * k - (β + δ + 1 + k) - (γ + 1 + (j + k : ℕ)) + 1 = -β - (j : ℝ) by
      push_cast; ring]
  push_cast
  ring

/-- For `n > N` the cleared Racah polynomial of degree `n` vanishes at the points `0, …, N`. -/
private theorem racahCleared_eq_zero {N n y : ℕ} (hn : N < n) (hy : y ≤ N) (β γ δ : ℝ) :
    racahCleared N n β γ δ y = 0 := by
  refine sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge N k with hk | hk
  · rw [ascPochhammer_eval_neg_natCast_of_lt (hy.trans_lt hk)]
    ring
  · rw [show -(N : ℝ) + k = -((N - k : ℕ) : ℝ) by rw [Nat.cast_sub hk]; ring,
      ascPochhammer_eval_neg_natCast_of_lt (by omega : N - k < n - k)]
    ring

/-- The cleared Racah polynomial of degree `n` is orthogonal to `(γ + 1 + y)ⱼ (-δ - y)ⱼ` for
`j < n`; the case `j = n` gives the norm. -/
private theorem sum_racahWeight_mul_racahCleared (N : ℕ) {n j : ℕ} (hj : j ≤ n)
    (β γ δ : ℝ) :
    ∑ y ∈ range (N + 1), racahWeight N β γ δ y * racahCleared N n β γ δ y *
        ((ascPochhammer ℝ j).eval (γ + 1 + y) * (ascPochhammer ℝ j).eval (-δ - y)) =
      if j = n then (ascPochhammer ℝ n).eval (-(N : ℝ)) * (ascPochhammer ℝ n).eval (β + δ + 1) *
        (ascPochhammer ℝ n).eval (γ + 1) * (ascPochhammer ℝ n).eval (δ + 1 - n + N) *
        (ascPochhammer ℝ (2 * N + 1)).eval (γ + δ + 1) * (ascPochhammer ℝ (N - n)).eval (-β - n) *
        n.factorial * (ascPochhammer ℝ n).eval (γ + 1 - (n + β - N))
      else 0 := by
  rcases lt_or_ge N n with hn | hn
  · rw [ascPochhammer_eval_neg_natCast_of_lt hn, sum_eq_zero fun y hy ↦ by
      rw [racahCleared_eq_zero hn (mem_range_succ_iff.1 hy)]; ring]
    simp
  have hterm (k) (hk : k ∈ range (n + 1)) :
      ∑ y ∈ range (N + 1), racahWeight N β γ δ y * ((-1) ^ k * n.choose k *
        (ascPochhammer ℝ k).eval (n + β - N) * (ascPochhammer ℝ k).eval (-(y : ℝ)) *
        (ascPochhammer ℝ k).eval (y + γ + δ + 1) * (ascPochhammer ℝ (n - k)).eval (γ + 1 + k) *
        (ascPochhammer ℝ (n - k)).eval (-(N : ℝ) + k) *
        (ascPochhammer ℝ (n - k)).eval (β + δ + 1 + k)) *
        ((ascPochhammer ℝ j).eval (γ + 1 + y) * (ascPochhammer ℝ j).eval (-δ - y)) =
      (-1) ^ j * (ascPochhammer ℝ n).eval (-(N : ℝ)) * (ascPochhammer ℝ n).eval (β + δ + 1) *
        (ascPochhammer ℝ j).eval (γ + 1) * (ascPochhammer ℝ j).eval (δ + 1 - j + N) *
        (ascPochhammer ℝ (2 * N + 1)).eval (γ + δ + 1) * (ascPochhammer ℝ (N - n)).eval (-β - j) *
        (n.choose k * (ascPochhammer ℝ k).eval (n + β - N) *
          (ascPochhammer ℝ k).eval (γ + 1 + j) *
          (ascPochhammer ℝ (n - k)).eval (-(n + β - N) - j) *
          (ascPochhammer ℝ (n - k)).eval
            (-(n + β - N) - j + (n + β - N) + (γ + 1 + j) + k)) := by
    have hk : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    calc _ = (-1) ^ k * n.choose k * (ascPochhammer ℝ k).eval (n + β - N) *
          (ascPochhammer ℝ (n - k)).eval (γ + 1 + k) *
          (ascPochhammer ℝ (n - k)).eval (-(N : ℝ) + k) *
          (ascPochhammer ℝ (n - k)).eval (β + δ + 1 + k) *
          ∑ y ∈ range (N + 1), racahWeight N β γ δ y *
            ((ascPochhammer ℝ k).eval (-(y : ℝ)) * (ascPochhammer ℝ k).eval (y + γ + δ + 1) *
              ((ascPochhammer ℝ j).eval (γ + 1 + y) * (ascPochhammer ℝ j).eval (-δ - y))) := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ ↦ by ring
      _ = _ := by
          rw [sum_racahWeight_mul, ascPochhammer_eval_eq_mul_of_le (-(N : ℝ)) hk,
            ascPochhammer_eval_eq_mul_of_le (β + δ + 1) hk, ascPochhammer_add_eval _ j k,
            show N - k = N - n + (n - k) by omega, ascPochhammer_add_eval _ (N - n),
            show -β - j + ((N - n : ℕ) : ℝ) = -(n + β - N) - j by rw [Nat.cast_sub hn]; ring,
            show -(n + β - N) - j + (n + β - N) + (γ + 1 + j) + k = γ + 1 + (k : ℝ) by ring,
            pow_add]
          rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> ring
  simp only [racahCleared, mul_sum, sum_mul]
  rw [sum_comm, sum_congr rfl hterm, ← mul_sum, sum_choose_mul_ascPochhammer_saalschutz,
    show -(n + β - N) - j + (n + β - N) = -(j : ℝ) by ring,
    show -(n + β - N) - j + (γ + 1 + j) = γ + 1 - (n + β - N) by ring]
  split_ifs with h
  · subst h
    rw [ascPochhammer_eval_neg_natCast j j, Nat.choose_self]
    rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> push_cast <;> ring
  · rw [ascPochhammer_eval_neg_natCast_of_lt (lt_of_le_of_ne hj h)]
    ring

/-- Orthogonality and norm of the cleared Racah polynomials. -/
private theorem sum_racahWeight_mul_racahCleared_mul_racahCleared (N n m : ℕ)
    (β γ δ : ℝ) :
    ∑ y ∈ range (N + 1), racahWeight N β γ δ y * racahCleared N n β γ δ y *
        racahCleared N m β γ δ y =
      if n = m then (-1) ^ n * (ascPochhammer ℝ n).eval (n + β - N) *
        ((ascPochhammer ℝ n).eval (-(N : ℝ)) * (ascPochhammer ℝ n).eval (β + δ + 1) *
        (ascPochhammer ℝ n).eval (γ + 1) * (ascPochhammer ℝ n).eval (δ + 1 - n + N) *
        (ascPochhammer ℝ (2 * N + 1)).eval (γ + δ + 1) * (ascPochhammer ℝ (N - n)).eval (-β - n) *
        n.factorial * (ascPochhammer ℝ n).eval (γ + 1 - (n + β - N)))
      else 0 := by
  wlog hm : m ≤ n generalizing n m
  · rw [ite_eq_right (by omega), ← (this m n (le_of_not_ge hm)).trans (ite_eq_right (by omega))]
    exact sum_congr rfl fun y _ ↦ by ring
  have hterm (j : ℕ) :
      ∑ y ∈ range (N + 1), racahWeight N β γ δ y * racahCleared N n β γ δ y *
        ((-1) ^ j * m.choose j * (ascPochhammer ℝ j).eval (m + β - N) *
        (ascPochhammer ℝ j).eval (γ + 1 + y) * (ascPochhammer ℝ j).eval (-δ - y) *
        (ascPochhammer ℝ (m - j)).eval (γ + 1 + j) * (ascPochhammer ℝ (m - j)).eval (β + 1 + j) *
        (ascPochhammer ℝ (m - j)).eval (-(N : ℝ) - δ + j)) =
      (-1) ^ j * m.choose j * (ascPochhammer ℝ j).eval (m + β - N) *
        (ascPochhammer ℝ (m - j)).eval (γ + 1 + j) * (ascPochhammer ℝ (m - j)).eval (β + 1 + j) *
        (ascPochhammer ℝ (m - j)).eval (-(N : ℝ) - δ + j) *
        ∑ y ∈ range (N + 1), racahWeight N β γ δ y * racahCleared N n β γ δ y *
          ((ascPochhammer ℝ j).eval (γ + 1 + y) * (ascPochhammer ℝ j).eval (-δ - y)) := by
    rw [mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  simp only [racahCleared_eq_sum N m, mul_sum]
  rw [sum_comm, sum_congr rfl fun j hj ↦ (hterm j).trans
    (by rw [sum_racahWeight_mul_racahCleared N ((Nat.lt_succ_iff.1 (mem_range.1 hj)).trans hm)])]
  split_ifs with h
  · subst h
    rw [sum_eq_single n (fun j _ hj ↦ by rw [ite_eq_right hj, mul_zero]) (by simp),
      ite_eq_left rfl]
    simp
  · refine sum_eq_zero fun j hj ↦ ?_
    rw [ite_eq_right (by have := mem_range.1 hj; omega), mul_zero]

/-- The factorisation `(g)_{2N+1} = g (g + 1)_N (g + 1 + N)_N` at `g = γ + δ + 1`. -/
private theorem ascPochhammer_two_mul_add_one_eval_eq (N : ℕ) (γ δ : ℝ) :
    (ascPochhammer ℝ (2 * N + 1)).eval (γ + δ + 1) =
      (γ + δ + 1) * (ascPochhammer ℝ N).eval (γ + δ + 2) *
        (ascPochhammer ℝ N).eval (N + γ + δ + 2) := by
  rw [show 2 * N + 1 = N + N + 1 by ring, ascPochhammer_succ_eval_left, ascPochhammer_add_eval,
    show γ + δ + 1 + 1 = γ + δ + 2 by ring, show γ + δ + 2 + (N : ℝ) = N + γ + δ + 2 by ring,
    mul_assoc]

/-- `TauCeti.racahWeight` is the weight of the Racah polynomials times its denominators at `N`. -/
private theorem racahWeight_eq {N : ℕ} (y : ℕ) {β γ δ : ℝ}
    (h₁ : (ascPochhammer ℝ (2 * N + 1)).eval (γ + δ + 1) ≠ 0)
    (h₂ : (ascPochhammer ℝ N).eval (γ - β + 1) ≠ 0) (h₃ : (ascPochhammer ℝ N).eval (δ + 1) ≠ 0) :
    racahWeight N β γ δ y = (γ + δ + 1) * (ascPochhammer ℝ N).eval (N + γ + δ + 2) *
      (ascPochhammer ℝ N).eval (γ - β + 1) * (ascPochhammer ℝ N).eval (δ + 1) *
        (((γ + δ + 1 + 2 * y) / (γ + δ + 1 + y)) *
          ((ascPochhammer ℝ y).eval (-(N : ℝ)) * (ascPochhammer ℝ y).eval (β + δ + 1) *
              (ascPochhammer ℝ y).eval (γ + 1) * (ascPochhammer ℝ y).eval (γ + δ + 2) /
            ((ascPochhammer ℝ y).eval (N + γ + δ + 2) * (ascPochhammer ℝ y).eval (γ - β + 1) *
              (ascPochhammer ℝ y).eval (δ + 1) * y.factorial))) := by
  rcases lt_or_ge N y with hy | hy
  · simp [racahWeight, Nat.choose_eq_zero_of_lt hy, ascPochhammer_eval_neg_natCast_of_lt hy]
  have hy₀ : γ + δ + 1 + y ≠ 0 := by
    simpa using ascPochhammer_eval_add_ne_zero_of_add_le (k := 1) (by omega : y + 1 ≤ 2 * N + 1) h₁
  rw [ascPochhammer_two_mul_add_one_eval_eq] at h₁
  have h₁' := ascPochhammer_eval_ne_zero_of_le hy (right_ne_zero_of_mul h₁)
  have h₂' := ascPochhammer_eval_ne_zero_of_le hy h₂
  have h₃' := ascPochhammer_eval_ne_zero_of_le hy h₃
  have hg : (ascPochhammer ℝ y).eval (γ + δ + 1) =
      (γ + δ + 1) * (ascPochhammer ℝ y).eval (γ + δ + 2) / (γ + δ + 1 + y) := by
    rw [eq_div_iff hy₀, ← ascPochhammer_succ_eval, ascPochhammer_succ_eval_left,
      show γ + δ + 1 + 1 = γ + δ + 2 by ring]
  rw [racahWeight, hg, ascPochhammer_eval_eq_mul_of_le (N + γ + δ + 2) hy,
    ascPochhammer_eval_eq_mul_of_le (γ - β + 1) hy, ascPochhammer_eval_eq_mul_of_le (δ + 1) hy,
    ascPochhammer_eval_neg_natCast,
    show γ + δ + 1 + N + 1 + (y : ℝ) = N + γ + δ + 2 + y by ring]
  have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
  clear h₁ h₂ h₃ hg
  generalize (ascPochhammer ℝ y).eval (N + γ + δ + 2) = A at *
  generalize (ascPochhammer ℝ y).eval (γ - β + 1) = B at *
  generalize (ascPochhammer ℝ y).eval (δ + 1) = D at *
  generalize γ + δ + 1 + (y : ℝ) = s at *
  field_simp

/-- Orthogonality and norm of the Racah polynomials, for ordered degrees. -/
private theorem sum_racahPolynomial_mul_of_le {N n m : ℕ} (hn : n ≤ N) (hm : m ≤ n) {β γ δ : ℝ}
    (h₁ : (ascPochhammer ℝ (2 * N + 1)).eval (γ + δ + 1) ≠ 0)
    (h₂ : (ascPochhammer ℝ N).eval (γ - β + 1) ≠ 0) (h₃ : (ascPochhammer ℝ N).eval (δ + 1) ≠ 0)
    (h₄ : (ascPochhammer ℝ n).eval (β + δ + 1) ≠ 0)
    (h₅ : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0) :
    ∑ y ∈ range (N + 1),
        racahPolynomial n (-(N : ℝ) - 1) β γ δ y * racahPolynomial m (-(N : ℝ) - 1) β γ δ y *
          ((γ + δ + 1 + 2 * y) / (γ + δ + 1 + y)) *
          ((ascPochhammer ℝ y).eval (-(N : ℝ)) * (ascPochhammer ℝ y).eval (β + δ + 1) *
              (ascPochhammer ℝ y).eval (γ + 1) * (ascPochhammer ℝ y).eval (γ + δ + 2) /
            ((ascPochhammer ℝ y).eval (N + γ + δ + 2) * (ascPochhammer ℝ y).eval (γ - β + 1) *
              (ascPochhammer ℝ y).eval (δ + 1) * y.factorial)) =
      if n = m then
        (-1) ^ n * (ascPochhammer ℝ N).eval (γ + δ + 2) /
            ((ascPochhammer ℝ N).eval (γ - β + 1) * (ascPochhammer ℝ N).eval (δ + 1)) *
          ((ascPochhammer ℝ n).eval (n + β - N) * n.factorial *
            (ascPochhammer ℝ (N - n)).eval (-β - n)) *
          ((ascPochhammer ℝ n).eval (β - N - γ) * (ascPochhammer ℝ n).eval (-(N : ℝ) - δ) /
            ((ascPochhammer ℝ n).eval (-(N : ℝ)) * (ascPochhammer ℝ n).eval (β + δ + 1) *
              (ascPochhammer ℝ n).eval (γ + 1)))
      else 0 := by
  have key := sum_racahWeight_mul_racahCleared_mul_racahCleared N n m β γ δ
  have h₄' := ascPochhammer_eval_ne_zero_of_le hm h₄
  have h₅' := ascPochhammer_eval_ne_zero_of_le hm h₅
  have hNn := ascPochhammer_eval_neg_natCast_ne_zero (R := ℝ) hn
  have hNm := ascPochhammer_eval_neg_natCast_ne_zero (R := ℝ) (hm.trans hn)
  rw [sum_congr rfl fun y _ ↦ by
    rw [racahWeight_eq y h₁ h₂ h₃,
      ← ascPochhammer_eval_mul_racahPolynomial hn h₄ h₅,
      ← ascPochhammer_eval_mul_racahPolynomial (hm.trans hn) h₄' h₅'],
    ascPochhammer_two_mul_add_one_eval_eq] at key
  rw [ascPochhammer_two_mul_add_one_eval_eq, mul_assoc] at h₁
  have h₀ := left_ne_zero_of_mul h₁
  have h₆ := right_ne_zero_of_mul (right_ne_zero_of_mul h₁)
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ h₆) h₂) h₃)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hNn h₄) h₅) (mul_ne_zero (mul_ne_zero hNm h₄') h₅'))) ?_
  rw [mul_sum]
  refine (sum_congr rfl fun y _ ↦ by ring).trans (key.trans ?_)
  split_ifs with h
  · subst h
    -- the two reflected factors
    have hδ := ascPochhammer_eval_neg_sub_add_one (-(N : ℝ) - δ) n
    have hβ := ascPochhammer_eval_neg_sub_add_one (β - N - γ) n
    rw [show -(-(N : ℝ) - δ) - n + 1 = δ + 1 - n + N by ring] at hδ
    rw [show -(β - N - γ) - n + 1 = γ + 1 - (n + β - N) by ring] at hβ
    rw [hδ, hβ]
    field_simp
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> ring
  · rw [mul_zero]

/-- **Orthogonality of the Racah polynomials** of different degrees `n, m ≤ N`, for the weight of
DLMF 18.25.11 with `α + 1 = -N`. The hypotheses say that no denominator vanishes; there is no
condition on the sign of the weight. -/
theorem sum_racahPolynomial_mul_of_ne {N n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) (hnm : n ≠ m)
    {β γ δ : ℝ}
    (h₁ : (ascPochhammer ℝ (2 * N + 1)).eval (γ + δ + 1) ≠ 0)
    (h₂ : (ascPochhammer ℝ N).eval (γ - β + 1) ≠ 0) (h₃ : (ascPochhammer ℝ N).eval (δ + 1) ≠ 0)
    (h₄ : (ascPochhammer ℝ (max n m)).eval (β + δ + 1) ≠ 0)
    (h₅ : (ascPochhammer ℝ (max n m)).eval (γ + 1) ≠ 0) :
    ∑ y ∈ range (N + 1),
        racahPolynomial n (-(N : ℝ) - 1) β γ δ y * racahPolynomial m (-(N : ℝ) - 1) β γ δ y *
          ((γ + δ + 1 + 2 * y) / (γ + δ + 1 + y)) *
          ((ascPochhammer ℝ y).eval (-(N : ℝ)) * (ascPochhammer ℝ y).eval (β + δ + 1) *
              (ascPochhammer ℝ y).eval (γ + 1) * (ascPochhammer ℝ y).eval (γ + δ + 2) /
            ((ascPochhammer ℝ y).eval (N + γ + δ + 2) * (ascPochhammer ℝ y).eval (γ - β + 1) *
              (ascPochhammer ℝ y).eval (δ + 1) * y.factorial)) = 0 := by
  wlog h : m ≤ n generalizing n m
  · rw [max_comm] at h₄ h₅
    rw [← this hm hn hnm.symm h₄ h₅ (le_of_not_ge h)]
    exact sum_congr rfl fun y _ ↦ by rw [mul_comm (racahPolynomial n _ _ _ _ _)]
  rw [max_eq_left h] at h₄ h₅
  rw [sum_racahPolynomial_mul_of_le hn h h₁ h₂ h₃ h₄ h₅, ite_eq_right hnm]

/-- **The norm of the Racah polynomials** in the case `α + 1 = -N`. This form needs only the
denominators of the weight and of `R_n`. The norm of DLMF 18.25.12, in
`TauCeti.sum_racahPolynomial_mul`, has the further denominator `(β - N + 1)₂ₙ`. -/
theorem sum_racahPolynomial_mul_self {N n : ℕ} (hn : n ≤ N) {β γ δ : ℝ}
    (h₁ : (ascPochhammer ℝ (2 * N + 1)).eval (γ + δ + 1) ≠ 0)
    (h₂ : (ascPochhammer ℝ N).eval (γ - β + 1) ≠ 0) (h₃ : (ascPochhammer ℝ N).eval (δ + 1) ≠ 0)
    (h₄ : (ascPochhammer ℝ n).eval (β + δ + 1) ≠ 0)
    (h₅ : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0) :
    ∑ y ∈ range (N + 1),
        racahPolynomial n (-(N : ℝ) - 1) β γ δ y * racahPolynomial n (-(N : ℝ) - 1) β γ δ y *
          ((γ + δ + 1 + 2 * y) / (γ + δ + 1 + y)) *
          ((ascPochhammer ℝ y).eval (-(N : ℝ)) * (ascPochhammer ℝ y).eval (β + δ + 1) *
              (ascPochhammer ℝ y).eval (γ + 1) * (ascPochhammer ℝ y).eval (γ + δ + 2) /
            ((ascPochhammer ℝ y).eval (N + γ + δ + 2) * (ascPochhammer ℝ y).eval (γ - β + 1) *
              (ascPochhammer ℝ y).eval (δ + 1) * y.factorial)) =
      (-1) ^ n * (ascPochhammer ℝ N).eval (γ + δ + 2) /
          ((ascPochhammer ℝ N).eval (γ - β + 1) * (ascPochhammer ℝ N).eval (δ + 1)) *
        ((ascPochhammer ℝ n).eval (n + β - N) * n.factorial *
          (ascPochhammer ℝ (N - n)).eval (-β - n)) *
        ((ascPochhammer ℝ n).eval (β - N - γ) * (ascPochhammer ℝ n).eval (-(N : ℝ) - δ) /
          ((ascPochhammer ℝ n).eval (-(N : ℝ)) * (ascPochhammer ℝ n).eval (β + δ + 1) *
            (ascPochhammer ℝ n).eval (γ + 1))) := by
  rw [sum_racahPolynomial_mul_of_le hn le_rfl h₁ h₂ h₃ h₄ h₅, ite_eq_left rfl]

/-- **Racah orthogonality** (DLMF 18.25.9, 18.25.11 and 18.25.12) in the case `α + 1 = -N`, for real
`β`, `γ`, `δ` for which no denominator vanishes. See `TauCeti.sum_racahPolynomial_mul_of_ne` and
`TauCeti.sum_racahPolynomial_mul_self` for the two cases without `h₆`. -/
theorem sum_racahPolynomial_mul {N n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) {β γ δ : ℝ}
    (h₁ : (ascPochhammer ℝ (2 * N + 1)).eval (γ + δ + 1) ≠ 0)
    (h₂ : (ascPochhammer ℝ N).eval (γ - β + 1) ≠ 0) (h₃ : (ascPochhammer ℝ N).eval (δ + 1) ≠ 0)
    (h₄ : (ascPochhammer ℝ (max n m)).eval (β + δ + 1) ≠ 0)
    (h₅ : (ascPochhammer ℝ (max n m)).eval (γ + 1) ≠ 0)
    (h₆ : (ascPochhammer ℝ (2 * n)).eval (β - N + 1) ≠ 0) :
    ∑ y ∈ range (N + 1),
        racahPolynomial n (-(N : ℝ) - 1) β γ δ y * racahPolynomial m (-(N : ℝ) - 1) β γ δ y *
          ((γ + δ + 1 + 2 * y) / (γ + δ + 1 + y)) *
          ((ascPochhammer ℝ y).eval (-(N : ℝ)) * (ascPochhammer ℝ y).eval (β + δ + 1) *
              (ascPochhammer ℝ y).eval (γ + 1) * (ascPochhammer ℝ y).eval (γ + δ + 2) /
            ((ascPochhammer ℝ y).eval (N + γ + δ + 2) * (ascPochhammer ℝ y).eval (γ - β + 1) *
              (ascPochhammer ℝ y).eval (δ + 1) * y.factorial)) =
      if n = m then
        (ascPochhammer ℝ N).eval (-β) * (ascPochhammer ℝ N).eval (γ + δ + 2) /
            ((ascPochhammer ℝ N).eval (γ - β + 1) * (ascPochhammer ℝ N).eval (δ + 1)) *
          ((ascPochhammer ℝ n).eval (n + β - N) * n.factorial /
            (ascPochhammer ℝ (2 * n)).eval (β - N + 1)) *
          ((ascPochhammer ℝ n).eval (β - N - γ) * (ascPochhammer ℝ n).eval (-(N : ℝ) - δ) *
              (ascPochhammer ℝ n).eval (β + 1) /
            ((ascPochhammer ℝ n).eval (-(N : ℝ)) * (ascPochhammer ℝ n).eval (β + δ + 1) *
              (ascPochhammer ℝ n).eval (γ + 1)))
      else 0 := by
  split_ifs with h
  swap
  · exact sum_racahPolynomial_mul_of_ne hn hm h h₁ h₂ h₃ h₄ h₅
  subst h
  rw [max_self] at h₄ h₅
  rw [sum_racahPolynomial_mul_self hn h₁ h₂ h₃ h₄ h₅]
  -- both `(-β - n)_n (-β)_N` and `(-β - n)_{N - n} (N - β - 2n)_{2n}` are `(-β - n)_{N + n}`
  have hsplit : (ascPochhammer ℝ n).eval (-β - n) * (ascPochhammer ℝ N).eval (-β) =
      (ascPochhammer ℝ (N - n)).eval (-β - n) * (ascPochhammer ℝ (2 * n)).eval (N - β - 2 * n) := by
    have h := ascPochhammer_add_eval (-β - n) n N
    rw [show n + N = N - n + 2 * n by omega, ascPochhammer_add_eval, sub_add_cancel,
      show -β - n + ((N - n : ℕ) : ℝ) = N - β - 2 * n by rw [Nat.cast_sub hn]; ring] at h
    exact h.symm
  have hn₁ := ascPochhammer_eval_neg_sub_add_one (β + 1) n
  have hn₂ := ascPochhammer_eval_neg_sub_add_one (β - N + 1) (2 * n)
  rw [show -(β + 1) - n + 1 = -β - n by ring] at hn₁
  rw [show -(β - N + 1) - ((2 * n : ℕ) : ℝ) + 1 = N - β - 2 * n by push_cast; ring,
    Even.neg_one_pow (even_two_mul n), one_mul] at hn₂
  rw [hn₁, hn₂] at hsplit
  rw [(eq_div_iff h₆).2 hsplit.symm]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> ring

end TauCeti
