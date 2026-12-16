/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hahn.Basic
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChuVandermonde
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz

/-!
# Orthogonality and reflection of the Hahn polynomials

For real `α`, `β` the Hahn polynomials `Q_n(x; α, β, N)`, `n ≤ N` (`TauCeti.hahn`), are orthogonal
for the weight

`w_x = (α + 1)ₓ (β + 1)_{N-x} / (x! (N - x)!)`

on the points `x = 0, …, N`, as long as the factors `(α + 1)ₙ` of their denominators do not vanish
(DLMF Table 18.19.1; Vilenkin–Klimyk, §8.5.1). The weight is positive when `α, β > -1`, and it has
constant sign when `α, β < -N`; no sign is assumed here. The reflection `x ↦ N - x` exchanges `α`
and `β`.

The proof is by finite sums. After multiplication by `(α + 1)ₙ`, the reflection is a
Chu–Vandermonde sum. It expands `Q_m` in the products `(x - N)ⱼ`, `j ≤ m`, while the definition
expands `Q_n` in the `(-x)ₖ`, `k ≤ n`. The weighted sum of `(-x)ₖ (x - N)ⱼ` is again a
Chu–Vandermonde sum, and the remaining sum over `k` is a Saalschütz sum, which vanishes for `j < n`.

## Main results

* `TauCeti.hahn_reflect`: `(α + 1)ₙ Q_n(x; α, β, N) = (-1)ⁿ (β + 1)ₙ Q_n(N - x; β, α, N)`.
* `TauCeti.sum_hahn_mul_hahn_of_ne`: orthogonality for different degrees.
* `TauCeti.sum_hahn_mul_hahn_self`: the norm, without a division by `2n + α + β + 1`.
* `TauCeti.sum_hahn_mul_hahn`: both, with the norm of DLMF Table 18.19.1 multiplied by
  `2n + α + β + 1`.

## References

* NIST *Digital Library of Mathematical Functions*, Table 18.19.1 and 18.20.5,
  <https://dlmf.nist.gov/18.19>.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.5.1, (4)–(7), p. 547, and (9), p. 548.

The statements of `TauCeti.hahn_reflect` and, for `α, β > -1`, of `TauCeti.sum_hahn_mul_hahn` are
adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/ClebschGordan/Polynomials.lean`, where they are deduced from the hypergeometric theory of
`lean-DLMF`; the proofs here are different.
-/

public section

noncomputable section

open Finset Polynomial

namespace TauCeti

/-- The Hahn polynomial multiplied by `(α + 1)ₙ`, with the factors `(α + 1)ₖ` of the denominators
cancelled, so that it is a polynomial in `α` and `β`. -/
private def hahnCleared (N n : ℕ) (α β x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (-1) ^ k * n.choose k * (ascPochhammer ℝ k).eval (n + α + β + 1) *
    (ascPochhammer ℝ (n - k)).eval (α + 1 + k) *
    ((ascPochhammer ℝ k).eval (-x) / (ascPochhammer ℝ k).eval (-(N : ℝ)))

/-- `TauCeti.hahnCleared` is `(α + 1)ₙ Q_n(x; α, β, N)`. -/
private theorem ascPochhammer_eval_mul_hahn (N : ℕ) {n : ℕ} {α : ℝ}
    (hα : (ascPochhammer ℝ n).eval (α + 1) ≠ 0) (β x : ℝ) :
    (ascPochhammer ℝ n).eval (α + 1) * hahn N n α β x = hahnCleared N n α β x := by
  rw [hahn_eq_sum, hahnCleared, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hadd := ascPochhammer_add_eval (α + 1) k (n - k)
  rw [Nat.add_sub_cancel' hkn] at hadd
  have hαk := ascPochhammer_eval_ne_zero_of_le hkn hα
  rw [hadd, ascPochhammer_eval_neg_natCast n k]
  -- the default discharger is slow on the values of `ascPochhammer`
  field_simp (disch := first | assumption | positivity)

/-- The expansion of `(-x)ₖ / (-N)ₖ` in the basis `(x - N)ⱼ / (-N)ⱼ`, by Chu–Vandermonde. -/
private theorem ascPochhammer_eval_neg_div {N k : ℕ} (hk : k ≤ N) (x : ℝ) :
    (ascPochhammer ℝ k).eval (-x) / (ascPochhammer ℝ k).eval (-(N : ℝ)) =
      ∑ j ∈ range (k + 1), (-1) ^ j * k.choose j *
        ((ascPochhammer ℝ j).eval (x - N) / (ascPochhammer ℝ j).eval (-(N : ℝ))) := by
  rw [div_eq_iff (ascPochhammer_eval_neg_natCast_ne_zero hk),
    show -x = -(N : ℝ) - (x - N) by ring, ← sum_neg_one_pow_mul_choose_ascPochhammer, sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hadd := ascPochhammer_add_eval (-(N : ℝ)) j (k - j)
  rw [Nat.add_sub_cancel' hjk] at hadd
  have hj0 := ascPochhammer_eval_neg_natCast_ne_zero (R := ℝ) (hjk.trans hk)
  rw [hadd]
  field_simp

/-- The sum over `k` that arises when the expansion `ascPochhammer_eval_neg_div` is inserted into
`TauCeti.hahnCleared`, by Chu–Vandermonde. -/
private theorem sum_choose_mul_choose (n j : ℕ) (α β : ℝ) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k * k.choose j : ℝ) *
        (ascPochhammer ℝ k).eval (n + α + β + 1) * (ascPochhammer ℝ (n - k)).eval (α + 1 + k) =
      (-1) ^ n * n.choose j * (ascPochhammer ℝ j).eval (n + α + β + 1) *
        (ascPochhammer ℝ (n - j)).eval (β + 1 + j) := by
  rcases lt_or_ge n j with hj | hj
  · rw [Nat.choose_eq_zero_of_lt hj, sum_eq_zero fun k hk ↦ by
      simp [Nat.choose_eq_zero_of_lt ((Nat.lt_succ_iff.1 (mem_range.1 hk)).trans_lt hj)]]
    simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h0 : ∑ k ∈ range j, (-1 : ℝ) ^ k * ((j + m).choose k * k.choose j : ℝ) *
        (ascPochhammer ℝ k).eval (((j + m : ℕ) : ℝ) + α + β + 1) *
        (ascPochhammer ℝ (j + m - k)).eval (α + 1 + k) = 0 :=
    sum_eq_zero fun k hk ↦ by simp [Nat.choose_eq_zero_of_lt (mem_range.1 hk)]
  rw [show j + m + 1 = j + (m + 1) by ring, sum_range_add, h0, zero_add, Nat.add_sub_cancel_left]
  have hV := sum_neg_one_pow_mul_choose_ascPochhammer m
    (((j + m : ℕ) : ℝ) + α + β + 1 + j) (α + 1 + j)
  have hr := ascPochhammer_eval_neg_sub_add_one (β + 1 + j) m
  rw [show α + 1 + (j : ℝ) - (((j + m : ℕ) : ℝ) + α + β + 1 + j) = -(β + 1 + j) - m + 1 by
    push_cast; ring, hr] at hV
  calc _ = (-1) ^ j * (j + m).choose j *
        (ascPochhammer ℝ j).eval (((j + m : ℕ) : ℝ) + α + β + 1) *
          ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * m.choose i *
            (ascPochhammer ℝ i).eval (((j + m : ℕ) : ℝ) + α + β + 1 + j) *
            (ascPochhammer ℝ (m - i)).eval (α + 1 + j + i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        have hc : ((j + m).choose (j + i) : ℝ) * (j + i).choose j =
            (j + m).choose j * m.choose i := by
          have := Nat.choose_mul (n := j + m) (k := j + i) (s := j) (by omega)
          rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
          exact_mod_cast this
        rw [hc, ascPochhammer_add_eval, Nat.add_sub_add_left, pow_add, Nat.cast_add j i,
          ← add_assoc (α + 1)]
        ring
    _ = _ := by rw [hV, pow_add]; ring

/-- The reflection `x ↦ N - x`, `α ↔ β` of the cleared Hahn polynomial. -/
private theorem hahnCleared_reflect {N n : ℕ} (hn : n ≤ N) (α β x : ℝ) :
    hahnCleared N n α β x = (-1) ^ n * hahnCleared N n β α (N - x) := by
  have hL (k) (hk : k ∈ range (n + 1)) : (ascPochhammer ℝ k).eval (-x) /
      (ascPochhammer ℝ k).eval (-(N : ℝ)) = ∑ j ∈ range (n + 1), (-1) ^ j * k.choose j *
        ((ascPochhammer ℝ j).eval (x - N) / (ascPochhammer ℝ j).eval (-(N : ℝ))) := by
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [ascPochhammer_eval_neg_div (hkn.trans hn)]
    exact sum_subset (range_subset_range.2 (by omega)) fun j _ hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]; simp
  rw [hahnCleared, hahnCleared, sum_congr rfl fun k hk ↦ by rw [hL k hk, mul_sum], sum_comm,
    mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have h := sum_choose_mul_choose n j α β
  rw [neg_sub, show (n : ℝ) + β + α + 1 = n + α + β + 1 by ring]
  calc _ = (-1) ^ j * ((ascPochhammer ℝ j).eval (x - N) / (ascPochhammer ℝ j).eval (-(N : ℝ))) *
        ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k * k.choose j : ℝ) *
        (ascPochhammer ℝ k).eval (n + α + β + 1) * (ascPochhammer ℝ (n - k)).eval (α + 1 + k) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ ↦ by ring
    _ = _ := by rw [h]; ring

/-- The weight `(a)ₓ (b)_{N-x} / (x! (N - x)!)` on `{0, …, N}`, for `a = α + 1` and `b = β + 1`. -/
private def hahnWeight (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  (ascPochhammer ℝ x).eval a * (ascPochhammer ℝ (N - x)).eval b / (x.factorial * (N - x).factorial)

/-- The factor `(-x)ₖ` vanishes at the points `x < k`. -/
private theorem ascPochhammer_eval_neg_natCast_of_lt {x k : ℕ} (hx : x < k) :
    (ascPochhammer ℝ k).eval (-(x : ℝ)) = 0 := by
  rw [ascPochhammer_eval_neg_natCast, Nat.choose_eq_zero_of_lt hx]
  simp

/-- The moment of `(-x)ₖ (x - N)ⱼ` for the Hahn weight, when `N = k + M + j`: the sum runs over
`k ≤ x ≤ k + M` and is a Chu–Vandermonde sum. -/
private theorem sum_hahnWeight_mul (a b : ℝ) (k M j : ℕ) :
    ∑ x ∈ range (k + M + j + 1), hahnWeight (k + M + j) a b x *
        ((ascPochhammer ℝ k).eval (-(x : ℝ)) *
          (ascPochhammer ℝ j).eval (x - ((k + M + j : ℕ) : ℝ))) =
      (-1) ^ (k + j) * (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ j).eval b *
        (ascPochhammer ℝ M).eval (a + b + k + j) / M.factorial := by
  rw [show k + M + j + 1 = k + (M + 1 + j) by ring, sum_range_add,
    sum_eq_zero fun x hx ↦ by rw [ascPochhammer_eval_neg_natCast_of_lt (mem_range.1 hx)]; ring,
    zero_add, sum_range_add _ (M + 1)]
  have hhigh : ∑ x ∈ range j, hahnWeight (k + M + j) a b (k + (M + 1 + x)) *
        ((ascPochhammer ℝ k).eval (-((k + (M + 1 + x) : ℕ) : ℝ)) *
          (ascPochhammer ℝ j).eval (((k + (M + 1 + x) : ℕ) : ℝ) - ((k + M + j : ℕ) : ℝ))) = 0 := by
    refine sum_eq_zero fun x hx ↦ ?_
    have hx := mem_range.1 hx
    rw [show ((k + (M + 1 + x) : ℕ) : ℝ) - ((k + M + j : ℕ) : ℝ) = -((j - 1 - x : ℕ) : ℝ) by
      rw [← neg_sub, ← Nat.cast_sub (by omega)]; congr 2; omega,
      ascPochhammer_eval_neg_natCast_of_lt (k := j) (by omega), mul_zero, mul_zero]
  rw [hhigh, add_zero, show a + b + k + j = (a + k) + (b + j) by ring,
    ← sum_choose_mul_ascPochhammer_eval M (Commute.all _ _), mul_sum, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hi)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [hahnWeight, show k + (i + l) + j - (k + i) = j + l by omega, Nat.add_sub_cancel_left,
    show ((k + i : ℕ) : ℝ) - ((k + (i + l) + j : ℕ) : ℝ) = -((j + l : ℕ) : ℝ) by push_cast; ring,
    ascPochhammer_eval_neg_natCast, ascPochhammer_eval_neg_natCast, ascPochhammer_add_eval,
    ascPochhammer_add_eval, Nat.choose_symm_add, Nat.choose_symm_add, Nat.choose_symm_add,
    ← Nat.add_choose_mul_factorial_mul_factorial i l,
    ← Nat.add_choose_mul_factorial_mul_factorial k i,
    ← Nat.add_choose_mul_factorial_mul_factorial j l]
  have h1 := Nat.choose_pos (Nat.le_add_left i k)
  have h2 := Nat.choose_pos (Nat.le_add_left l j)
  have h3 := Nat.choose_pos (Nat.le_add_left l i)
  push_cast
  field_simp
  ring

/-- The sum over `k` in the pairing of `Q_n` with `(x - N)ⱼ`, `j ≤ n`, a Saalschütz sum: it vanishes
unless `j = n`. -/
private theorem sum_choose_mul_saalschutz {N n j : ℕ} (hn : n ≤ N) (hj : j ≤ n) (u : ℝ) :
    ∑ k ∈ range (N - j + 1), (-1) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ k).eval u *
        ((N - k).factorial / (N - j - k).factorial * (ascPochhammer ℝ (N - j - k)).eval
          (u - n + 1 + j + k)) =
      if j = n then (n.factorial : ℝ) * (ascPochhammer ℝ (N - n)).eval (u + n + 1) else 0 := by
  have hS := sum_neg_one_pow_mul_choose_ascPochhammer_saalschutz (R := ℝ) (N - j)
    (r := u) (s := -(n : ℝ)) (d := -(N : ℝ)) (e := u - n + 1 + j)
    (by rw [Nat.cast_sub (hj.trans hn)]; ring)
  have hjN := hj.trans hn
  have hterm (k) (hk : k ∈ range (N - j + 1)) : (-1) ^ k * (n.choose k : ℝ) *
      (ascPochhammer ℝ k).eval u * ((N - k).factorial / (N - j - k).factorial *
        (ascPochhammer ℝ (N - j - k)).eval (u - n + 1 + j + k)) =
      (-1) ^ (N - j) * (j.factorial / (N - j).factorial) * ((-1) ^ k * ((N - j).choose k : ℝ) *
        (ascPochhammer ℝ k).eval u * (ascPochhammer ℝ k).eval (-(n : ℝ)) *
        (ascPochhammer ℝ (N - j - k)).eval (-(N : ℝ) + k) *
        (ascPochhammer ℝ (N - j - k)).eval (u - n + 1 + j + k)) := by
    have hk : k ≤ N - j := Nat.lt_succ_iff.1 (mem_range.1 hk)
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
    have hNk : N - k = l + j := by omega
    have hC : ((l + j).factorial : ℝ) = (l + j).choose l * l.factorial * j.factorial := by
      exact_mod_cast (Nat.choose_symm_add ▸ Nat.add_choose_mul_factorial_mul_factorial l j).symm
    have hC' : ((k + l).factorial : ℝ) = (k + l).choose k * k.factorial * l.factorial := by
      exact_mod_cast (Nat.choose_symm_add ▸ Nat.add_choose_mul_factorial_mul_factorial k l).symm
    have hsign : (-1 : ℝ) ^ (k + l) * ((-1) ^ k * (-1) ^ l) = 1 := by
      rw [← pow_add, ← mul_pow]; simp
    have h1 : ((k + l).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right k l)).ne'
    rw [hl, Nat.add_sub_cancel_left, show -(N : ℝ) + k = -((N - k : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; ring, hNk, ascPochhammer_eval_neg_natCast,
      ascPochhammer_eval_neg_natCast, hC, hC']
    field_simp (disch := first | assumption | positivity)
    linear_combination (-(n.choose k : ℝ) * (l + j).choose l * (ascPochhammer ℝ k).eval u *
      (ascPochhammer ℝ l).eval (u - n + 1 + j + k)) * hsign
  rw [sum_congr rfl hterm, ← mul_sum, hS, show -(N : ℝ) - -(n : ℝ) = -((N - n : ℕ) : ℝ) by
    rw [Nat.cast_sub hn]; ring, ascPochhammer_eval_neg_natCast]
  split_ifs with h
  · subst h
    have hr := ascPochhammer_eval_neg_sub_add_one (u + j + 1) (N - j)
    rw [show -(u + j + 1) - ((N - j : ℕ) : ℝ) + 1 = -(N : ℝ) - u by
      rw [Nat.cast_sub hn]; ring] at hr
    rw [hr, Nat.choose_self]
    rcases neg_one_pow_eq_or ℝ (N - j) with h₁ | h₁ <;> rw [h₁] <;> field_simp <;> ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The moment of `(-x)ₖ (x - N)ⱼ` vanishes when `N < k + j`: one factor is zero at every `x`. -/
private theorem sum_hahnWeight_mul_of_lt (a b : ℝ) {N k j : ℕ} (h : N < k + j) :
    ∑ x ∈ range (N + 1), hahnWeight N a b x *
        ((ascPochhammer ℝ k).eval (-(x : ℝ)) * (ascPochhammer ℝ j).eval (x - (N : ℝ))) = 0 := by
  refine sum_eq_zero fun x hx ↦ ?_
  have hx : x ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hx)
  rcases lt_or_ge x k with hk | hk
  · rw [ascPochhammer_eval_neg_natCast_of_lt hk, zero_mul, mul_zero]
  · rw [show (x : ℝ) - N = -((N - x : ℕ) : ℝ) by rw [Nat.cast_sub hx]; ring,
      ascPochhammer_eval_neg_natCast_of_lt (by omega : N - x < j), mul_zero, mul_zero]

/-- The contribution of the term `k` of `TauCeti.hahnCleared` to its pairing with `(x - N)ⱼ`. -/
private theorem sum_hahnWeight_mul_term {N n j : ℕ} (hn : n ≤ N) (hj : j ≤ n) (k : ℕ)
    (α β : ℝ) :
    ∑ x ∈ range (N + 1), hahnWeight N (α + 1) (β + 1) x *
        ((-1) ^ k * n.choose k * (ascPochhammer ℝ k).eval (n + α + β + 1) *
          (ascPochhammer ℝ (n - k)).eval (α + 1 + k) *
          ((ascPochhammer ℝ k).eval (-(x : ℝ)) / (ascPochhammer ℝ k).eval (-(N : ℝ)))) *
          (ascPochhammer ℝ j).eval (x - (N : ℝ)) =
      (-1) ^ j * (ascPochhammer ℝ n).eval (α + 1) * (ascPochhammer ℝ j).eval (β + 1) /
        N.factorial * if k ≤ N - j then ((-1) ^ k * (n.choose k : ℝ) *
          (ascPochhammer ℝ k).eval (n + α + β + 1) * ((N - k).factorial / (N - j - k).factorial *
          (ascPochhammer ℝ (N - j - k)).eval (n + α + β + 1 - n + 1 + j + k))) else 0 := by
  rcases lt_or_ge n k with hkn | hkn
  · simp [Nat.choose_eq_zero_of_lt hkn]
  have hjN := hj.trans hn
  calc _ = (-1) ^ k * n.choose k * (ascPochhammer ℝ k).eval (n + α + β + 1) *
        (ascPochhammer ℝ (n - k)).eval (α + 1 + k) / (ascPochhammer ℝ k).eval (-(N : ℝ)) *
        ∑ x ∈ range (N + 1), hahnWeight N (α + 1) (β + 1) x *
          ((ascPochhammer ℝ k).eval (-(x : ℝ)) * (ascPochhammer ℝ j).eval (x - (N : ℝ))) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ ↦ by ring
    _ = _ := by
      split_ifs with h
      · obtain ⟨M, hM⟩ : ∃ M, N = k + M + j := ⟨N - j - k, by omega⟩
        have hadd := ascPochhammer_add_eval (α + 1) k (n - k)
        rw [Nat.add_sub_cancel' hkn] at hadd
        have hmom := sum_hahnWeight_mul (α + 1) (β + 1) k M j
        have hC : (N.factorial : ℝ) = N.choose k * k.factorial * (N - k).factorial := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ N)).symm
        have h1 : (N.choose k : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : k ≤ N)).ne'
        rw [← hM] at hmom
        rw [hmom, hadd, show N - j - k = M by omega, ascPochhammer_eval_neg_natCast, hC,
          show (n : ℝ) + α + β + 1 - n + 1 + j + k = α + 1 + (β + 1) + k + j by ring, pow_add]
        field_simp (disch := first | assumption | positivity)
      · rw [sum_hahnWeight_mul_of_lt _ _ (by omega), mul_zero, mul_zero]

/-- The pairing of the cleared Hahn polynomial of degree `n` with `(x - N)ⱼ` vanishes for `j < n`,
and is explicit for `j = n`. -/
private theorem sum_hahnWeight_mul_hahnCleared {N n j : ℕ} (hn : n ≤ N) (hj : j ≤ n) (α β : ℝ) :
    ∑ x ∈ range (N + 1), hahnWeight N (α + 1) (β + 1) x *
        hahnCleared N n α β x * (ascPochhammer ℝ j).eval (x - (N : ℝ)) =
      if j = n then (-1) ^ n * (ascPochhammer ℝ n).eval (α + 1) * (ascPochhammer ℝ n).eval (β + 1) *
        (n.factorial / N.factorial) * (ascPochhammer ℝ (N - n)).eval (2 * n + α + β + 2)
      else 0 := by
  have hset : ∑ k ∈ range (n + 1) with k ≤ N - j, ((-1) ^ k * (n.choose k : ℝ) *
          (ascPochhammer ℝ k).eval (n + α + β + 1) * ((N - k).factorial / (N - j - k).factorial *
          (ascPochhammer ℝ (N - j - k)).eval (n + α + β + 1 - n + 1 + j + k))) = _ :=
    (sum_subset (s₂ := range (N - j + 1)) (fun k hk ↦ by
      rw [mem_filter] at hk; rw [mem_range]; omega) fun k hk hk' ↦ by
        rw [Nat.choose_eq_zero_of_lt]
        · simp
        · simp only [mem_filter, mem_range] at hk hk'; omega).trans
      (sum_choose_mul_saalschutz hn hj _)
  simp only [hahnCleared, mul_sum, sum_mul]
  rw [sum_comm, sum_congr rfl fun k _ ↦ sum_hahnWeight_mul_term hn hj k α β, ← mul_sum,
    ← sum_filter, hset]
  split_ifs with h
  · subst h
    rw [show (j : ℝ) + α + β + 1 + j + 1 = 2 * j + α + β + 2 by ring]
    ring
  · rw [mul_zero]

/-- Orthogonality of the cleared Hahn polynomials of degrees `m ≤ n`: by the reflection, the one of
degree `m` is a combination of the `(x - N)ⱼ` with `j ≤ m`. -/
private theorem sum_hahnWeight_mul_hahnCleared_mul_hahnCleared {N n m : ℕ} (hn : n ≤ N)
    (hm : m ≤ n) (α β : ℝ) :
    ∑ x ∈ range (N + 1), hahnWeight N (α + 1) (β + 1) x *
        hahnCleared N n α β x * hahnCleared N m α β x =
      if n = m then (-1) ^ n * (ascPochhammer ℝ n).eval (α + 1) * (ascPochhammer ℝ n).eval (β + 1) *
        (ascPochhammer ℝ n).eval (n + α + β + 1) *
        (ascPochhammer ℝ (N - n)).eval (2 * n + α + β + 2) * n.factorial /
          ((ascPochhammer ℝ n).eval (-(N : ℝ)) * N.factorial)
      else 0 := by
  have hterm (j) (hj : j ∈ range (m + 1)) : ∑ x ∈ range (N + 1),
      hahnWeight N (α + 1) (β + 1) x * hahnCleared N n α β x *
        ((-1) ^ j * m.choose j * (ascPochhammer ℝ j).eval (m + β + α + 1) *
          (ascPochhammer ℝ (m - j)).eval (β + 1 + j) *
          ((ascPochhammer ℝ j).eval (-(N - x : ℝ)) / (ascPochhammer ℝ j).eval (-(N : ℝ)))) =
      (-1) ^ j * m.choose j * (ascPochhammer ℝ j).eval (m + β + α + 1) *
        (ascPochhammer ℝ (m - j)).eval (β + 1 + j) / (ascPochhammer ℝ j).eval (-(N : ℝ)) *
        if j = n then (-1) ^ n * (ascPochhammer ℝ n).eval (α + 1) *
          (ascPochhammer ℝ n).eval (β + 1) * (n.factorial / N.factorial) *
          (ascPochhammer ℝ (N - n)).eval (2 * n + α + β + 2) else 0 := by
    rw [← sum_hahnWeight_mul_hahnCleared hn ((Nat.lt_succ_iff.1 (mem_range.1 hj)).trans hm) α β,
      mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [neg_sub]; ring
  calc _ = (-1) ^ m * ∑ j ∈ range (m + 1), ∑ x ∈ range (N + 1),
      hahnWeight N (α + 1) (β + 1) x * hahnCleared N n α β x *
        ((-1) ^ j * m.choose j * (ascPochhammer ℝ j).eval (m + β + α + 1) *
          (ascPochhammer ℝ (m - j)).eval (β + 1 + j) *
          ((ascPochhammer ℝ j).eval (-(N - x : ℝ)) / (ascPochhammer ℝ j).eval (-(N : ℝ)))) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [hahnCleared_reflect (hm.trans hn) α β, hahnCleared.eq_def N m β α, ← mul_sum]
        ring
    _ = _ := by
        rw [sum_congr rfl hterm]
        split_ifs with h
        · subst h
          rw [sum_eq_single n (fun j _ hj ↦ by rw [ite_eq_right hj, mul_zero]) (by simp),
            ite_eq_left rfl,
            show (n : ℝ) + β + α + 1 = n + α + β + 1 by ring, Nat.sub_self, ascPochhammer_zero,
            eval_one, Nat.choose_self]
          rcases neg_one_pow_eq_or ℝ n with h₁ | h₁ <;> rw [h₁] <;> ring
        · rw [sum_eq_zero fun j hj ↦ ?_, mul_zero]
          rw [ite_eq_right (by have := mem_range.1 hj; omega), mul_zero]

/-- **The reflection `x ↦ N - x` of the Hahn polynomials** (Vilenkin–Klimyk, §8.5.1 (9)):
`(α + 1)ₙ Q_n(x; α, β, N) = (-1)ⁿ (β + 1)ₙ Q_n(N - x; β, α, N)`, for every real `x`. -/
theorem hahn_reflect {N n : ℕ} (hn : n ≤ N) {α β : ℝ}
    (hα : (ascPochhammer ℝ n).eval (α + 1) ≠ 0) (hβ : (ascPochhammer ℝ n).eval (β + 1) ≠ 0)
    (x : ℝ) :
    (ascPochhammer ℝ n).eval (α + 1) * hahn N n α β x =
      (-1) ^ n * (ascPochhammer ℝ n).eval (β + 1) * hahn N n β α (N - x) := by
  rw [ascPochhammer_eval_mul_hahn N hα, mul_assoc, ascPochhammer_eval_mul_hahn N hβ,
    hahnCleared_reflect hn]

/-- **Orthogonality of the Hahn polynomials** of different degrees `n, m ≤ N` for the weight
`(α + 1)ₓ (β + 1)_{N-x} / (x! (N - x)!)` on `{0, …, N}`. The weight need not be positive. -/
theorem sum_hahn_mul_hahn_of_ne {N n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) (hnm : n ≠ m) {α : ℝ}
    (hα : (ascPochhammer ℝ n).eval (α + 1) ≠ 0) (hα' : (ascPochhammer ℝ m).eval (α + 1) ≠ 0)
    (β : ℝ) :
    ∑ x ∈ range (N + 1),
        (ascPochhammer ℝ x).eval (α + 1) * (ascPochhammer ℝ (N - x)).eval (β + 1) /
          (x.factorial * (N - x).factorial) * hahn N n α β x * hahn N m α β x = 0 := by
  wlog h : m ≤ n generalizing n m
  · rw [← this hm hn hnm.symm hα' hα (le_of_not_ge h)]
    exact sum_congr rfl fun x _ ↦ mul_right_comm _ _ _
  have key := sum_hahnWeight_mul_hahnCleared_mul_hahnCleared hn h α β
  rw [ite_eq_right hnm] at key
  simp only [hahnWeight, ← ascPochhammer_eval_mul_hahn N hα,
    ← ascPochhammer_eval_mul_hahn N hα'] at key
  refine (mul_eq_zero.1 (?_ : (ascPochhammer ℝ n).eval (α + 1) * (ascPochhammer ℝ m).eval (α + 1) *
    _ = 0)).resolve_left (mul_ne_zero hα hα')
  rw [← key, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

/-- **The norm of the Hahn polynomials.** The sum of `Q_n(x; α, β, N)²` for the weight
`(α + 1)ₓ (β + 1)_{N-x} / (x! (N - x)!)` on `{0, …, N}` is
`(-1)ⁿ (n + α + β + 1)ₙ (2n + α + β + 2)_{N-n} (β + 1)ₙ n! / ((α + 1)ₙ (-N)ₙ N!)`. This form has no
exception at `2n + α + β + 1 = 0`. -/
theorem sum_hahn_mul_hahn_self {N n : ℕ} (hn : n ≤ N) {α : ℝ}
    (hα : (ascPochhammer ℝ n).eval (α + 1) ≠ 0) (β : ℝ) :
    ∑ x ∈ range (N + 1),
        (ascPochhammer ℝ x).eval (α + 1) * (ascPochhammer ℝ (N - x)).eval (β + 1) /
          (x.factorial * (N - x).factorial) * hahn N n α β x * hahn N n α β x =
      (-1) ^ n * (ascPochhammer ℝ n).eval (n + α + β + 1) *
        (ascPochhammer ℝ (N - n)).eval (2 * n + α + β + 2) * (ascPochhammer ℝ n).eval (β + 1) *
        n.factorial /
          ((ascPochhammer ℝ n).eval (α + 1) * (ascPochhammer ℝ n).eval (-(N : ℝ)) *
            N.factorial) := by
  have key := sum_hahnWeight_mul_hahnCleared_mul_hahnCleared hn le_rfl α β
  rw [ite_eq_left rfl] at key
  simp only [hahnWeight, ← ascPochhammer_eval_mul_hahn N hα] at key
  refine mul_left_cancel₀ (mul_ne_zero hα hα) ?_
  have hN := ascPochhammer_eval_neg_natCast_ne_zero (R := ℝ) hn
  calc _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ ↦ by ring
    _ = _ := key
    _ = _ := by field_simp

/-- **Orthogonality of the Hahn polynomials** (DLMF Table 18.19.1; Vilenkin–Klimyk, §8.5.1
(6)–(7)), multiplied through by `2n + α + β + 1`: for real `α`, `β` with `(α + 1)ₙ ≠ 0` and
`(α + 1)ₘ ≠ 0`, and the weight `(α + 1)ₓ (β + 1)_{N-x} / (x! (N - x)!)` on `{0, …, N}`. For
`2n + α + β + 1 = 0` both sides are `0` and `TauCeti.sum_hahn_mul_hahn_self` gives the norm. -/
theorem sum_hahn_mul_hahn {N n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) {α β : ℝ}
    (hα : (ascPochhammer ℝ n).eval (α + 1) ≠ 0) (hα' : (ascPochhammer ℝ m).eval (α + 1) ≠ 0) :
    (2 * n + α + β + 1) * ∑ x ∈ Finset.range (N + 1),
        (ascPochhammer ℝ x).eval (α + 1) * (ascPochhammer ℝ (N - x)).eval (β + 1) /
          (x.factorial * (N - x).factorial) * hahn N n α β x * hahn N m α β x =
      if n = m then
        (-1) ^ n * (ascPochhammer ℝ (N + 1)).eval (n + α + β + 1) *
            (ascPochhammer ℝ n).eval (β + 1) * n.factorial /
          ((ascPochhammer ℝ n).eval (α + 1) * (ascPochhammer ℝ n).eval (-(N : ℝ)) * N.factorial)
      else 0 := by
  split_ifs with h
  · subst h
    have hsplit : (ascPochhammer ℝ (N + 1)).eval (n + α + β + 1) =
        (ascPochhammer ℝ n).eval (n + α + β + 1) * ((2 * n + α + β + 1) *
          (ascPochhammer ℝ (N - n)).eval (2 * n + α + β + 2)) := by
      rw [show N + 1 = n + (1 + (N - n)) by omega, ascPochhammer_add_eval, ascPochhammer_add_eval]
      simp only [ascPochhammer_one, eval_X, Nat.cast_one]
      ring_nf
    rw [sum_hahn_mul_hahn_self hn hα, hsplit]
    ring
  · rw [sum_hahn_mul_hahn_of_ne hn hm h hα hα', mul_zero]

end TauCeti
