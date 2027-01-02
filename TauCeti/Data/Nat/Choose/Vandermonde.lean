/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Algebra.Ring.Parity

/-!
# Vandermonde's identity for finitely many groups

Choosing `n` objects from a disjoint union of groups of sizes `K i`, for `i ∈ s`, amounts to
choosing `k i` objects from each group, for some function `k` whose values sum to `n`.  Counting
both ways gives the multivariate Vandermonde identity

```text
  ∑ k ∈ s.piAntidiag n, ∏ i ∈ s, choose (K i) (k i) = choose (∑ i ∈ s, K i) n.
```

Restricting to the choices with a prescribed number `m` of objects from one group `i` leaves
`choose (K i) m` choices there, times the Vandermonde count for the remaining groups. These
identities normalize the multivariate hypergeometric distribution and compute its coordinate
marginals.  Grouping the categories along a map `f` and prescribing the number of objects drawn
from each group gives a product of Vandermonde counts, one for each group; this is the
aggregation property of the multivariate hypergeometric distribution.

Ordering the `n` chosen objects multiplies both sides by `n!`: the multinomial coefficients times
the falling factorials `(K i).descFactorial (k i)` sum to the falling factorial
`(∑ i ∈ s, K i).descFactorial n`.

## Main results

* `Finset.sum_piAntidiag_prod_choose`: the multivariate Vandermonde identity, generalizing
  Mathlib's `Nat.add_choose_eq`.
* `Finset.sum_piAntidiag_multinomial_mul_prod_descFactorial`: its falling-factorial form,
  `∑ k ∈ s.piAntidiag n, multinomial s k * ∏ i ∈ s, (K i)_(k i) = (∑ i ∈ s, K i)_n`.
* `Finset.sum_filter_piAntidiag_prod_choose`: the same count with one coordinate prescribed.
* `Finset.sum_filter_piAntidiag_prod_choose_fiberwise`: the same count with the totals over the
  fibres of a map prescribed.
* `Finset.sum_filter_antidiagonal_choose`: Vandermonde's identity summed over pairs in
  `antidiagonal m ×ˢ antidiagonal n` with fixed coordinatewise sum `(a, b)`, where
  `a + b = m + n`.
* `Nat.sum_range_choose_mul_choose_add`: Vandermonde's identity as a sum over the column index,
  `∑ₖ C(m, k) C(n, k + r) = C(m + n, m + r)`.
* `Nat.choose_mul_choose_le_add_choose`,
  `Nat.choose_mul_choose_add_choose_mul_choose_le_add_choose`: one term, and two distinct terms,
  of Vandermonde's identity bound `C(m + n, i + j)` from below.
* `Nat.sum_range_neg_one_pow_mul_choose_mul_choose`: the alternating convolution
  `∑_j (-1)ʲ C(n, j) C(k + m - j, k) = C(k + m - n, m)` for `n ≤ k + m`, in any ring.
* `Nat.sum_range_neg_one_pow_mul_choose_mul_add_choose_add`: the same convolution read in the
  other direction, `∑_j (-1)ʲ C(n, j) C(m + j, k + j) = (-1)ⁿ C(m, k + n)`, with no hypothesis.
* `Nat.sum_range_neg_one_pow_mul_choose_mul_choose_mul_choose`: the transformation
  `∑_j (-1)ʲ C(p, j) C(n, x - j) C(m, x + k - j)
    = (-1)ˣ ∑_j (-1)ʲ C(n, j) C(p + n - j, x - j) C(m + j, k + j)`
  of an alternating sum of three binomial coefficients. Up to factorial factors, the left side is
  Racah's sum for a Clebsch–Gordan coefficient of `SU(2)` and the sum on the right is a Hahn
  polynomial at `x`; the two differ by the sign `(-1)ˣ`.
* `Nat.sum_piAntidiag_fin_two_multinomial_sq`: for two parts,
  `multinomial(m₀, m₁) = C(m₀ + m₁, m₀)`, so Vandermonde's identity `∑ₖ C(n, k)² = C(2n, n)`
  says that the squares of the multinomial coefficients over the `m : Fin 2 → ℕ` with
  `m₀ + m₁ = n` add up to `centralBinom n`. Combined with `Nat.multinomial_univ_comp_fst`, it
  counts the closed paths of length `2n` in the plane `ℤ²` as `centralBinom n ^ 2`.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, (3.6.11), p. 45, for Racah's sum.
* [VK] N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §8.5.1.
-/

public section

namespace Finset

variable {ι : Type*} [DecidableEq ι]

/-- **Vandermonde's identity** for finitely many groups: the ways of choosing `n` objects from
groups of sizes `K i`, `i ∈ s`, sorted by how many come from each group. -/
theorem sum_piAntidiag_prod_choose (s : Finset ι) (K : ι → ℕ) (n : ℕ) :
    ∑ k ∈ s.piAntidiag n, ∏ i ∈ s, (K i).choose (k i) = (∑ i ∈ s, K i).choose n := by
  induction s using Finset.cons_induction generalizing n with
  | empty => cases n <;> simp
  | cons a s has ih =>
    rw [piAntidiag_cons, sum_disjiUnion, sum_cons, Nat.add_choose_eq]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_map, ← ih, mul_sum]
    refine sum_congr rfl fun g hg ↦ ?_
    have hga := eq_zero_of_notMem_of_mem_piAntidiag has hg
    rw [prod_cons]
    congr 1
    · simp [hga]
    · refine prod_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := ne_of_mem_of_not_mem hi has
      simp [hia]

/-- **Vandermonde's identity** for falling factorials: the ways of choosing an ordered list of
`n` objects from groups of sizes `K i`, `i ∈ s`, sorted by how many come from each group. This is
`n!` times `Finset.sum_piAntidiag_prod_choose`. -/
theorem sum_piAntidiag_multinomial_mul_prod_descFactorial (s : Finset ι) (K : ι → ℕ) (n : ℕ) :
    ∑ k ∈ s.piAntidiag n, Nat.multinomial s k * ∏ i ∈ s, (K i).descFactorial (k i) =
      (∑ i ∈ s, K i).descFactorial n := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← sum_piAntidiag_prod_choose, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose, prod_mul_distrib, ← mul_assoc,
    mul_comm (Nat.multinomial s k), Nat.multinomial_spec, (mem_piAntidiag.1 hk).1]

/-- The ways of choosing `n` objects from groups of sizes `K j`, `j ∈ s`, with exactly `m`
objects from the group `i ∈ s`: there are `choose (K i) m` choices in that group, times the
Vandermonde count for the other groups. -/
theorem sum_filter_piAntidiag_prod_choose {s : Finset ι} {i : ι} (hi : i ∈ s) (K : ι → ℕ)
    (n m : ℕ) :
    ∑ k ∈ s.piAntidiag n with k i = m, ∏ j ∈ s, (K j).choose (k j) =
      if m ≤ n then (K i).choose m * (∑ j ∈ s.erase i, K j).choose (n - m) else 0 := by
  have hi' : i ∉ s.erase i := notMem_erase i s
  have hs : (s.erase i).cons i hi' = s := by simp [hi]
  conv_lhs => rw [sum_filter, ← hs, piAntidiag_cons, sum_disjiUnion]
  simp only [sum_map, addRightEmbedding_apply, Pi.add_apply, ↓reduceIte]
  -- Only the summand with `i`-coordinate `m` survives; it factors by Vandermonde's identity.
  have hterm : ∀ p ∈ antidiagonal n, ∀ g ∈ (s.erase i).piAntidiag p.2,
      (if g i + p.1 = m then ∏ j ∈ (s.erase i).cons i hi',
          (K j).choose (g j + if j = i then p.1 else 0) else 0) =
        if p.1 = m then (K i).choose m * ∏ j ∈ s.erase i, (K j).choose (g j) else 0 := by
    intro p _ g hg
    have hgi := eq_zero_of_notMem_of_mem_piAntidiag hi' hg
    rw [hgi, zero_add]
    split_ifs with hp
    · rw [prod_cons]
      congr 1
      · simp [hgi, hp]
      · refine prod_congr rfl fun j hj ↦ ?_
        simp [(mem_erase.mp hj).1]
    · rfl
  rw [sum_congr rfl fun p hp ↦ sum_congr rfl (hterm p hp)]
  split_ifs with hmn
  · rw [sum_eq_single (m, n - m)]
    · simp [← mul_sum, sum_piAntidiag_prod_choose]
    · rintro ⟨a, b⟩ hab hne
      have ha : a ≠ m := fun ham ↦ hne (by
        rw [mem_antidiagonal] at hab
        ext <;> simp <;> omega)
      simp [ha]
    · intro h
      exact absurd (by simp [mem_antidiagonal, Nat.add_sub_of_le hmn]) h
  · refine sum_eq_zero fun p hp ↦ ?_
    have ha : p.1 ≠ m := by
      rw [mem_antidiagonal] at hp
      omega
    simp [ha]

/-- **Vandermonde's identity** grouped along a map `f : ι → κ`: the ways of choosing objects from
groups of sizes `K i` so that, for every `j`, exactly `m j` objects come from the groups in the
fibre of `f` over `j`.  Merging the groups of each fibre into one group of size
`∑ i with f i = j, K i` counts these choices as a product of binomial coefficients. -/
theorem sum_filter_piAntidiag_prod_choose_fiberwise {κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (f : ι → κ) (K : ι → ℕ) (m : κ → ℕ) :
    ∑ k ∈ (univ : Finset ι).piAntidiag (∑ j, m j) with ∀ j, ∑ i with f i = j, k i = m j,
        ∏ i, (K i).choose (k i) =
      ∏ j, (∑ i with f i = j, K i).choose (m j) := by
  rw [prod_congr rfl fun j _ ↦ (sum_piAntidiag_prod_choose _ K (m j)).symm, prod_univ_sum]
  -- A count vector is the same as a family of count vectors, one on each fibre of `f`.
  refine sum_nbij' (fun k j i ↦ if f i = j then k i else 0) (fun F i ↦ F (f i) i)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hk
    simp only [Fintype.mem_piFinset, mem_piAntidiag, mem_filter, mem_univ, true_and]
    refine fun j ↦ ⟨?_, fun i hi ↦ by_contra fun h ↦ hi (by simp [h])⟩
    rw [← hk.2 j]
    exact sum_congr rfl fun i hi ↦ by simp [(mem_filter.mp hi).2]
  · intro F hF
    simp only [Fintype.mem_piFinset, mem_piAntidiag, mem_filter, mem_univ, true_and] at hF
    have hfib : ∀ j, ∑ i with f i = j, F (f i) i = m j := fun j ↦ by
      rw [← (hF j).1]
      exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true]
    exact ⟨by rw [← sum_fiberwise univ f]; exact sum_congr rfl fun j _ ↦ hfib j, hfib⟩
  · intro k _
    simp
  · intro F hF
    simp only [Fintype.mem_piFinset, mem_piAntidiag, mem_filter, mem_univ, true_and] at hF
    funext j i
    split_ifs with h
    · simp [h]
    · exact (not_imp_comm.mp ((hF j).2 i) h).symm
  · intro k _
    rw [← prod_fiberwise univ f]
    exact prod_congr rfl fun j _ ↦ prod_congr rfl fun i hi ↦ by simp [(mem_filter.mp hi).2]

/-- **Vandermonde's identity** filtered by coordinatewise sums: for `a + b = m + n`, summing
`a.choose pq.1.1 * b.choose pq.1.2` over pairs `pq ∈ antidiagonal m ×ˢ antidiagonal n` whose
coordinatewise sums equal `(a, b)` gives `(m + n).choose m`. -/
theorem sum_filter_antidiagonal_choose (m n a b : ℕ) (hab : a + b = m + n) :
    ∑ pq ∈ (antidiagonal m ×ˢ antidiagonal n).filter
        (fun pq ↦ (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2) = (a, b)),
      a.choose pq.1.1 * b.choose pq.1.2 = (m + n).choose m := by
  rw [← hab, Nat.add_choose_eq a b m]
  refine Finset.sum_bij_ne_zero (fun pq _ _ ↦ pq.1) ?_ ?_ ?_ fun _ _ _ ↦ rfl
  · intro pq hpq _
    simp only [mem_filter, mem_product] at hpq
    exact hpq.1.1
  · rintro ⟨p₁, q₁⟩ hpq₁ _ ⟨p₂, q₂⟩ hpq₂ _ hEq
    dsimp at hEq
    subst hEq
    simp only [mem_filter, mem_product, mem_antidiagonal, Prod.mk.injEq] at hpq₁ hpq₂
    congr 1
    ext <;> omega
  · intro p hp hne
    have hle : p.1 ≤ a ∧ p.2 ≤ b := by
      simpa only [mul_ne_zero_iff, Nat.choose_ne_zero_iff] using hne
    rw [mem_antidiagonal] at hp
    refine ⟨(p, (a - p.1, b - p.2)), ?_, hne, rfl⟩
    simp only [mem_filter, mem_product, mem_antidiagonal, Prod.mk.injEq]
    exact ⟨⟨hp, by omega⟩, by omega, by omega⟩

end Finset

namespace Nat

/-- **Vandermonde's identity** for two rows of Pascal's triangle, the second one shifted by `r`:
`∑_{k ≤ m} C(m, k) C(n, k + r) = C(m + n, m + r)`. For `r = 0` it is the symmetric form
`∑_{k ≤ m} C(m, k) C(n, k) = C(m + n, m)`, which for `m = n` is `Nat.sum_range_choose_sq`. -/
theorem sum_range_choose_mul_choose_add (m n r : ℕ) :
    ∑ k ∈ Finset.range (m + 1), m.choose k * n.choose (k + r) = (m + n).choose (m + r) := by
  rw [add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.eventually_constant_sum (u := fun k ↦ m.choose k * n.choose (m + r - k)) (N := m + 1)
      (fun k hk ↦ by simp [choose_eq_zero_of_lt (succ_le_iff.1 hk)]) (by omega),
    ← Finset.sum_range_reflect fun k ↦ m.choose k * n.choose (m + r - k)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [show m + 1 - 1 - k = m - k by omega, choose_symm hk, show m + r - (m - k) = k + r by omega]

open Polynomial in
/-- The alternating convolution `∑_{j ≤ n} (-1)ʲ C(n, j) C(k + m - j, k) = C(k + m - n, m)` for
`n ≤ k + m`, in any ring. -/
theorem sum_range_neg_one_pow_mul_choose_mul_choose {R : Type*} [Ring R] {k m n : ℕ}
    (hn : n ≤ k + m) :
    ∑ j ∈ Finset.range (n + 1), ((-1) ^ j * n.choose j * (k + m - j).choose k : R) =
      (k + m - n).choose m := by
  have hpoly : ∑ j ∈ Finset.range (n + 1),
      C ((-1) ^ j * n.choose j : ℤ) * (X + 1) ^ (k + m - j) = X ^ n * (X + 1) ^ (k + m - n) := by
    have h := add_pow (-1 : ℤ[X]) (X + 1) n
    have hX : (-1 : ℤ[X]) + (X + 1) = X := by ring
    rw [hX] at h
    rw [h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hkm : k + m - j = (k + m - n) + (n - j) := by omega
    rw [hkm, pow_add]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  -- compare the coefficients of `Xᵏ` over `ℤ`, then cast to `R`
  have hc := congrArg (fun f : ℤ[X] ↦ f.coeff k) hpoly
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_add_one_pow, coeff_X_pow_mul'] at hc
  have hZ : ∑ j ∈ Finset.range (n + 1), ((-1) ^ j * n.choose j * (k + m - j).choose k : ℤ) =
      (k + m - n).choose m := by
    rw [hc]
    split_ifs with hnk
    · rw [Nat.choose_symm_of_eq_add (by omega : k + m - n = (k - n) + m)]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k + m - n < m), Nat.cast_zero]
  exact_mod_cast congrArg (Int.cast : ℤ → R) hZ

open Finset in
/-- **Vandermonde's identity for two-part multinomial coefficients.** The squares of the
multinomial coefficients `multinomial(m₀, m₁) = C(n, m₀)` over the `m : Fin 2 → ℕ` with
`m₀ + m₁ = n` add up to the central binomial coefficient `C(2n, n)`. -/
theorem sum_piAntidiag_fin_two_multinomial_sq (n : ℕ) :
    ∑ m ∈ (univ : Finset (Fin 2)).piAntidiag n, multinomial univ m ^ 2 = n.centralBinom := by
  rw [piAntidiag_univ_fin_eq_antidiagonalTuple, Nat.antidiagonalTuple_two, sum_map,
    centralBinom_eq_two_mul_choose, ← sum_range_choose_sq,
    ← Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ n.choose i ^ 2)]
  refine sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  simp only [mem_antidiagonal] at hab
  rw [← hab, choose_symm_add, add_choose]
  exact congrArg (· ^ 2) (multinomial_univ_two a b)

/-- The alternating convolution `∑_{j ≤ n} (-1)ʲ C(n, j) C(m + j, k + j) = (-1)ⁿ C(m, k + n)`, in
any ring. It is `Nat.sum_range_neg_one_pow_mul_choose_mul_choose` with the order of summation
reversed, and it needs no hypothesis: for `m < k` both sides vanish. -/
theorem sum_range_neg_one_pow_mul_choose_mul_add_choose_add {R : Type*} [Ring R] (n m k : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((-1) ^ j * n.choose j * (m + j).choose (k + j) : R) =
      (-1) ^ n * m.choose (k + n) := by
  suffices h : ∑ j ∈ Finset.range (n + 1), ((-1) ^ j * n.choose j * (m + j).choose (k + j) : ℤ) =
      (-1) ^ n * m.choose (k + n) by
    exact_mod_cast congrArg (Int.cast : ℤ → R) h
  rcases le_or_gt k m with hkm | hmk
  · have h := sum_range_neg_one_pow_mul_choose_mul_choose (R := ℤ) (k := m - k) (m := k + n)
      (n := n) (by omega)
    rw [show m - k + (k + n) - n = m by omega] at h
    rw [← h, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hs : ((j + i).choose j : ℤ) = (j + i).choose i := by exact_mod_cast Nat.choose_symm_add
    rw [show j + i + 1 - 1 - j = i by omega,
      Nat.choose_symm_of_eq_add (show m + i = (k + i) + (m - k) by omega),
      show m - k + (k + (j + i)) - j = m + i by omega, pow_add]
    linear_combination -(-1) ^ i * ((m + i).choose (m - k) : ℤ) * hs -
      (-1) ^ i * ((m + i).choose (m - k) * (j + i).choose j : ℤ) *
        TauCeti.neg_one_pow_mul_neg_one_pow (α := ℤ) j
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k + n)]
    simp [Nat.choose_eq_zero_of_lt (Nat.add_lt_add_right hmk _)]

/-- **A transformation of alternating sums of three binomial coefficients**:
`∑_{j ≤ x} (-1)ʲ C(p, j) C(n, x - j) C(m, x + k - j)
  = (-1)ˣ ∑_{j ≤ x} (-1)ʲ C(n, j) C(p + n - j, x - j) C(m + j, k + j)`, in any ring.

With `p = j₁ + j₂ - j`, `n = j - j₂ + j₁` and `m = j + j₂ - j₁`, the left side is Racah's sum
[Edmonds, (3.6.11)] for the Clebsch–Gordan coefficient `(j₁ m₁ j₂ m₂ | j M)` with `x = j₁ - m₁`
and `k = j₂ - j₁ + M`, and the sum on the right side, without the sign `(-1)ˣ` in front of it, is
the Hahn polynomial `Q_n(x; k, m - n - k, p + n)` written with binomial coefficients [VK, §8.5.1],
both up to factorial factors. -/
theorem sum_range_neg_one_pow_mul_choose_mul_choose_mul_choose {R : Type*} [Ring R]
    (p n m k x : ℕ) :
    ∑ j ∈ Finset.range (x + 1),
        ((-1) ^ j * p.choose j * n.choose (x - j) * m.choose (x + k - j) : R) =
      (-1) ^ x * ∑ j ∈ Finset.range (x + 1),
        ((-1) ^ j * n.choose j * (p + n - j).choose (x - j) * (m + j).choose (k + j) : R) := by
  suffices h : ∑ j ∈ Finset.range (x + 1),
        ((-1) ^ j * p.choose j * n.choose (x - j) * m.choose (x + k - j) : ℤ) =
      (-1) ^ x * ∑ j ∈ Finset.range (x + 1),
        ((-1) ^ j * n.choose j * (p + n - j).choose (x - j) * (m + j).choose (k + j) : ℤ) by
    exact_mod_cast congrArg (Int.cast : ℤ → R) h
  -- expand `C(p + n - j, x - j)` by Vandermonde's identity, exchange the two sums and evaluate
  -- the inner one by `sum_range_neg_one_pow_mul_choose_mul_add_choose_add`
  have hV : ∀ j ∈ Finset.range (x + 1),
      ((-1) ^ j * n.choose j * (p + n - j).choose (x - j) * (m + j).choose (k + j) : ℤ) =
        ∑ i ∈ Finset.range (x - j + 1),
          ((-1) ^ j * n.choose j * (p.choose i * (n - j).choose (x - j - i)) *
            (m + j).choose (k + j) : ℤ) := by
    intro j _
    rcases le_or_gt j n with hjn | hnj
    · rw [show p + n - j = p + (n - j) by omega, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum, Finset.mul_sum,
        Finset.sum_mul]
      push_cast
      rw [Nat.succ_eq_add_one]
    · simp [Nat.choose_eq_zero_of_lt hnj]
  -- exchange the two sums; the inner sum is then an alternating convolution
  rw [Finset.sum_congr rfl hV, Finset.sum_comm' (t' := Finset.range (x + 1))
    (s' := fun i ↦ Finset.range (x - i + 1)) (by intro j i; simp only [Finset.mem_range]; omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ x := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hinner : ∀ j ∈ Finset.range (x - i + 1),
      ((-1) ^ j * n.choose j * (p.choose i * (n - j).choose (x - j - i)) *
        (m + j).choose (k + j) : ℤ) =
      p.choose i * n.choose (x - i) * ((-1) ^ j * (x - i).choose j * (m + j).choose (k + j)) := by
    intro j hj
    have hj : j ≤ x - i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hc : (n.choose j * (n - j).choose (x - j - i) : ℤ) =
        n.choose (x - i) * (x - i).choose j := by
      rw [show x - j - i = x - i - j by omega]
      exact_mod_cast (Nat.choose_mul hj).symm
    linear_combination ((-1) ^ j * p.choose i * (m + j).choose (k + j) : ℤ) * hc
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    sum_range_neg_one_pow_mul_choose_mul_add_choose_add, show k + (x - i) = x + k - i by omega]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show i + l - i = l by omega, pow_add]
  linear_combination -(-1) ^ i * (p.choose i * n.choose l * m.choose (i + l + k - i) : ℤ) *
    TauCeti.neg_one_pow_mul_neg_one_pow (α := ℤ) l

/-- One term of Vandermonde's identity: `C(m, i) C(n, j) ≤ C(m + n, i + j)`. -/
theorem choose_mul_choose_le_add_choose (m n i j : ℕ) :
    m.choose i * n.choose j ≤ (m + n).choose (i + j) := by
  rw [add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ m.choose ij.1 * n.choose ij.2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_antidiagonal.2 (rfl : (i, j).1 + (i, j).2 = i + j))

/-- Two distinct terms of Vandermonde's identity: for `i ≠ j`,
`C(m, i) C(n, j) + C(m, j) C(n, i) ≤ C(m + n, i + j)`. -/
theorem choose_mul_choose_add_choose_mul_choose_le_add_choose {i j : ℕ} (hij : i ≠ j) (m n : ℕ) :
    m.choose i * n.choose j + m.choose j * n.choose i ≤ (m + n).choose (i + j) := by
  have hsub : ({(i, j), (j, i)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (i + j) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_antidiagonal.2 rfl
    · rw [Finset.mem_singleton.1 hx, Finset.mem_antidiagonal, add_comm]
  have h := Finset.sum_le_sum_of_subset (f := fun ij : ℕ × ℕ ↦ m.choose ij.1 * n.choose ij.2) hsub
  rwa [Finset.sum_pair (by simp [hij]), ← add_choose_eq] at h

end Nat
