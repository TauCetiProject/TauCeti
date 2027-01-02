/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExteriorWeights.Extremal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Combinatorics.Enumerative.Eulerian.Comparisons
import TauCeti.Combinatorics.Enumerative.ExteriorWeights.LowDimension
import TauCeti.Combinatorics.Enumerative.ExteriorWeights.OccupancyRatios
import TauCeti.Data.Finset.Card

/-!
# Exterior exponents of Eulerian rows of length at least five

Let `w` be a list of `m` integer weights, and suppose that the multiplicities of the `k`th
exterior power of the corresponding diagonal representation form the Eulerian row `d A(n, ·)` of
length `n`, shifted to start at some integer `s` (`TauCeti.hasEulerianExteriorWeights`), with the
exponent normalized by `2 k ≤ m`. This file proves that `k < n` as soon as `n ≥ 4`. For `n = 4`
there are no such weights with `1 < k < m - 1` at all (`TauCeti.fourfold_exterior_obstruction`).
For `n ≥ 5` this is the case `k ≥ n` of the proof of Lawrence and Sawin that there are none either,
which reduces that proof to exponents `k < n`.

Write `Aⱼ = A(n, j)` and `h(i)` for the number of indices of weight `i`. Let `v` be the heaviest
weight of a lightest `k`-subset, `r` the number of its members of weight `v` and `t` the number of
indices of weight `v` outside it. If `k ≥ n`, the width equation
`TauCeti.hasEulerianExteriorWeights.width_eq` forces `v` to be also the lightest weight of a
heaviest `k`-subset, and then it bounds the weights next to `v`:
`h(v - 1) + 2 h(v - 2) + h(v + 1) + 2 h(v + 2) ≤ n - 1`. The two occupancy ratios
`R_a = h(v - 1) t / (r + 1)` and `R_b = h(v + 1) r / (t + 1)` add up to `A₁`
(`TauCeti.hasEulerianExteriorWeights.occupancy_ratios_sum_eq_eulerianNumber_one`), and their
product is at most `h(v - 1) h(v + 1) ≤ (n - 1)² / 4 < A₁ - 1`, so one of them is less than `1`
and the other exceeds `A₁ - 1`.

Suppose `R_b > A₁ - 1`. Then `r / (t + 1) > 6`, as `h(v + 1) ≤ n - 1` and `6 (n - 1) < A₁ - 1`.
The five occupancy ratios at the weight `s + 2` are nonnegative and add up to `A₂`
(`TauCeti.hasEulerianExteriorWeights.occupancy_ratios_sum_eq_eulerianNumber_two`). If
`h(v + 1) ≥ 2`, the one of them counting the `k`-subsets that trade two indices of weight `v` for
two of weight `v + 1`, `h(v + 1) (h(v + 1) - 1) r (r - 1) / (2 (t + 1) (t + 2))`, is at least
`3 R_b² / 28 > 3 (A₁ - 1)² / 28 > A₂`. Otherwise `h(v + 1) = 1`, and the five ratios add up to at
most `(n - 2) A₁ / 2 < A₂`. Both identities and the bound on the weights next to `v` are invariant
under exchanging `h(v - j)` with `h(v + j)` and `r` with `t`, which exchanges `R_a` and `R_b`, so
the same argument excludes `R_a > A₁ - 1`.

## Main results

* `TauCeti.hasEulerianExteriorWeights.lt_of_two_mul_le`: if `n ≥ 4` and `2 k ≤ m`, then `k < n`.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Appendix B.4, Lemmas B.19–B.21, whose route this file follows for a large second
  ratio. For a large first ratio they appeal instead to Appendix B.3 (Lemmas B.11–B.18), which
  excludes `R_a ≥ A₁ / 2` for every exponent; this file uses the symmetric argument.
-/

public section

open scoped Finset

namespace TauCeti

/-- If the occupancy ratio `q r / (t + 1)` exceeds `A₁ - 1 > 6 N` and `q ≤ N`, then `q > 0` and
`r > 6 (t + 1)`. -/
private theorem pos_and_lt_of_sub_one_lt_occupancy_ratio {q r t : ℕ} {N A₁ : ℚ}
    (hqN : (q : ℚ) ≤ N) (hN : 6 * N < A₁ - 1) (hlt : A₁ - 1 < q * r / (t + 1)) :
    0 < q ∧ 6 * t + 6 < r := by
  have hq : (0 : ℚ) ≤ q := q.cast_nonneg
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp only [Nat.cast_zero, zero_mul, zero_div] at hlt
      linarith
    · exact hq0
  have h6 : (6 * q : ℚ) < q * r / (t + 1) := by linarith
  rw [lt_div_iff₀ (by positivity)] at h6
  have h7 : (6 * (t + 1) : ℚ) < r := lt_of_mul_lt_mul_left (by linarith) hq
  exact ⟨hq0, by exact_mod_cast (show ((6 * t + 6 : ℕ) : ℚ) < r by push_cast; linarith)⟩

/-- If `q ≥ 2` and `r > 6 (t + 1)`, the occupancy ratio `q (q - 1) r (r - 1) / (2 (t + 1) (t + 2))`
of the subsets trading two indices of weight `v` for two of weight `v + 1` is at least
`3 / 28` times the square of the occupancy ratio `q r / (t + 1)`. -/
private theorem three_mul_sq_le_twenty_eight_mul {q r t : ℕ} (hq2 : 2 ≤ q) (hrt : 6 * t + 6 < r) :
    3 * (q * r / (t + 1) : ℚ) ^ 2 ≤
      28 * (q * (q - 1) * r * (r - 1) / (2 * (t + 1) * (t + 2))) := by
  have hq : (2 : ℚ) ≤ q := by exact_mod_cast hq2
  have ht : (0 : ℚ) ≤ t := t.cast_nonneg
  have hrt' : (6 * t + 7 : ℚ) ≤ r := by exact_mod_cast hrt
  have e1 : (3 * r * (t + 2) : ℚ) ≤ 7 * (r - 1) * (t + 1) := by
    nlinarith [mul_nonneg ht (sub_nonneg.2 hrt')]
  have e2 : (3 * q * r * (t + 2) : ℚ) ≤ 14 * (q - 1) * (r - 1) * (t + 1) := by
    have hrt1 : (0 : ℚ) ≤ (r - 1) * (t + 1) := mul_nonneg (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℚ) ≤ q),
      mul_le_mul_of_nonneg_right (by linarith : (7 * q : ℚ) ≤ 14 * (q - 1)) hrt1]
  rw [div_pow, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℚ) ≤ 2 * q * r * (t + 1))]

/-- The arithmetic core of the exclusion when there is a single index of weight `v + 1` and
`r > 6 (t + 1)`: the five occupancy ratios at the weight `s + 2` then add up to less than `A₂`.
Here `x`, `p` and `y` stand for the numbers of indices of weight `v - 2`, `v - 1` and `v + 2`, the
rationals `A₁` and `A₂` for `A(n, 1)` and `A(n, 2)`, and `N` for `n - 1`. -/
private theorem false_of_occupancy_ratios_of_eq_one {p x y r t : ℕ} {N A₁ A₂ : ℚ}
    (hW : (p + 2 * x + 1 + 2 * y : ℚ) ≤ N) (h1 : (p * t / (r + 1) + r / (t + 1) : ℚ) = A₁)
    (h2 : (x * t / (r + 1) + p * (p - 1) * t * (t - 1) / (2 * (r + 1) * (r + 2)) + p +
      r * y / (t + 1) : ℚ) = A₂)
    (hN : 6 * N < A₁ - 1) (hA₂' : N * A₁ < 2 * A₂) (hrt : 6 * t + 6 < r) : False := by
  have hx : (0 : ℚ) ≤ x := x.cast_nonneg
  have hy : (0 : ℚ) ≤ y := y.cast_nonneg
  have hp : (0 : ℚ) ≤ p := p.cast_nonneg
  have htt : (0 : ℚ) ≤ t * (t - 1) := natCast_mul_nonneg fun h => sub_nonneg.2 (Nat.one_le_cast.2 h)
  have hτ : (6 * t : ℚ) ≤ r + 1 := by
    have : (6 * t + 7 : ℚ) ≤ r := by exact_mod_cast hrt
    linarith
  have hN0 : 0 ≤ N := by linarith
  -- Bound the ratios trading indices of weight `v - 2`, `v - 1` and `v` for heavier ones.
  have ha : (x * t / (r + 1) : ℚ) ≤ x * A₁ := by
    rw [div_le_iff₀ (by positivity)]
    have : (t : ℚ) ≤ r + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hx,
      mul_nonneg (mul_nonneg hx (by linarith : (0 : ℚ) ≤ A₁ - 1)) (by positivity : (0 : ℚ) ≤ r + 1)]
  have hb : (p * (p - 1) * t * (t - 1) / (2 * (r + 1) * (r + 2)) : ℚ) ≤ p * N / 72 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpN : (p : ℚ) * (p - 1) ≤ p * N := mul_le_mul_of_nonneg_left (by linarith) hp
    have htr : (36 * (t * (t - 1)) : ℚ) ≤ (r + 1) * (r + 2) := by
      nlinarith [mul_le_mul hτ hτ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hpN htt,
      mul_le_mul_of_nonneg_left htr (mul_nonneg hp hN0)]
  have he : (r * y / (t + 1) : ℚ) ≤ A₁ * y := by
    have hRb : (r / (t + 1) : ℚ) ≤ A₁ := by
      have : (0 : ℚ) ≤ p * t / (r + 1) := by positivity
      linarith
    calc (r * y / (t + 1) : ℚ) = y * (r / (t + 1)) := by ring
      _ ≤ y * A₁ := mul_le_mul_of_nonneg_left hRb hy
      _ = A₁ * y := mul_comm _ _
  -- Their sum is at most `A₁ (p + 2 x + 2 y) / 2 ≤ A₁ (N - 1) / 2`.
  nlinarith [mul_nonneg hp (by linarith : (0 : ℚ) ≤ A₁ / 2 - N / 72 - 1),
    mul_le_mul_of_nonneg_left (by linarith : (p + 2 * x + 2 * y : ℚ) ≤ N - 1)
      (by linarith : (0 : ℚ) ≤ A₁)]

/-- The arithmetic core of the exclusion, when the second occupancy ratio `q r / (t + 1)` exceeds
`A₁ - 1`. Here `x`, `p`, `q` and `y` stand for the numbers of indices of weight `v - 2`, `v - 1`,
`v + 1` and `v + 2`, the rationals `A₁` and `A₂` for `A(n, 1)` and `A(n, 2)`, and `N` for
`n - 1`. -/
private theorem false_of_sub_one_lt_occupancy_ratio {p q x y r t : ℕ} {N A₁ A₂ : ℚ}
    (hW : (p + 2 * x + q + 2 * y : ℚ) ≤ N)
    (h1 : (p * t / (r + 1) + q * r / (t + 1) : ℚ) = A₁)
    (h2 : (x * t / (r + 1) + p * (p - 1) * t * (t - 1) / (2 * (r + 1) * (r + 2)) + p * q +
      q * (q - 1) * r * (r - 1) / (2 * (t + 1) * (t + 2)) + r * y / (t + 1) : ℚ) = A₂)
    (hN : 6 * N < A₁ - 1) (hA₂ : 28 * A₂ < 3 * (A₁ - 1) ^ 2) (hA₂' : N * A₁ < 2 * A₂)
    (hlt : A₁ - 1 < q * r / (t + 1)) : False := by
  have hp : (0 : ℚ) ≤ p := p.cast_nonneg
  obtain ⟨hq0, hrt⟩ := pos_and_lt_of_sub_one_lt_occupancy_ratio
    (by linarith [x.cast_nonneg (α := ℚ), y.cast_nonneg (α := ℚ)]) hN hlt
  rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
  · simp only [Nat.cast_one, one_mul, mul_one, sub_self, mul_zero, zero_mul, zero_div,
      add_zero] at h1 h2 hW
    exact false_of_occupancy_ratios_of_eq_one hW h1 h2 hN hA₂' hrt
  · -- The occupancy ratio trading two indices of weight `v` for two of weight `v + 1` alone
    -- exceeds `A₂`, as all five ratios at the weight `s + 2` are nonnegative.
    have ha : 0 ≤ (x * t / (r + 1) : ℚ) := by positivity
    have hpp : (0 : ℚ) ≤ p * (p - 1) :=
      natCast_mul_nonneg fun h => sub_nonneg.2 (Nat.one_le_cast.2 h)
    have htt : (0 : ℚ) ≤ t * (t - 1) :=
      natCast_mul_nonneg fun h => sub_nonneg.2 (Nat.one_le_cast.2 h)
    have hb : 0 ≤ (p * (p - 1) * t * (t - 1) / (2 * (r + 1) * (r + 2)) : ℚ) :=
      div_nonneg (by linarith [mul_nonneg hpp htt]) (by positivity)
    have he : 0 ≤ (r * y / (t + 1) : ℚ) := by positivity
    have hsq : (A₁ - 1) ^ 2 < (q * r / (t + 1) : ℚ) ^ 2 :=
      pow_lt_pow_left₀ hlt (by linarith) two_ne_zero
    linarith [mul_nonneg hp q.cast_nonneg, three_mul_sq_le_twenty_eight_mul hq2 hrt]

/-- The arithmetic core of the exclusion. Here `x`, `p`, `q` and `y` stand for the numbers of
indices of weight `v - 2`, `v - 1`, `v + 1` and `v + 2`, the rationals `A₁` and `A₂` for
`A(n, 1)` and `A(n, 2)`, and `N` for `n - 1`. -/
private theorem false_of_occupancy_ratios {p q x y r t : ℕ} {N A₁ A₂ : ℚ}
    (hW : (p + 2 * x + q + 2 * y : ℚ) ≤ N)
    (h1 : (p * t / (r + 1) + q * r / (t + 1) : ℚ) = A₁)
    (h2 : (x * t / (r + 1) + p * (p - 1) * t * (t - 1) / (2 * (r + 1) * (r + 2)) + p * q +
      q * (q - 1) * r * (r - 1) / (2 * (t + 1) * (t + 2)) + r * y / (t + 1) : ℚ) = A₂)
    (hN2 : N ^ 2 < 2 * (A₁ - 1)) (hN : 6 * N < A₁ - 1) (hA₂ : 28 * A₂ < 3 * (A₁ - 1) ^ 2)
    (hA₂' : N * A₁ < 2 * A₂) : False := by
  by_cases hRa : (p * t / (r + 1) : ℚ) < 1
  · exact false_of_sub_one_lt_occupancy_ratio hW h1 h2 hN hA₂ hA₂' (by linarith)
  by_cases hRb : (q * r / (t + 1) : ℚ) < 1
  · -- The case of a large first ratio is the same after exchanging the two sides of `v`.
    exact false_of_sub_one_lt_occupancy_ratio (p := q) (q := p) (x := y) (y := x) (r := t) (t := r)
      (by linarith) (by linarith) (by linear_combination h2) hN hA₂ hA₂' (by linarith)
  -- If both ratios are at least `1`, their product is at least `A₁ - 1`, but it is at most
  -- `p q ≤ N² / 4`.
  rw [not_lt] at hRa hRb
  have hp : (0 : ℚ) ≤ p := p.cast_nonneg
  have hq : (0 : ℚ) ≤ q := q.cast_nonneg
  have hprod := mul_div_add_one_mul_mul_div_add_one_le_mul hp hq r.cast_nonneg t.cast_nonneg
  have hpq : 4 * (p * q : ℚ) ≤ N ^ 2 := by
    nlinarith [sq_nonneg ((p : ℚ) - q), x.cast_nonneg (α := ℚ), y.cast_nonneg (α := ℚ)]
  nlinarith [mul_nonneg (sub_nonneg.2 hRa) (sub_nonneg.2 hRb), x.cast_nonneg (α := ℚ),
    y.cast_nonneg (α := ℚ)]

namespace hasEulerianExteriorWeights

variable {m k n d : ℕ} {w : Fin m → ℤ} {s : ℤ} {S : Finset (Fin m)}

/-- If `n ≤ k` and `2 k ≤ m`, the heaviest weight `v` of a `k`-subset of the least weight `s` is
also the lightest weight of a `k`-subset of the greatest weight, and the width equation bounds the
numbers of indices of weight `v ± 1` and `v ± 2`:
`h(v - 1) + 2 h(v - 2) + h(v + 1) + 2 h(v + 2) ≤ n - 1`. -/
private theorem card_filter_add_lt_of_le (h : hasEulerianExteriorWeights w k n d s)
    (hkm : 2 * k ≤ m) (hnk : n ≤ k) (hS : S.card = k) (hSs : ∑ a ∈ S, w a = s) {v : ℤ}
    (hv : IsGreatest (w '' S) v) :
    #{a | w a = v - 1} + 2 * #{a | w a = v - 2} + #{a | w a = v + 1} +
      2 * #{a | w a = v + 2} < n := by
  have hn : 0 < n := by
    have := h.sum_mem_Ico hS
    rw [hSs, Set.mem_Ico] at this
    omega
  obtain ⟨hd, -⟩ := h.exists_extremal hkm
  obtain ⟨T, hT, hTs⟩ := h.exists_card_eq_sum_eq' hn hd
  obtain ⟨j', hj', hjT⟩ := T.exists_min_image w (Finset.card_pos.mp (by omega))
  have hv' : IsLeast (w '' T) (w j') :=
    ⟨Set.mem_image_of_mem w hj', by rintro _ ⟨a, ha, rfl⟩; exact hjT a ha⟩
  have hwidth := h.width_eq hS hSs hT hTs hv hv'
  have hvv' := h.le_of_mem_image_of_sum_eq hkm hS hSs hT hTs hv.1 hv'.1
  have hL := Finset.two_mul_card_filter_lt_le_sum_sub_add Finset.univ w v
  have hU := Finset.two_mul_card_filter_gt_le_sum_sub_add Finset.univ w (w j')
  have hL0 := Finset.card_filter_lt_le_sum_sub Finset.univ w v
  have hU0 := Finset.card_filter_gt_le_sum_sub Finset.univ w (w j')
  -- Since `n ≤ k`, the width equation forces `w j' = v`.
  obtain hvv : w j' = v := by
    by_contra hne
    have : (k : ℤ) ≤ k * (w j' - v) := by nlinarith [(by omega : 1 ≤ w j' - v)]
    omega
  rw [hvv, sub_self, mul_zero, add_zero] at hwidth
  rw [hvv] at hU hU0
  -- The indices of two distinct weights lying on one side of `v` are among those on that side.
  have hpair (u₁ u₂ : ℤ) (hne : u₁ ≠ u₂) (U : Finset (Fin m))
      (hU : ∀ a, w a = u₁ ∨ w a = u₂ → a ∈ U) : #{a | w a = u₁} + #{a | w a = u₂} ≤ #U := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun a _ h₁ h₂ => hne (h₁.symm.trans h₂))]
    exact Finset.card_le_card fun a ha => hU a (by simpa using ha)
  have hsubL := hpair (v - 1) (v - 2) (by omega) {a | w a < v} fun a ha => by simp; omega
  have hsubU := hpair (v + 1) (v + 2) (by omega) {a | v < w a} fun a ha => by simp; omega
  zify at hsubL hsubU ⊢
  linarith

/-- **Exclusion of large exterior exponents.** If the `k`th exterior power of the weights `w`
has the Eulerian row `d A(n, ·)` of length `n ≥ 4`, with the exponent normalized by `2 k ≤ m`,
then `k < n`. For `n ≥ 5` this is the case `k ≥ n` of Lawrence–Sawin, Appendix B.4
(Lemmas B.19–B.21); for `n = 4` it follows from `TauCeti.fourfold_exterior_obstruction`. It
fails for `n = 3`: the weights `-1, 1` and `0` repeated `23` times realize the row
`8855 A(3, ·)` with `k = 5` and `m = 25`. It also fails without the normalization: if the weights
themselves form an Eulerian row, the case `k = 1`, then so do their sums over `m - 1` indices, and
`m - 1 ≥ n`. Applied to the complementary exponent `m - k`
(`TauCeti.hasEulerianExteriorWeights_compl_iff`), it shows that `min k (m - k) < n`. -/
theorem lt_of_two_mul_le (h : hasEulerianExteriorWeights w k n d s) (hn : 4 ≤ n)
    (hkm : 2 * k ≤ m) : k < n := by
  by_contra! hnk
  rcases (by omega : n = 4 ∨ 5 ≤ n) with rfl | hn
  · exact fourfold_exterior_obstruction (by omega) (by omega) h
  obtain ⟨hd, -⟩ := h.exists_extremal hkm
  obtain ⟨S, hS, hSs⟩ := h.exists_card_eq_sum_eq (by omega) hd
  obtain ⟨j, hj, hjS⟩ := S.exists_max_image w (Finset.card_pos.mp (by omega))
  have hv : IsGreatest (w '' S) (w j) :=
    ⟨Set.mem_image_of_mem w hj, by rintro _ ⟨a, ha, rfl⟩; exact hjS a ha⟩
  have hW := h.card_filter_add_lt_of_le hkm hnk hS hSs hv
  -- The numbers `r` and `t` of indices of weight `w j` inside and outside `S`.
  have hLk := card_filter_lt_lt_card_of_forall_sum_le (h.forall_sum_le_of_sum_eq hS hSs) hv
  have hdr := h.eq_choose hS hSs hv
  have hrv : k - #{a | w a < w j} ≤ #{a | w a = w j} := by
    by_contra hlt
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hdr
    omega
  have h1 := h.occupancy_ratios_sum_eq_eulerianNumber_one hS hSs hv (r := k - #{a | w a < w j})
    (t := #{a | w a = w j} - (k - #{a | w a < w j})) (by omega) (by omega)
  have h2 := h.occupancy_ratios_sum_eq_eulerianNumber_two hS hSs hv (r := k - #{a | w a < w j})
    (t := #{a | w a = w j} - (k - #{a | w a < w j})) (by omega) (by omega)
  -- The Eulerian comparisons, cast to `ℚ`.
  have c1 := sub_one_sq_lt_two_mul_eulerianNumber_one_right_sub_one (by omega : 3 ≤ n)
  have c2 := mul_sub_one_lt_eulerianNumber_one_right_sub_one hn
  have c3 := mul_eulerianNumber_two_right_lt_mul_eulerianNumber_one_right_sub_one_sq hn
  have c4 := add_mul_eulerianNumber_one_right_lt_two_mul_eulerianNumber_two_right hn
  have hA1 : 1 ≤ eulerianNumber n 1 := by omega
  have hn1 : 1 ≤ n := by omega
  have hWq := (Nat.cast_le (α := ℚ)).mpr (Nat.succ_le_of_lt hW)
  have c1q := (Nat.cast_lt (α := ℚ)).mpr c1
  have c2q := (Nat.cast_lt (α := ℚ)).mpr c2
  have c3q := (Nat.cast_lt (α := ℚ)).mpr c3
  have c4q := (Nat.cast_lt (α := ℚ)).mpr c4
  push_cast [Nat.cast_sub hA1, Nat.cast_sub hn1] at hWq c1q c2q c3q c4q
  exact false_of_occupancy_ratios (N := (n : ℚ) - 1) (by linarith) h1 h2 c1q c2q c3q
    (by nlinarith [(eulerianNumber n 1).cast_nonneg (α := ℚ)])

end hasEulerianExteriorWeights

end TauCeti
