/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Algebra.BigOperators.Finset.Periodic

/-!
# Balanced words and Sturmian words

An infinite word of integers is *balanced* if the sums of any two of its factors of the same length
differ by at most `1`. For a word over `{0, 1}` the sum of a factor is its number of letters `1`.

The *lower mechanical word* of slope `α` and intercept `ρ` has the letters
`⌊(n + 1)α + ρ⌋ - ⌊nα + ρ⌋`, and the *upper mechanical word* has the letters
`⌈(n + 1)α + ρ⌉ - ⌈nα + ρ⌉`. The main theorem says that the balanced words that are not eventually
periodic are exactly the lower and the upper mechanical words of irrational slope. For words over
`{0, 1}` the slope then lies in `(0, 1)`: the Sturmian words are the balanced binary words that are
not eventually periodic.

The proof goes directly from balance to the slope and the intercept.

* *Slope.* The sum of a factor of length `m n` lies within `m` of `m` times the sum of any factor of
  length `n`. Comparing with factors of length `m` gives one real number `α` such that the sum of
  every factor of length `n` is within `1` of `n α`.
* *Rational slopes.* If `q α = p` is an integer, balance puts the sums of the factors of length `q`
  all at or above `p`, or all at or below `p`. The sum of their distances to `p` is bounded, so
  from some position on they equal `p`, and the word has period `q` from there on.
* *Intercept.* If `α` is irrational, the numbers `aₙ = (u₀ + ⋯ + uₙ₋₁) - n α` differ by less than
  `1` from each other. So they lie in an interval `(ρ - 1, ρ]` or in an interval `[ρ, ρ + 1)`, and
  `u` is the lower or the upper mechanical word of intercept `ρ`.

## Main definitions

* `TauCeti.IsBalancedWord`: balanced words of integers.

## Main results

* `TauCeti.isBalancedWord_of_eq_floor_or_eq_ceil`: mechanical words of any slope are balanced.
* `TauCeti.IsBalancedWord.exists_abs_sum_sub_mul_le_one`: a balanced word has a slope.
* `TauCeti.IsBalancedWord.irrational_iff_not_eventually_periodic`: the slope of a balanced word is
  irrational exactly when the word is not eventually periodic.
* `TauCeti.sum_range_eq_floor_sub_floor` and `TauCeti.sum_range_eq_ceil_sub_ceil`: the sums of the
  first letters of a lower and of an upper mechanical word.
* `TauCeti.exists_eq_floor_sub_floor_or_eq_ceil_sub_ceil_iff`: the mechanical words of a given
  slope, in terms of the sums of their first letters.
* `TauCeti.isBalancedWord_and_not_eventually_periodic_iff`: the balanced words that are not
  eventually periodic are the mechanical words of irrational slope.
* `TauCeti.binary_and_isBalancedWord_and_not_eventually_periodic_iff`: the same for words over
  `{0, 1}`, with slopes in `(0, 1)`.

## References

* P. Alessandri, V. Berthé, *Three distance theorems and combinatorics on words*, Enseign. Math.
  44 (1998), 103–132, §2.1, where the characterisation is stated without proof.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002, Chapter 2,
  for the terminology and for the characterisation. The argument here, from balance to the slope and
  then to the intercept, is the standard one found there.
* M. Morse, G. A. Hedlund, *Symbolic dynamics II. Sturmian trajectories*, Amer. J. Math. 62 (1940),
  1–42, to whom the characterisation of the Sturmian words is due.
-/

public section

open Filter Finset

namespace TauCeti

/-- An infinite word of integers is balanced if the sums of any two of its factors of the same
length differ by at most `1`. For a word over `{0, 1}`, the sum of a factor is its number of
letters `1`. -/
def IsBalancedWord (u : ℕ → ℤ) : Prop :=
  ∀ i j n : ℕ, |∑ k ∈ range n, u (i + k) - ∑ k ∈ range n, u (j + k)| ≤ 1

variable {u : ℕ → ℤ} {α : ℝ}

theorem isBalancedWord_iff :
    IsBalancedWord u ↔
      ∀ i j n : ℕ, |∑ k ∈ range n, u (i + k) - ∑ k ∈ range n, u (j + k)| ≤ 1 := Iff.rfl

/-- To prove that a word is balanced, it is enough to bound the differences of sums from above. -/
theorem isBalancedWord_of_forall_le
    (h : ∀ i j n : ℕ, ∑ k ∈ range n, u (i + k) ≤ ∑ k ∈ range n, u (j + k) + 1) :
    IsBalancedWord u := fun i j n ↦ by
  rw [abs_le]
  exact ⟨by linarith [h j i n], by linarith [h i j n]⟩

theorem IsBalancedWord.sum_le_sum_add_one (hu : IsBalancedWord u) (i j n : ℕ) :
    ∑ k ∈ range n, u (i + k) ≤ ∑ k ∈ range n, u (j + k) + 1 := by
  linarith [(abs_le.1 (hu i j n)).2]

/-- A word is balanced if and only if the word with the opposite letters is. -/
@[simp]
theorem isBalancedWord_neg_iff : IsBalancedWord (-u) ↔ IsBalancedWord u := by
  simp only [isBalancedWord_iff, Pi.neg_apply, sum_neg_distrib, ← neg_sub', abs_neg]

alias ⟨_, IsBalancedWord.neg⟩ := isBalancedWord_neg_iff

/-- Adding a constant to all letters of a word does not change whether it is balanced. -/
@[simp]
theorem isBalancedWord_const_add_iff (c : ℤ) :
    IsBalancedWord (fun n ↦ c + u n) ↔ IsBalancedWord u := by
  simp only [isBalancedWord_iff, sum_add_distrib, add_sub_add_left_eq_sub]

/-- A word is balanced if, for some real number `α`, the sum of every factor of length `n` differs
from `n α` by less than `1`. -/
theorem isBalancedWord_of_forall_abs_sum_sub_mul_lt_one
    (hα : ∀ i n : ℕ, |((∑ k ∈ range n, u (i + k) : ℤ) : ℝ) - n * α| < 1) : IsBalancedWord u := by
  refine isBalancedWord_of_forall_le fun i j n ↦ Int.lt_add_one_iff.1 ?_
  have h₁ := abs_lt.1 (hα i n)
  have h₂ := abs_lt.1 (hα j n)
  rw [← Int.cast_lt (R := ℝ)]
  push_cast at *
  linarith

/-! ### The slope of a balanced word -/

/-- In a balanced word, the sum of the first `m * n` letters is at most `m` times the sum of any
factor of length `n`, up to an error of `m`. -/
private theorem IsBalancedWord.sum_range_mul_le (hu : IsBalancedWord u) (j m n : ℕ) :
    ∑ k ∈ range (m * n), u k ≤ m * (∑ k ∈ range n, u (j + k) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add]
    push_cast
    linarith [hu.sum_le_sum_add_one (m * n) j n]

/-- **The slope of a balanced word.** For a balanced word there is a real number `α` such that the
sum of every factor of length `n` differs from `n α` by at most `1`. -/
theorem IsBalancedWord.exists_abs_sum_sub_mul_le_one (hu : IsBalancedWord u) :
    ∃ α : ℝ, ∀ i n : ℕ, |((∑ k ∈ range n, u (i + k) : ℤ) : ℝ) - n * α| ≤ 1 := by
  have key (i j m n : ℕ) : (n : ℤ) * (∑ k ∈ range m, u (i + k) - 1) ≤
      m * (∑ k ∈ range n, u (j + k) + 1) := by
    have h := hu.neg.sum_range_mul_le i n m
    simp only [Pi.neg_apply, sum_neg_distrib] at h
    rw [mul_comm n m] at h
    linarith [hu.sum_range_mul_le j m n]
  obtain ⟨α, h₁, h₂⟩ := exists_between_of_forall_le
    (Set.range_nonempty fun p : ℕ × ℕ ↦
      (((∑ k ∈ range (p.2 + 1), u (p.1 + k) : ℤ) : ℝ) - 1) / (p.2 + 1))
    (Set.range_nonempty fun p : ℕ × ℕ ↦
      (((∑ k ∈ range (p.2 + 1), u (p.1 + k) : ℤ) : ℝ) + 1) / (p.2 + 1)) (by
      rintro _ ⟨⟨i, m⟩, rfl⟩ _ ⟨⟨j, n⟩, rfl⟩
      have h := (Int.cast_le (R := ℝ)).2 (key i j (m + 1) (n + 1))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast at h ⊢
      linarith)
  refine ⟨α, fun i n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    have h₃ := h₁ ⟨(i, n), rfl⟩
    have h₄ := h₂ ⟨(i, n), rfl⟩
    simp only at h₃ h₄
    rw [div_le_iff₀ (by positivity)] at h₃
    rw [le_div_iff₀ (by positivity)] at h₄
    rw [abs_le]
    push_cast at *
    constructor <;> linarith

/-! ### Balanced words of rational slope -/

/-- If the slope `α` satisfies `q α = p` and no factor of length `q` has a sum below `p`, then the
sums of the factors of length `q` are equal to `p` from some position on, and the word has period
`q` from this position on. -/
private theorem eventually_periodic_of_forall_le {q : ℕ} {p : ℤ}
    (hα : ∀ i n : ℕ, |((∑ k ∈ range n, u (i + k) : ℤ) : ℝ) - n * α| ≤ 1) (hq : q * α = p)
    (hp : ∀ i, p ≤ ∑ k ∈ range q, u (i + k)) :
    ∃ N, ∀ n ≥ N, u (n + q) = u n := by
  have hsum : Summable fun i ↦ ((∑ k ∈ range q, u (i + k) - p : ℤ) : ℝ) := by
    refine summable_of_sum_range_le (c := q) (fun i ↦ by exact_mod_cast sub_nonneg.2 (hp i))
      fun N ↦ ?_
    -- exchanging the sums turns this into `q` factors of length `N`
    have h : ∑ i ∈ range N, ((∑ k ∈ range q, u (i + k) - p : ℤ) : ℝ) =
        ∑ k ∈ range q, (((∑ i ∈ range N, u (k + i) : ℤ) : ℝ) - N * α) := by
      push_cast
      rw [sum_sub_distrib, sum_sub_distrib, sum_comm]
      simp only [sum_const, card_range, nsmul_eq_mul, add_comm, ← hq]
      ring
    rw [h]
    simpa using sum_le_card_nsmul (range q) _ 1 fun k _ ↦ (abs_le.1 (hα k N)).2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsum.tendsto_atTop_zero.eventually_lt_const one_pos)
  have hN' (i : ℕ) (hi : i ≥ N) : ∑ k ∈ range q, u (i + k) = p := by
    have : ∑ k ∈ range q, u (i + k) - p < 1 := by exact_mod_cast hN i hi
    linarith [hp i]
  exact ⟨N, forall_ge_sum_range_add_eq_iff.1 fun i hi ↦ (hN' i hi).trans (hN' N le_rfl).symm⟩

/-- The slope of an eventually periodic word is rational. -/
private theorem not_irrational_of_eventually_periodic {N p : ℕ}
    (hα : ∀ i n : ℕ, |((∑ k ∈ range n, u (i + k) : ℤ) : ℝ) - n * α| ≤ 1)
    (hp : 0 < p) (hper : ∀ n ≥ N, u (n + p) = u n) : ¬Irrational α := by
  have hper' (m k : ℕ) : u (N + (m * p + k)) = u (N + k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← ih, ← hper (N + (m * p + k)) (by lia)]
      congr 1
      ring
  have hsum (m : ℕ) : ∑ k ∈ range (m * p), u (N + k) = m * ∑ k ∈ range p, u (N + k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_congr rfl fun k _ ↦ hper' m k]
      push_cast
      ring
  set c : ℤ := ∑ k ∈ range p, u (N + k)
  have hc : (c : ℝ) - p * α = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / |(c : ℝ) - p * α|)
    rw [div_lt_iff₀ (abs_pos.2 hne)] at hm
    have h := hα N (m * p)
    rw [hsum] at h
    push_cast at h
    rw [mul_assoc, ← mul_sub, abs_mul, Nat.abs_cast] at h
    linarith
  exact fun h ↦ (h.natCast_mul hp.ne').ne_int c (sub_eq_zero.1 hc).symm

/-- **The slope of a balanced word is irrational if and only if the word is not eventually
periodic.** The slope is the number `α` of `IsBalancedWord.exists_abs_sum_sub_mul_le_one`. -/
theorem IsBalancedWord.irrational_iff_not_eventually_periodic (hu : IsBalancedWord u)
    (hα : ∀ i n : ℕ, |((∑ k ∈ range n, u (i + k) : ℤ) : ℝ) - n * α| ≤ 1) :
    Irrational α ↔ ¬∃ N p, 0 < p ∧ ∀ n ≥ N, u (n + p) = u n := by
  refine ⟨fun h ⟨N, p, hp, hper⟩ ↦ not_irrational_of_eventually_periodic hα hp hper h,
    fun h ↦ ?_⟩
  by_contra hirr
  obtain ⟨r, rfl⟩ := exists_rat_of_not_irrational hirr
  have hr : (r.den : ℝ) * r = r.num := by exact_mod_cast r.den_mul_eq_num
  apply h
  -- by balance, the sums of the factors of length `r.den` lie on one side of `r.num`
  by_cases hle : ∀ i, r.num ≤ ∑ k ∈ range r.den, u (i + k)
  · obtain ⟨N, hN⟩ := eventually_periodic_of_forall_le hα hr hle
    exact ⟨N, r.den, r.den_pos, hN⟩
  · push Not at hle
    obtain ⟨i, hi⟩ := hle
    have hge (j : ℕ) : -r.num ≤ ∑ k ∈ range r.den, (-u) (j + k) := by
      simp only [Pi.neg_apply, sum_neg_distrib]
      linarith [hu.sum_le_sum_add_one j i r.den]
    have hα' (i n : ℕ) : |((∑ k ∈ range n, (-u) (i + k) : ℤ) : ℝ) - n * (-r)| ≤ 1 := by
      have := hα i n
      rw [← abs_neg] at this
      convert this using 2
      simp only [Pi.neg_apply, sum_neg_distrib]
      push_cast
      ring
    obtain ⟨N, hN⟩ := eventually_periodic_of_forall_le hα' (by push_cast; linarith) hge
    exact ⟨N, r.den, r.den_pos, fun n hn ↦ neg_injective (hN n hn)⟩

/-! ### The intercept -/

/-- The sum of the first `n` letters of the lower mechanical word of slope `α` and intercept `ρ` is
`⌊n α + ρ⌋ - ⌊ρ⌋`. -/
theorem sum_range_eq_floor_sub_floor {ρ : ℝ}
    (hu : ∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) (n : ℕ) :
    ∑ k ∈ range n, u k = ⌊(n : ℝ) * α + ρ⌋ - ⌊ρ⌋ := by
  simpa [hu] using sum_range_sub (fun k : ℕ ↦ ⌊(k : ℝ) * α + ρ⌋) n

/-- The sum of the first `n` letters of the upper mechanical word of slope `α` and intercept `ρ` is
`⌈n α + ρ⌉ - ⌈ρ⌉`. -/
theorem sum_range_eq_ceil_sub_ceil {ρ : ℝ}
    (hu : ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) (n : ℕ) :
    ∑ k ∈ range n, u k = ⌈(n : ℝ) * α + ρ⌉ - ⌈ρ⌉ := by
  simpa [hu] using sum_range_sub (fun k : ℕ ↦ ⌈(k : ℝ) * α + ρ⌉) n

/-- **The mechanical words of a given slope.** A word `u` is the lower or the upper mechanical word
of slope `α` and some intercept if and only if the numbers `(u₀ + ⋯ + uₙ₋₁) - n α` differ by less
than `1` from each other. The slope is any real number. -/
theorem exists_eq_floor_sub_floor_or_eq_ceil_sub_ceil_iff :
    (∃ ρ : ℝ, (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
        ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) ↔
      ∀ m n : ℕ, ((∑ k ∈ range m, u k : ℤ) : ℝ) - m * α <
        ((∑ k ∈ range n, u k : ℤ) : ℝ) - n * α + 1 := by
  constructor
  · rintro ⟨ρ, hu | hu⟩ m n
    · rw [sum_range_eq_floor_sub_floor hu, sum_range_eq_floor_sub_floor hu]
      push_cast
      linarith [Int.floor_le (m * α + ρ), Int.lt_floor_add_one (n * α + ρ)]
    · rw [sum_range_eq_ceil_sub_ceil hu, sum_range_eq_ceil_sub_ceil hu]
      push_cast
      linarith [Int.ceil_lt_add_one (m * α + ρ), Int.le_ceil (n * α + ρ)]
  intro h
  set a : ℕ → ℝ := fun n ↦ ((∑ k ∈ range n, u k : ℤ) : ℝ) - n * α with ha
  have hu (n : ℕ) : u n = ∑ k ∈ range (n + 1), u k - ∑ k ∈ range n, u k := by
    rw [sum_range_succ]; ring
  have hbdd : BddAbove (Set.range a) := ⟨a 0 + 1, by rintro _ ⟨n, rfl⟩; exact (h n 0).le⟩
  have hle (n : ℕ) : a n ≤ ⨆ n, a n := le_ciSup hbdd n
  have hle' (n : ℕ) : ⨆ n, a n ≤ a n + 1 := ciSup_le fun m ↦ (h m n).le
  by_cases hlt : ∀ n, ⨆ n, a n < a n + 1
  · -- the numbers `a n` lie in `(ρ - 1, ρ]` for their supremum `ρ`
    have key (n : ℕ) : ⌊(n : ℝ) * α + ⨆ n, a n⌋ = ∑ k ∈ range n, u k := by
      have h₁ := hle n
      have h₂ := hlt n
      simp only [ha] at h₁ h₂ ⊢
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    refine ⟨⨆ n, a n, .inl fun n ↦ ?_⟩
    rw [hu, key, ← key (n + 1), Nat.cast_add_one]
  · -- the smallest of the numbers `a n` is `ρ = a m`, and they lie in `[ρ, ρ + 1)`
    push Not at hlt
    obtain ⟨m, hm⟩ := hlt
    have key (n : ℕ) : ⌈(n : ℝ) * α + a m⌉ = ∑ k ∈ range n, u k := by
      have h₁ := h n m
      have h₂ := hm.trans (hle' n)
      simp only [ha] at h₁ h₂ ⊢
      rw [Int.ceil_eq_iff]
      constructor <;> linarith
    refine ⟨a m, .inr fun n ↦ ?_⟩
    rw [hu, key, ← key (n + 1), Nat.cast_add_one]

/-- The sum of a factor of length `n` of a mechanical word of slope `α` differs from `n α` by less
than `1`. -/
theorem abs_sum_sub_mul_lt_one_of_eq_floor_or_eq_ceil {ρ : ℝ}
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) (i n : ℕ) :
    |((∑ k ∈ range n, u (i + k) : ℤ) : ℝ) - n * α| < 1 := by
  have h := exists_eq_floor_sub_floor_or_eq_ceil_sub_ceil_iff.1 ⟨ρ, hu⟩
  have h₁ := h (i + n) i
  have h₂ := h i (i + n)
  rw [sum_range_add] at h₁ h₂
  push_cast at *
  rw [abs_lt]
  constructor <;> linarith

/-- Lower and upper mechanical words are balanced, whatever the slope and the intercept. -/
theorem isBalancedWord_of_eq_floor_or_eq_ceil {ρ : ℝ}
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) : IsBalancedWord u :=
  isBalancedWord_of_forall_abs_sum_sub_mul_lt_one (abs_sum_sub_mul_lt_one_of_eq_floor_or_eq_ceil hu)

/-! ### The characterisation of mechanical words of irrational slope -/

/-- A balanced word of irrational slope `α` is a mechanical word of slope `α`. -/
private theorem exists_eq_mechanical_of_irrational (hirr : Irrational α)
    (hα : ∀ i n : ℕ, |((∑ k ∈ range n, u (i + k) : ℤ) : ℝ) - n * α| ≤ 1) :
    ∃ ρ : ℝ, (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉ := by
  -- the bound by `1` is strict, since `n α` is not an integer for `n ≠ 0`
  have hlt (i n : ℕ) : |((∑ k ∈ range n, u (i + k) : ℤ) : ℝ) - n * α| < 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    refine (hα i n).lt_of_ne fun h ↦ ?_
    have hne := (hirr.natCast_mul hn).ne_int
    rcases eq_or_eq_neg_of_abs_eq h with h | h
    · exact hne (∑ k ∈ range n, u (i + k) - 1) (by push_cast at *; linarith)
    · exact hne (∑ k ∈ range n, u (i + k) + 1) (by push_cast at *; linarith)
  refine exists_eq_floor_sub_floor_or_eq_ceil_sub_ceil_iff.2 fun m n ↦ ?_
  rcases le_total m n with hmn | hmn <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  · have := abs_lt.1 (hlt m d)
    rw [sum_range_add]
    push_cast at *
    linarith
  · have := abs_lt.1 (hlt n d)
    rw [sum_range_add]
    push_cast at *
    linarith

/-- **Balanced words that are not eventually periodic.** An infinite word of integers is balanced
and not eventually periodic if and only if it is the lower or the upper mechanical word of some
irrational slope and some intercept. -/
theorem isBalancedWord_and_not_eventually_periodic_iff :
    (IsBalancedWord u ∧ ¬∃ N p, 0 < p ∧ ∀ n ≥ N, u (n + p) = u n) ↔
      ∃ α ρ : ℝ, Irrational α ∧
        ((∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
          ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) := by
  constructor
  · rintro ⟨hu, hper⟩
    obtain ⟨α, hα⟩ := hu.exists_abs_sum_sub_mul_le_one
    have hirr := (hu.irrational_iff_not_eventually_periodic hα).2 hper
    obtain ⟨ρ, hρ⟩ := exists_eq_mechanical_of_irrational hirr hα
    exact ⟨α, ρ, hirr, hρ⟩
  · rintro ⟨α, ρ, hirr, hu⟩
    have hbal := isBalancedWord_of_eq_floor_or_eq_ceil hu
    exact ⟨hbal, (hbal.irrational_iff_not_eventually_periodic fun i n ↦
      (abs_sum_sub_mul_lt_one_of_eq_floor_or_eq_ceil hu i n).le).1 hirr⟩

/-- **Sturmian words are the balanced aperiodic binary words** (Morse and Hedlund). An infinite
word takes only the values `0` and `1`, is balanced and is not eventually periodic if and only if it
is the lower or the upper mechanical word of some irrational slope `0 < α < 1` and some
intercept. -/
theorem binary_and_isBalancedWord_and_not_eventually_periodic_iff :
    ((∀ n, u n = 0 ∨ u n = 1) ∧ IsBalancedWord u ∧ ¬∃ N p, 0 < p ∧ ∀ n ≥ N, u (n + p) = u n) ↔
      ∃ α ρ : ℝ, Irrational α ∧ 0 < α ∧ α < 1 ∧
        ((∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
          ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) := by
  rw [isBalancedWord_and_not_eventually_periodic_iff]
  constructor
  · rintro ⟨hbin, α, ρ, hirr, hu⟩
    have h (n : ℕ) := abs_lt.1 (abs_sum_sub_mul_lt_one_of_eq_floor_or_eq_ceil hu 0 n)
    have h₀ (n : ℕ) : (0 : ℝ) ≤ (∑ k ∈ range n, u (0 + k) : ℤ) := by
      exact_mod_cast sum_nonneg fun k _ ↦ by have := hbin (0 + k); lia
    have h₁ (n : ℕ) : ((∑ k ∈ range n, u (0 + k) : ℤ) : ℝ) ≤ n := by
      have := sum_le_card_nsmul (range n) (fun k ↦ u (0 + k)) 1 fun k _ ↦ by
        have := hbin (0 + k); lia
      exact_mod_cast (by simpa using this)
    refine ⟨α, ρ, hirr, lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hle ↦ ?_, hu⟩
    · have hα : 0 < -α := neg_pos.2 (hle.lt_of_ne hirr.ne_zero)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / -α)
      rw [div_lt_iff₀ hα] at hn
      linarith [h₀ n, (h n).2]
    · have hα : 0 < α - 1 := sub_pos.2 (hle.lt_of_ne hirr.ne_one.symm)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (α - 1))
      rw [div_lt_iff₀ hα] at hn
      linarith [h₁ n, (h n).1]
  · rintro ⟨α, ρ, hirr, h₀, h₁, hu⟩
    refine ⟨fun n ↦ ?_, α, ρ, hirr, hu⟩
    have h := abs_lt.1 (abs_sum_sub_mul_lt_one_of_eq_floor_or_eq_ceil hu n 1)
    simp only [sum_range_one, add_zero, Nat.cast_one, one_mul] at h
    have h₂ : -1 < u n := by exact_mod_cast (by linarith : (-1 : ℝ) < u n)
    have h₃ : u n < 2 := by exact_mod_cast (by linarith : (u n : ℝ) < 2)
    lia

end TauCeti
