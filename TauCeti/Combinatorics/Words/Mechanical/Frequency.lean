/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Occurrence
public import TauCeti.Dynamics.Rotation.ThreeGap.Basic
import Mathlib.Order.UpperLower.Basic
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Data.Finset.Sort

/-!
# The factors of mechanical words and their frequencies

The *lower mechanical word* of slope `α` and intercept `ρ` is the infinite word of integers
`n ↦ ⌊(n + 1) α + ρ⌋ - ⌊n α + ρ⌋`, and the *upper mechanical word* is
`n ↦ ⌈(n + 1) α + ρ⌉ - ⌈n α + ρ⌉`. For irrational `0 < α < 1` these are the Sturmian words.

This file describes the factors of length `n` of these words, and how often each of them occurs, for
every real slope `α`, rational or not. They are governed by the points `{-k α}`, `0 ≤ k ≤ n`, of the
circle, that is by the finite set `TauCeti.Rotation.orbitFract (-α) (n + 1)`. The factors are the
first `n` letters of the lower mechanical words whose intercepts are these points, and the frequency
of the factor attached to the point `t` is the length of the arc from `t` to the next point. So the
frequencies are the gaps `TauCeti.Rotation.gaps (-α) (n + 1)` of the three-gap theorem, and the
factors of a given length have at most three different frequencies.

The factors and their frequencies do not depend on the intercept, nor on the choice of the lower or
the upper word.

## Main statements

In the statements, `u` is the lower or the upper mechanical word of slope `α` and intercept `ρ`.

* `TauCeti.range_factor_eq_image_orbitFract`: the factors of length `n` of `u` are the first `n`
  letters of the lower mechanical words with intercepts in `orbitFract (-α) (n + 1)`.
* `TauCeti.abs_occurrenceCount_sub_mul_le`: among the first `N + 1` positions, the factor attached
  to a point with gap `g` occurs at `(N + 1) g` of them, up to an error of at most `2 n`.
* `TauCeti.tendsto_occurrenceCount_div`: the frequency of this factor exists and is `g`.
* `TauCeti.map_frequency_orbitFract`: the frequencies, listed over the points, are the multiset
  `gaps (-α) (n + 1)`.
* `TauCeti.ncard_image_frequency_range_factor_le_three` and
  `TauCeti.image_frequency_range_factor_eq_of_ncard_eq_three`: there are at most three different
  frequencies, and if there are three, one is the sum of the other two.

## The proof

The sum of the factor of length `k` at the position `i` of the lower word is `⌈k α⌉` if
`{-k α} ≤ {i α + ρ}`, and `⌈k α⌉ - 1` otherwise. For the upper word there is the same dichotomy with
another cut. So a factor of length `n` is determined by the points `{-k α}`, `0 ≤ k ≤ n`, on one
side of a cut. To count the positions `i < N` with a given point on this side, sum the factors of
length `k` at these positions. This double sum is also the sum of `k` factors of length `N`, each of
which is `N α` up to an error of at most `1`. This argument needs neither the equidistribution of
the orbit `i α + ρ` nor a separate treatment of rational slopes, and its error is bounded.

## References

* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. 44 (1998), 103–132, §2.1 and §2.3, Theorem 8, where the slope is irrational and the
  frequencies come from uniform distribution.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002, Chapter 2, for
  the terminology.
-/

public section

open Filter Finset Function
open scoped Topology

namespace TauCeti

open Rotation

variable {α ρ : ℝ} {u : ℕ → ℤ} {n : ℕ} {t : ℝ}

/-! ### Sums of factors -/

/-- The sum of the factor of length `k` at `i` of a lower mechanical word is `⌈k α⌉` or
`⌈k α⌉ - 1`, according to the position of `{i α + ρ}` with respect to `{-k α}`. -/
private theorem sum_floor_sub_floor (α ρ : ℝ) (i k : ℕ) :
    ∑ j ∈ range k, (⌊(((i + j : ℕ) : ℝ) + 1) * α + ρ⌋ - ⌊((i + j : ℕ) : ℝ) * α + ρ⌋) =
      ⌈k * α⌉ - if Int.fract (i * α + ρ) < Int.fract (k * -α) then 1 else 0 := by
  have h : ∑ j ∈ range k, (⌊(((i + j : ℕ) : ℝ) + 1) * α + ρ⌋ - ⌊((i + j : ℕ) : ℝ) * α + ρ⌋) =
      ⌊((i + k : ℕ) : ℝ) * α + ρ⌋ - ⌊(i : ℝ) * α + ρ⌋ := by
    simpa [add_assoc] using sum_range_sub (fun j : ℕ ↦ ⌊((i + j : ℕ) : ℝ) * α + ρ⌋) k
  have h' : (i : ℝ) * α + ρ - Int.fract (k * -α) =
      ((i + k : ℕ) : ℝ) * α + ρ - (⌈k * α⌉ : ℤ) := by
    rw [mul_neg, Int.fract, Int.floor_neg]
    push_cast
    ring
  rw [← Int.floor_sub_floor_sub_eq_ite _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, h',
    Int.floor_sub_intCast, h]
  ring

/-- The sum of the factor of length `k` at `i` of an upper mechanical word is `⌈k α⌉` or
`⌈k α⌉ - 1`, according to the position of `1 - {-(i α + ρ)}` with respect to `{-k α}`. -/
private theorem sum_ceil_sub_ceil (α ρ : ℝ) (i k : ℕ) :
    ∑ j ∈ range k, (⌈(((i + j : ℕ) : ℝ) + 1) * α + ρ⌉ - ⌈((i + j : ℕ) : ℝ) * α + ρ⌉) =
      ⌈k * α⌉ - 1 +
        if Int.fract (-(i * α + ρ)) < 1 - Int.fract (k * -α) then 1 else 0 := by
  have h : ∑ j ∈ range k, (⌈(((i + j : ℕ) : ℝ) + 1) * α + ρ⌉ - ⌈((i + j : ℕ) : ℝ) * α + ρ⌉) =
      ⌈((i + k : ℕ) : ℝ) * α + ρ⌉ - ⌈(i : ℝ) * α + ρ⌉ := by
    simpa [add_assoc] using sum_range_sub (fun j : ℕ ↦ ⌈((i + j : ℕ) : ℝ) * α + ρ⌉) k
  have h' : -((i : ℝ) * α + ρ) - (1 - Int.fract (k * -α)) =
      -(((i + k : ℕ) : ℝ) * α + ρ) + ((⌈k * α⌉ - 1 : ℤ) : ℝ) := by
    rw [mul_neg, Int.fract, Int.floor_neg]
    push_cast
    ring
  rw [← Int.floor_sub_floor_sub_eq_ite _
      ⟨sub_nonneg.2 (Int.fract_lt_one _).le, sub_le_self _ (Int.fract_nonneg _)⟩, h',
    Int.floor_add_intCast, Int.floor_neg, Int.floor_neg, h]
  ring

/-- The sums of the factors of `u` at `i` are read off a lower set `J i` of real numbers: the sum of
the factor of length `k` is `⌈k α⌉` if `{-k α} ∈ J i` and `⌈k α⌉ - 1` otherwise. -/
private def IsCut (α : ℝ) (u : ℕ → ℤ) (J : ℕ → Set ℝ) : Prop :=
  ∀ i, IsLowerSet (J i) ∧ 0 ∈ J i ∧ ∀ k : ℕ,
    (Int.fract (k * -α) ∈ J i → ∑ j ∈ range k, u (i + j) = ⌈k * α⌉) ∧
    (Int.fract (k * -α) ∉ J i → ∑ j ∈ range k, u (i + j) = ⌈k * α⌉ - 1)

/-- Lower mechanical words are cut by the intervals `(-∞, {i α + ρ}]`. -/
private theorem isCut_floor (α ρ : ℝ) :
    IsCut α (fun n ↦ ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋)
      fun i ↦ Set.Iic (Int.fract (i * α + ρ)) := by
  refine fun i ↦ ⟨IsLowerSet.Iic _, Int.fract_nonneg _, fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [sum_floor_sub_floor, ite_eq_right (not_lt.2 h), sub_zero]
  · rw [sum_floor_sub_floor, ite_eq_left (not_le.1 h)]

/-- Lower and upper mechanical words are cut by lower sets. -/
private theorem exists_isCut
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) :
    ∃ J, IsCut α u J := by
  rcases hu with hu | hu <;> obtain rfl := funext hu
  · exact ⟨_, isCut_floor α ρ⟩
  · refine ⟨fun i ↦ Set.Iio (1 - Int.fract (-(i * α + ρ))), fun i ↦ ⟨IsLowerSet.Iio _,
      sub_pos.2 (Int.fract_lt_one _), fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩⟩
    · rw [sum_ceil_sub_ceil, ite_eq_left (lt_sub_comm.1 h), sub_add_cancel]
    · rw [sum_ceil_sub_ceil, ite_eq_right fun h' ↦ h (lt_sub_comm.1 h'), add_zero]

namespace IsCut

variable {J : ℕ → Set ℝ}

/-- The sum of the factor of length `k` at `i` differs from `k α` by at most `1`. -/
private theorem abs_sum_sub_le (hJ : IsCut α u J) (i k : ℕ) :
    |((∑ j ∈ range k, u (i + j) : ℤ) : ℝ) - k * α| ≤ 1 := by
  have h₁ := Int.le_ceil ((k : ℝ) * α)
  have h₂ := Int.ceil_lt_add_one ((k : ℝ) * α)
  by_cases h : Int.fract (k * -α) ∈ J i
  · rw [((hJ i).2.2 k).1 h, abs_le]
    constructor <;> linarith
  · rw [((hJ i).2.2 k).2 h, abs_le]
    push_cast
    constructor <;> linarith

open scoped Classical in
/-- **Visits to an arc.** The number of `i < N` with `{-k α} ∈ J i` is `N (1 - {-k α})` up to an
error of at most `k`. The count is a double sum of letters, and summing over the positions first
gives `k` factors of length `N`. -/
private theorem abs_card_sub_le (hJ : IsCut α u J) (k N : ℕ) :
    |(#{i ∈ range N | Int.fract (k * -α) ∈ J i} : ℝ) - N * (1 - Int.fract (k * -α))| ≤ k := by
  have hcard : (#{i ∈ range N | Int.fract (k * -α) ∈ J i} : ℤ) =
      ∑ j ∈ range k, ∑ i ∈ range N, u (j + i) - N * (⌈k * α⌉ - 1) := by
    simp_rw [sum_comm (s := range k), add_comm _ (_ : ℕ)]
    have hconst : (N : ℤ) * (⌈k * α⌉ - 1) = ∑ _i ∈ range N, (⌈k * α⌉ - 1) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [card_filter, Nat.cast_sum, eq_sub_iff_add_eq, hconst, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · simp [((hJ i).2.2 k).1 h]
    · simp [((hJ i).2.2 k).2 h]
  have hfract : 1 - Int.fract (k * -α) = k * α - (⌈k * α⌉ - 1) := by
    rw [mul_neg, Int.fract, Int.floor_neg]
    push_cast
    ring
  have hsum : (#{i ∈ range N | Int.fract (k * -α) ∈ J i} : ℝ) - N * (1 - Int.fract (k * -α)) =
      ∑ j ∈ range k, (((∑ i ∈ range N, u (j + i) : ℤ) : ℝ) - N * α) := by
    rw [hfract, ← Int.cast_natCast (R := ℝ) #_, hcard, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun j _ ↦
    hJ.abs_sum_sub_le j N).trans_eq ?_)
  simp

/-- The first `n` letters of the lower word with intercept `t ∈ [0, 1)` occur at the position `i`
exactly when `J i` and `(-∞, t]` contain the same points of `orbitFract (-α) (n + 1)`. -/
private theorem forall_lt_eq_iff (hJ : IsCut α u J) (ht : t ∈ Set.Ico (0 : ℝ) 1) (i : ℕ) :
    (∀ k < n, u (i + k) = ⌊((k : ℝ) + 1) * α + t⌋ - ⌊(k : ℝ) * α + t⌋) ↔
      ∀ c ∈ orbitFract (-α) (n + 1), c ∈ J i ↔ c ≤ t := by
  have hv (k : ℕ) := ((isCut_floor α t) 0).2.2 k
  simp only [Nat.cast_zero, zero_mul, zero_add, Int.fract_eq_self.2 ht, Set.mem_Iic] at hv
  have hsum (k : ℕ) : (∑ j ∈ range k, u (i + j) =
      ∑ j ∈ range k, (⌊((j : ℝ) + 1) * α + t⌋ - ⌊(j : ℝ) * α + t⌋)) ↔
        (Int.fract (k * -α) ∈ J i ↔ Int.fract (k * -α) ≤ t) := by
    by_cases h₁ : Int.fract (k * -α) ∈ J i <;> by_cases h₂ : Int.fract (k * -α) ≤ t
    · rw [((hJ i).2.2 k).1 h₁, (hv k).1 h₂]
      simp only [h₁, h₂]
    · rw [((hJ i).2.2 k).1 h₁, (hv k).2 h₂]
      simp only [h₁, h₂, eq_sub_iff_add_eq, add_eq_left, one_ne_zero, iff_false, not_true]
    · rw [((hJ i).2.2 k).2 h₁, (hv k).1 h₂]
      simp only [h₁, h₂, sub_eq_self, one_ne_zero, iff_true]
    · rw [((hJ i).2.2 k).2 h₁, (hv k).2 h₂]
      simp only [h₁, h₂]
  simp only [mem_orbitFract, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ← hsum,
    Nat.lt_succ_iff]
  refine ⟨fun h k hk ↦ sum_congr rfl fun j hj ↦ h j ((mem_range.1 hj).trans_le hk),
    fun h k hk ↦ ?_⟩
  have h' := h (k + 1) hk
  rwa [sum_range_succ, sum_range_succ, h k hk.le, add_left_cancel_iff] at h'

end IsCut

/-! ### Factors and frequencies -/

/-- Every point of a finite set has a gap to the next point of the set, or to `1`. -/
private theorem exists_gap (O : Finset ℝ) (ht : t ∈ O) :
    ∃ g, (∃ z, IsLeast ((O : Set ℝ) ∩ Set.Ioi t) z ∧ g = z - t) ∨
      (IsGreatest (O : Set ℝ) t ∧ g = 1 - t) := by
  by_cases h : IsGreatest (O : Set ℝ) t
  · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  · obtain ⟨x, hx, htx⟩ : ∃ x ∈ O, t < x := by
      simpa [IsGreatest, mem_upperBounds, ht] using h
    have hz := isLeast_min' (O.filter (t < ·)) ⟨x, mem_filter.2 ⟨hx, htx⟩⟩
    rw [coe_filter] at hz
    exact ⟨_, Or.inl ⟨_, hz, rfl⟩⟩

/-- **Occurrences of a factor, with a bounded error.** Let `u` be the lower or the upper mechanical
word of slope `α` and intercept `ρ`, and let `g` be the gap from the point `t` of
`orbitFract (-α) (n + 1)` to the next point, or to `1` if `t` is the largest one. The first `n`
letters of the lower mechanical word of slope `α` and intercept `t` occur in `u` at `(N + 1) g` of
the positions `0, …, N`, up to an error of at most `2 n`. -/
theorem abs_occurrenceCount_sub_mul_le
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉)
    (ht : t ∈ orbitFract (-α) (n + 1)) {g : ℝ}
    (hg : (∃ z, IsLeast ((orbitFract (-α) (n + 1) : Set ℝ) ∩ Set.Ioi t) z ∧ g = z - t) ∨
      (IsGreatest (orbitFract (-α) (n + 1) : Set ℝ) t ∧ g = 1 - t)) (N : ℕ) :
    |(occurrenceCount u ((List.range n).map
      fun k : ℕ ↦ ⌊((k : ℝ) + 1) * α + t⌋ - ⌊(k : ℝ) * α + t⌋) N : ℝ) - (N + 1) * g| ≤ 2 * n := by
  classical
  obtain ⟨J, hJ⟩ := exists_isCut hu
  have htI := coe_orbitFract_subset_Ico _ _ ht
  have hcount (c : ℝ) (hc : c ∈ orbitFract (-α) (n + 1)) :
      |(#{i ∈ range (N + 1) | c ∈ J i} : ℝ) - (N + 1) * (1 - c)| ≤ n := by
    obtain ⟨k, hk, rfl⟩ := mem_orbitFract.1 hc
    have := hJ.abs_card_sub_le k (N + 1)
    push_cast at this
    exact this.trans (by exact_mod_cast Nat.lt_succ_iff.1 hk)
  simp only [occurrenceCount_map_range, hJ.forall_lt_eq_iff htI]
  have h₁ := abs_le.1 (hcount t ht)
  rcases hg with ⟨z, hz, rfl⟩ | ⟨hmax, rfl⟩
  · -- The word occurs at `i` exactly when `t ∈ J i` and `z ∉ J i`.
    have hfilter : {i ∈ range (N + 1) | ∀ c ∈ orbitFract (-α) (n + 1), c ∈ J i ↔ c ≤ t} =
        {i ∈ range (N + 1) | t ∈ J i} \ {i ∈ range (N + 1) | z ∈ J i} := by
      rw [← filter_and_not]
      refine filter_congr fun i _ ↦ ⟨fun h ↦ ⟨(h t ht).2 le_rfl, fun hzJ ↦
        ((h z hz.1.1).1 hzJ).not_gt hz.1.2⟩, fun ⟨htJ, hzJ⟩ c hc ↦ ⟨fun hcJ ↦ not_lt.1 fun hlt ↦
        hzJ ((hJ i).1 (hz.2 ⟨hc, hlt⟩) hcJ), fun h ↦ (hJ i).1 h htJ⟩⟩
    have hsub : {i ∈ range (N + 1) | z ∈ J i} ⊆ {i ∈ range (N + 1) | t ∈ J i} :=
      monotone_filter_right _ fun i _ hi ↦ (hJ i).1 (le_of_lt hz.1.2) hi
    have h₂ := abs_le.1 (hcount z hz.1.1)
    rw [hfilter, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · -- The word occurs at `i` exactly when `t ∈ J i`.
    have hfilter (i : ℕ) : (∀ c ∈ orbitFract (-α) (n + 1), c ∈ J i ↔ c ≤ t) ↔ t ∈ J i :=
      ⟨fun h ↦ (h t ht).2 le_rfl, fun h c hc ↦ iff_of_true ((hJ i).1 (hmax.2 hc) h) (hmax.2 hc)⟩
    simp only [hfilter]
    exact (hcount t ht).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- **The frequency of a factor is a gap.** Let `u` be the lower or the upper mechanical word of
slope `α` and intercept `ρ`. The frequency in `u` of the first `n` letters of the lower mechanical
word of slope `α` and intercept `t`, for a point `t` of `orbitFract (-α) (n + 1)`, exists and is the
gap from `t` to the next point, or to `1` if `t` is the largest point. -/
theorem tendsto_occurrenceCount_div
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉)
    (ht : t ∈ orbitFract (-α) (n + 1)) {g : ℝ}
    (hg : (∃ z, IsLeast ((orbitFract (-α) (n + 1) : Set ℝ) ∩ Set.Ioi t) z ∧ g = z - t) ∨
      (IsGreatest (orbitFract (-α) (n + 1) : Set ℝ) t ∧ g = 1 - t)) :
    Tendsto (fun N : ℕ ↦ (occurrenceCount u ((List.range n).map
      fun k : ℕ ↦ ⌊((k : ℝ) + 1) * α + t⌋ - ⌊(k : ℝ) * α + t⌋) N : ℝ) / (N + 1)) atTop (𝓝 g) := by
  have hlim : Tendsto (fun N : ℕ ↦ 2 * (n : ℝ) * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (n : ℝ))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    hlim)
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [Real.norm_eq_abs, div_sub' hN.ne', abs_div, abs_of_pos hN, mul_one_div]
  exact div_le_div_of_nonneg_right (abs_occurrenceCount_sub_mul_le hu ht hg N) hN.le

/-- **The factors of a mechanical word.** The factors of length `n` of the lower or the upper
mechanical word of slope `α` and any intercept are the first `n` letters of the lower mechanical
words of slope `α` whose intercepts are the points `{-k α}`, `0 ≤ k ≤ n`. -/
theorem range_factor_eq_image_orbitFract
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) (n : ℕ) :
    (Set.range fun i : ℕ ↦ (List.range n).map fun k ↦ u (i + k)) =
      (fun t : ℝ ↦ (List.range n).map
        fun k : ℕ ↦ ⌊((k : ℝ) + 1) * α + t⌋ - ⌊(k : ℝ) * α + t⌋) ''
          orbitFract (-α) (n + 1) := by
  classical
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨i, rfl⟩
    obtain ⟨J, hJ⟩ := exists_isCut hu
    -- The point attached to the factor at `i` is the largest one in `J i`.
    have hne : ((orbitFract (-α) (n + 1)).filter (· ∈ J i)).Nonempty :=
      ⟨0, mem_filter.2 ⟨zero_mem_orbitFract _ n.succ_pos, (hJ i).2.1⟩⟩
    obtain ⟨t, ht⟩ : ∃ t, IsGreatest ((orbitFract (-α) (n + 1)).filter (· ∈ J i) : Set ℝ) t :=
      ⟨_, isGreatest_max' _ hne⟩
    have htO := mem_filter.1 (mem_coe.1 ht.1)
    refine ⟨t, htO.1, List.map_inj_left.2 fun k hk ↦ Eq.symm <|
      (hJ.forall_lt_eq_iff (coe_orbitFract_subset_Ico _ _ htO.1) i).2 (fun c hc ↦
        ⟨fun h ↦ ht.2 (mem_coe.2 (mem_filter.2 ⟨hc, h⟩)), fun h ↦ (hJ i).1 h htO.2⟩) k
        (List.mem_range.1 hk)⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨g, hg⟩ := exists_gap _ (mem_coe.1 ht)
    have hpos : 0 < g := pos_of_mem_gaps (mem_gaps_iff_exists.2 ⟨t, ht, hg⟩)
    obtain ⟨N, hN⟩ := ((tendsto_occurrenceCount_div hu ht hg).eventually_const_lt hpos).exists
    obtain ⟨i, -, hi⟩ := occurrenceCount_pos_iff.1
      (Nat.cast_pos.1 ((div_pos_iff_of_pos_right (by positivity)).1 hN))
    exact ⟨i, by simpa using hi⟩

/-- For every point `t` of `orbitFract (-α) (n + 1)`, the first `n` letters of the lower mechanical
word of slope `α` and intercept `t` have a frequency in the lower and the upper mechanical words of
slope `α`. -/
theorem tendsto_occurrenceCount_div_frequency
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉)
    (ht : t ∈ orbitFract (-α) (n + 1)) :
    Tendsto (fun N : ℕ ↦ (occurrenceCount u ((List.range n).map
      fun k : ℕ ↦ ⌊((k : ℝ) + 1) * α + t⌋ - ⌊(k : ℝ) * α + t⌋) N : ℝ) / (N + 1)) atTop
      (𝓝 (frequency u ((List.range n).map
        fun k : ℕ ↦ ⌊((k : ℝ) + 1) * α + t⌋ - ⌊(k : ℝ) * α + t⌋))) := by
  obtain ⟨g, hg⟩ := exists_gap _ ht
  have h := tendsto_occurrenceCount_div hu ht hg
  rwa [frequency_eq_of_tendsto h]

/-- **The frequencies of the factors are the gaps.** Let `u` be the lower or the upper mechanical
word of slope `α` and any intercept. The frequencies in `u` of the first `n` letters of the lower
mechanical words of slope `α` and intercept `t`, listed over the points `t` of
`orbitFract (-α) (n + 1)`, form the multiset of the gaps between consecutive points. -/
theorem map_frequency_orbitFract
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) (n : ℕ) :
    (orbitFract (-α) (n + 1)).val.map (fun t : ℝ ↦ frequency u ((List.range n).map
      fun k : ℕ ↦ ⌊((k : ℝ) + 1) * α + t⌋ - ⌊(k : ℝ) * α + t⌋)) = gaps (-α) (n + 1) := by
  rw [gaps_eq_coe]
  exact (coe_zipWith_sub_sort_tail_append_singleton_eq_map _ _ fun t ht ↦
    ⟨fun z hz ↦ frequency_eq_of_tendsto (tendsto_occurrenceCount_div hu ht (Or.inl ⟨z, hz, rfl⟩)),
      fun h ↦ frequency_eq_of_tendsto
        (tendsto_occurrenceCount_div hu ht (Or.inr ⟨h, rfl⟩))⟩).symm

/-! ### The three distances -/

/-- The numbers that are frequencies of factors of length `n` of a lower or upper mechanical word of
slope `α` are the gaps between the points `{-k α}`, `0 ≤ k ≤ n`. -/
theorem image_frequency_range_factor
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) (n : ℕ) :
    frequency u '' (Set.range fun i : ℕ ↦ (List.range n).map fun k ↦ u (i + k)) =
      (gaps (-α) (n + 1)).toFinset := by
  ext x
  simp [range_factor_eq_image_orbitFract hu, ← map_frequency_orbitFract hu]

/-- **Three frequencies.** The factors of length `n` of a lower or upper mechanical word have at
most three different frequencies. -/
theorem ncard_image_frequency_range_factor_le_three
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) (n : ℕ) :
    (frequency u '' (Set.range fun i : ℕ ↦ (List.range n).map fun k ↦ u (i + k))).ncard ≤ 3 := by
  rw [image_frequency_range_factor hu, Set.ncard_coe_finset]
  exact card_toFinset_gaps_le_three _ _

/-- If the factors of length `n` of a lower or upper mechanical word of slope `α` have three
different frequencies, these are the least positive point `η⁺` among the `{-k α}`, `0 ≤ k ≤ n`, the
distance `η⁻` from the largest point to `1`, and the sum `η⁺ + η⁻`. -/
theorem image_frequency_range_factor_eq_of_ncard_eq_three
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉)
    (h : (frequency u '' (Set.range fun i : ℕ ↦
      (List.range n).map fun k ↦ u (i + k))).ncard = 3) :
    frequency u '' (Set.range fun i : ℕ ↦ (List.range n).map fun k ↦ u (i + k)) =
      {etaPos (-α) (n + 1), etaNeg (-α) (n + 1),
        etaPos (-α) (n + 1) + etaNeg (-α) (n + 1)} := by
  rw [image_frequency_range_factor hu, Set.ncard_coe_finset] at h
  rw [image_frequency_range_factor hu, toFinset_gaps_eq_of_card_eq_three h]
  simp

end TauCeti
