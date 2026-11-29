/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Truncations and blocks of decreasing coordinates

The truncation of `x : EuclideanSpace ℝ ι` to a finite set `B` of coordinates is
`WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x))`, which replaces the coordinates outside
`B` by zero. This file collects its sparsity, its norm, and the comparison of its norm with the
restricted `ℓ¹` norm `‖x_B‖₁`.

The block argument of compressive sensing sorts the coordinates of `x` by decreasing absolute
value and cuts them into consecutive blocks of `s` coordinates: the leading block carries `s`
largest coordinates of `|x|`, and every coordinate of a block is at most the average of `|x|`
over the preceding block. `EuclideanSpace.exists_decreasing_blocks` constructs the block index of
every coordinate.

## Main results

* `EuclideanSpace.hammingNorm_indicator_le`, `EuclideanSpace.norm_sq_toLp_indicator`: the
  truncation of `x` to `B` is `#B`-sparse, and its squared norm is `∑_{j ∈ B} xⱼ²`.
* `EuclideanSpace.restrictedL1Norm_le_sqrt_card_mul_norm`: `‖x_B‖₁ ≤ √#B ‖x_B‖`.
* `EuclideanSpace.norm_toLp_indicator_le_div_sqrt`: if `#B ≤ s` and `s |xⱼ| ≤ c ≥ 0` on `B`,
  then `‖x_B‖ ≤ c / √s`.
* `EuclideanSpace.sum_toLp_indicator_fiber`, `EuclideanSpace.sum_restrictedL1Norm_fiber`: `x`
  and `‖x‖₁` are the sums over the fibres of a map `ℓ : ι → ℕ` with values below `N`.
* `EuclideanSpace.exists_decreasing_blocks`: the decomposition into blocks of decreasing absolute
  value.
* `EuclideanSpace.sum_norm_toLp_indicator_succ_le`,
  `EuclideanSpace.restrictedL1Norm_le_sqrt_mul_norm_toLp_indicator`: the norm estimates of the
  block argument, `∑ₖ ‖x_{Bₖ₊₁}‖ ≤ ‖x‖₁ / √s` and `‖x_S‖₁ ≤ √s ‖x_{B₀}‖` for `|S| ≤ s`.

## References

* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, proof of Prop 7.11 (p. 204).
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, proof of Thm 6.9 (p. 141).

The block construction is adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Nonparametric/SparseRecovery/Nullspace.lean`
(`exists_decreasing_blocks`, `norm_blockVector_sq`, `eq_blockVector_zero_add_sum`,
`sum_range_sum_abs_eq_restrictedL1Norm`), restated for an arbitrary finite index type and for
truncations instead of block vectors.
-/

public section

noncomputable section

open Finset

namespace EuclideanSpace

variable {ι : Type*}

/-- The truncation of `x` to `B` has at most `#B` nonzero coordinates. -/
theorem hammingNorm_indicator_le (x : EuclideanSpace ℝ ι) [Fintype ι] (B : Finset ι) :
    hammingNorm ((B : Set ι).indicator (WithLp.ofLp x)) ≤ #B := by
  classical
  refine card_le_card fun j hj ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hj
  by_contra h
  exact hj (Set.indicator_of_notMem (by simpa using h) _)

/-- The squared norm of the truncation of `x` to `B` is `∑_{j ∈ B} xⱼ²`. -/
theorem norm_sq_toLp_indicator (x : EuclideanSpace ℝ ι) [Fintype ι] (B : Finset ι) :
    ‖WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x))‖ ^ 2 = ∑ j ∈ B, x j ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, ← sum_filter_add_sum_filter_not univ (· ∈ B),
    filter_mem_eq_inter, univ_inter, sum_eq_zero (s := filter (· ∉ B) univ), add_zero]
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [WithLp.ofLp_toLp, Set.indicator_of_mem (mem_coe.2 hj)]
  · intro j hj
    rw [WithLp.ofLp_toLp, Set.indicator_of_notMem (by simpa using hj), sq, zero_mul]

/-- **Cauchy–Schwarz on a set of coordinates.** `‖x_B‖₁ ≤ √#B ‖x_B‖`. -/
theorem restrictedL1Norm_le_sqrt_card_mul_norm (x : EuclideanSpace ℝ ι) [Fintype ι]
    (B : Finset ι) :
    x.restrictedL1Norm B ≤ √(#B : ℝ) * ‖WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x))‖ := by
  refine (pow_le_pow_iff_left₀ (x.restrictedL1Norm_nonneg B) (by positivity)
    two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_sq_toLp_indicator,
    restrictedL1Norm_def]
  simpa only [sq_abs] using sq_sum_le_card_mul_sum_sq (s := B) (f := fun j ↦ |x j|)

/-- If `B` has at most `s` coordinates and `s |xⱼ| ≤ c` for every `j ∈ B`, then the truncation
of `x` to `B` has norm at most `c / √s`. -/
theorem norm_toLp_indicator_le_div_sqrt (x : EuclideanSpace ℝ ι) [Fintype ι] {B : Finset ι}
    {s : ℕ} {c : ℝ} (hc : 0 ≤ c) (hB : #B ≤ s) (h : ∀ j ∈ B, s * |x j| ≤ c) :
    ‖WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x))‖ ≤ c / √(s : ℝ) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain rfl : B = ∅ := card_eq_zero.1 (Nat.le_zero.1 hB)
    simp [← Pi.zero_def]
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_toLp_indicator, div_pow, Real.sq_sqrt hs'.le]
  calc ∑ j ∈ B, x j ^ 2 ≤ ∑ _j ∈ B, (c / s) ^ 2 := by
        refine sum_le_sum fun j hj ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀' hs').2 (h j hj)) 2
    _ = #B * (c / s) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ s * (c / s) ^ 2 := by gcongr
    _ = c ^ 2 / s := by field_simp

/-- A vector is the sum of its truncations to the fibres of a map `ℓ : ι → ℕ` with values
below `N`. -/
theorem sum_toLp_indicator_fiber (x : EuclideanSpace ℝ ι) [Fintype ι] {ℓ : ι → ℕ} {N : ℕ}
    (hℓ : ∀ j, ℓ j < N) :
    ∑ k ∈ range N, WithLp.toLp 2 (((({j | ℓ j = k} : Finset ι)) : Set ι).indicator
      (WithLp.ofLp x)) = x := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single (ℓ j)]
  · simp
  · intro k _ hk
    exact Set.indicator_of_notMem (by simpa using Ne.symm hk) _
  · exact fun h ↦ absurd (mem_range.2 (hℓ j)) h

/-- The `ℓ¹` norm of `x` is the sum of its restricted norms on the fibres of a map
`ℓ : ι → ℕ` with values below `N`. -/
theorem sum_restrictedL1Norm_fiber (x : EuclideanSpace ℝ ι) [Fintype ι] {ℓ : ι → ℕ} {N : ℕ}
    (hℓ : ∀ j, ℓ j < N) :
    ∑ k ∈ range N, x.restrictedL1Norm {j | ℓ j = k} = x.restrictedL1Norm univ := by
  simp only [restrictedL1Norm_def]
  exact sum_fiberwise_of_maps_to (fun j _ ↦ mem_range.2 (hℓ j)) _

/-- **The later blocks.** Let `ℓ` cut the coordinates of `x` into blocks of at most `s`
coordinates, decreasing in `|x|`, every block followed by a nonempty block being full. Then the
truncations of `x` to the blocks after the first have norms summing to at most `‖x‖₁ / √s`:
every coordinate of block `k + 1` is at most the average of `|x|` over block `k`. -/
theorem sum_norm_toLp_indicator_succ_le (x : EuclideanSpace ℝ ι) [Fintype ι] {s : ℕ}
    {ℓ : ι → ℕ} (hcmp : ∀ i j, ℓ j < ℓ i → |x i| ≤ |x j|)
    (hcard : ∀ k, #{j | ℓ j = k} ≤ s) (hfull : ∀ k, (∃ i, k < ℓ i) → #{j | ℓ j = k} = s)
    {N : ℕ} (hℓ : ∀ j, ℓ j < N) :
    ∑ k ∈ range N, ‖WithLp.toLp 2 (((({j | ℓ j = k + 1} : Finset ι)) : Set ι).indicator
      (WithLp.ofLp x))‖ ≤ x.restrictedL1Norm univ / √(s : ℝ) := by
  rw [← x.sum_restrictedL1Norm_fiber hℓ, sum_div]
  refine sum_le_sum fun k _ ↦ x.norm_toLp_indicator_le_div_sqrt (x.restrictedL1Norm_nonneg _)
    (hcard (k + 1)) fun j hj ↦ ?_
  have hj : ℓ j = k + 1 := by simpa using hj
  rw [← hfull k ⟨j, by omega⟩, ← nsmul_eq_mul, restrictedL1Norm_def]
  refine card_nsmul_le_sum {i | ℓ i = k} _ _ fun i hi ↦ hcmp j i ?_
  rw [(mem_filter.1 hi).2, hj]
  omega

/-- **The leading block.** Let `ℓ` cut the coordinates of `x` into blocks of at most `s`
coordinates, decreasing in `|x|`, the first block being full if another block is nonempty. Then
`‖x_S‖₁ ≤ √s ‖x_{B₀}‖` for every set `S` of at most `s` coordinates, where `B₀` is the first
block: it carries `s` largest coordinates of `|x|`. -/
theorem restrictedL1Norm_le_sqrt_mul_norm_toLp_indicator (x : EuclideanSpace ℝ ι) [Fintype ι]
    {s : ℕ} {ℓ : ι → ℕ} (hcmp : ∀ i j, ℓ j < ℓ i → |x i| ≤ |x j|) (hcard : #{j | ℓ j = 0} ≤ s)
    (hfull : (∃ i, 0 < ℓ i) → #{j | ℓ j = 0} = s) {S : Finset ι} (hS : #S ≤ s) :
    x.restrictedL1Norm S ≤
      √(s : ℝ) * ‖WithLp.toLp 2 (((({j | ℓ j = 0} : Finset ι)) : Set ι).indicator
        (WithLp.ofLp x))‖ := by
  refine (x.restrictedL1Norm_le_of_card_le ?_ fun i hi j hj ↦ hcmp j i ?_).trans
    ((x.restrictedL1Norm_le_sqrt_card_mul_norm _).trans (by gcongr))
  · by_cases h : ∃ i, 0 < ℓ i
    · rw [hfull h]; exact hS
    · push Not at h
      rw [filter_true_of_mem fun j _ ↦ Nat.le_zero.1 (h j)]
      exact card_le_univ S
  · simp only [mem_filter, mem_univ, true_and] at hi hj
    omega

/-- **Blocks of decreasing coordinates.** For `s > 0` there is a map `ℓ : ι → ℕ`, the index of
the block of each coordinate, such that the coordinates of `|x|` decrease from block to block,
every block has at most `s` coordinates, every block followed by a nonempty block has exactly `s`
coordinates, and all block indices are below the number of coordinates. -/
theorem exists_decreasing_blocks (x : EuclideanSpace ℝ ι) [Fintype ι] {s : ℕ} (hs : 0 < s) :
    ∃ ℓ : ι → ℕ, (∀ i j, ℓ j < ℓ i → |x i| ≤ |x j|) ∧ (∀ k, #{j | ℓ j = k} ≤ s) ∧
      (∀ k, (∃ i, k < ℓ i) → #{j | ℓ j = k} = s) ∧ ∀ j, ℓ j < Fintype.card ι := by
  -- Rank the coordinates by decreasing `|x|` and cut the ranks into intervals of length `s`.
  set e := Fintype.equivFin ι
  obtain ⟨σ, hmono⟩ : ∃ σ : Equiv.Perm (Fin (Fintype.card ι)),
      Monotone ((fun j ↦ -|x (e.symm j)|) ∘ σ) := ⟨_, Tuple.monotone_sort _⟩
  set r : ι → Fin (Fintype.card ι) := fun j ↦ σ.symm (e j)
  have hrinj : Function.Injective r := σ.symm.injective.comp e.injective
  set ℓ : ι → ℕ := fun j ↦ (r j : ℕ) / s
  have hcard (k : ℕ) : #{j | ℓ j = k} ≤ s := by
    calc #{j | ℓ j = k} ≤ #(Ico (k * s) (k * s + s)) := by
          refine card_le_card_of_injOn (fun j ↦ (r j : ℕ)) (fun j hj ↦ ?_)
            fun i _ j _ hij ↦ hrinj (Fin.ext hij)
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
          simp only [coe_Ico, Set.mem_Ico]
          exact ⟨hj ▸ Nat.div_mul_le_self _ _, hj ▸ Nat.lt_div_mul_add hs⟩
      _ = s := by simp
  refine ⟨ℓ, fun i j hij ↦ ?_, hcard, fun k ⟨i, hi⟩ ↦ ?_,
    fun j ↦ (Nat.div_le_self _ _).trans_lt (r j).isLt⟩
  · have hle : r j ≤ r i := by
      by_contra h
      exact absurd (Nat.div_le_div_right (c := s) (le_of_lt (show (r i : ℕ) < r j from
        not_le.1 h))) (not_le.2 hij)
    have := hmono hle
    simp only [Function.comp, r, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at this
    linarith
  -- A block followed by a nonempty block contains the `s` ranks `k s, …, k s + s - 1`.
  refine le_antisymm (hcard k) ?_
  have hbound : (k + 1) * s ≤ (r i : ℕ) :=
    (Nat.mul_le_mul_right s hi).trans (Nat.div_mul_le_self _ _)
  have hlt (t : ℕ) (ht : t < s) : k * s + t < Fintype.card ι := by
    have := (r i).isLt
    nlinarith
  calc s = #(range s) := (card_range s).symm
    _ ≤ _ := by
        refine card_le_card_of_injOn (fun t ↦ if ht : t < s then e.symm (σ ⟨k * s + t, hlt t ht⟩)
          else e.symm (σ ⟨0, by omega⟩)) (fun t ht ↦ ?_) fun t ht t' ht' h ↦ ?_
        · have ht' : t < s := mem_range.1 ht
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ht', dite_true, ℓ, r,
            Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          rw [show k * s + t = t + k * s by ring, Nat.add_mul_div_right _ _ hs,
            Nat.div_eq_of_lt ht', zero_add]
        · simp only [mem_coe, mem_range] at ht ht'
          simp only [ht, ht', dite_true] at h
          simpa using congrArg Fin.val (σ.injective (e.symm.injective h))

end EuclideanSpace
