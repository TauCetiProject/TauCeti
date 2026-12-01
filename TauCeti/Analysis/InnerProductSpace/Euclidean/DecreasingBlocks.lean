/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Blocks of decreasing coordinates

The truncation of `x : EuclideanSpace ℝ ι` to a finite set `B` of coordinates is
`WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x))`, which replaces the coordinates outside
`B` by zero; its sparsity and norms are in `TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity`.

The block argument of compressive sensing sorts the coordinates of `x` by decreasing absolute
value and cuts them into consecutive blocks of at most `s` coordinates: the leading block carries
the `min s (card ι)` largest coordinates of `|x|` (all of them if there are fewer than `s`), and
every coordinate of a block is at most the average of `|x|` over the preceding block.
`EuclideanSpace.exists_decreasing_blocks` constructs the block index of every coordinate.

## Main results

* `EuclideanSpace.sum_toLp_indicator_fiber`, `EuclideanSpace.sum_restrictedL1Norm_fiber`: `x`
  and `‖x‖₁` are the sums over the fibres of a map `ℓ : ι → ℕ` with values below `N`.
* `EuclideanSpace.exists_decreasing_blocks`: the decomposition into blocks of decreasing absolute
  value.
* `EuclideanSpace.sum_norm_toLp_indicator_succ_le`,
  `EuclideanSpace.restrictedL1Norm_le_sqrt_mul_norm_toLp_indicator`: the norm estimates of the
  block argument, `∑ₖ ‖x_{Bₖ₊₁}‖ ≤ ‖x‖₁ / √s` and `‖x_S‖₁ ≤ √s ‖x_{B₀}‖` for `#S ≤ s`.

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
    rw [WithLp.ofLp_toLp, Set.indicator_of_notMem (by simpa using Ne.symm hk)]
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
truncations of `x` to the blocks `1, …, N` have norms summing to at most `‖x‖₁ / √s`: every
coordinate of block `k + 1` is at most the average of `|x|` over block `k`. -/
theorem sum_norm_toLp_indicator_succ_le (x : EuclideanSpace ℝ ι) [Fintype ι] {s : ℕ}
    {ℓ : ι → ℕ} (hcmp : ∀ i j, ℓ j < ℓ i → |x i| ≤ |x j|)
    (hcard : ∀ k, #{j | ℓ j = k} ≤ s) (hfull : ∀ k, (∃ i, k < ℓ i) → #{j | ℓ j = k} = s)
    (N : ℕ) :
    ∑ k ∈ range N, ‖WithLp.toLp 2 (((({j | ℓ j = k + 1} : Finset ι)) : Set ι).indicator
      (WithLp.ofLp x))‖ ≤ x.restrictedL1Norm univ / √(s : ℝ) := by
  calc ∑ k ∈ range N, ‖WithLp.toLp 2 (((({j | ℓ j = k + 1} : Finset ι)) : Set ι).indicator
        (WithLp.ofLp x))‖
      ≤ ∑ k ∈ range N, x.restrictedL1Norm {j | ℓ j = k} / √(s : ℝ) := by
        refine sum_le_sum fun k _ ↦ x.norm_toLp_indicator_le_div_sqrt
          (x.restrictedL1Norm_nonneg _) (hcard (k + 1)) fun j hj ↦ ?_
        have hj : ℓ j = k + 1 := by simpa using hj
        rw [← hfull k ⟨j, by omega⟩, ← nsmul_eq_mul, restrictedL1Norm_def]
        refine card_nsmul_le_sum {i | ℓ i = k} _ _ fun i hi ↦ hcmp j i ?_
        rw [(mem_filter.1 hi).2, hj]
        omega
    _ ≤ x.restrictedL1Norm univ / √(s : ℝ) := by
        -- The fibres over `range N` are disjoint, so their restricted norms add up to at most
        -- `‖x‖₁`.
        rw [← sum_div]
        gcongr
        simp only [restrictedL1Norm_def]
        exact sum_fiberwise_le_sum_of_sum_fiber_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

/-- **The leading block.** Let `ℓ` cut the coordinates of `x` into blocks decreasing in `|x|`,
the first block having exactly `s` coordinates if another block is nonempty. Then
`‖x_S‖₁ ≤ √s ‖x_{B₀}‖` for every set `S` of at most `s` coordinates, where `B₀` is the first
block: it carries the `s` largest coordinates of `|x|`, or all of them if no other block is
nonempty. -/
theorem restrictedL1Norm_le_sqrt_mul_norm_toLp_indicator (x : EuclideanSpace ℝ ι) [Fintype ι]
    {s : ℕ} {ℓ : ι → ℕ} (hcmp : ∀ i j, ℓ j < ℓ i → |x i| ≤ |x j|)
    (hfull : (∃ i, 0 < ℓ i) → #{j | ℓ j = 0} = s) {S : Finset ι} (hS : #S ≤ s) :
    x.restrictedL1Norm S ≤
      √(s : ℝ) * ‖WithLp.toLp 2 (((({j | ℓ j = 0} : Finset ι)) : Set ι).indicator
        (WithLp.ofLp x))‖ := by
  by_cases h : ∃ i, 0 < ℓ i
  · -- The first block has `s` coordinates and dominates every other coordinate.
    refine (x.restrictedL1Norm_le_of_card_le (hfull h ▸ hS) fun i hi j hj ↦ hcmp j i ?_).trans
      ((x.restrictedL1Norm_le_sqrt_card_mul_norm _).trans (by rw [hfull h]))
    simp only [mem_filter, mem_univ, true_and] at hi hj
    omega
  · -- The first block is everything, so `‖x_S‖₁ ≤ √#S ‖x_S‖ ≤ √s ‖x‖`.
    push Not at h
    rw [filter_true_of_mem fun j _ ↦ Nat.le_zero.1 (h j)]
    refine (x.restrictedL1Norm_le_sqrt_card_mul_norm S).trans ?_
    gcongr
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toLp_indicator,
      norm_sq_toLp_indicator]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ ↦ sq_nonneg _

/-- **Blocks of decreasing coordinates.** For `s > 0` there is a map `ℓ : ι → ℕ`, the index of
the block of each coordinate, such that the coordinates of `|x|` decrease from block to block,
every block has at most `s` coordinates, every block followed by a nonempty block has exactly `s`
coordinates, and all block indices are below the number of coordinates. -/
theorem exists_decreasing_blocks (x : EuclideanSpace ℝ ι) [Fintype ι] {s : ℕ} (hs : 0 < s) :
    ∃ ℓ : ι → ℕ, (∀ i j, ℓ j < ℓ i → |x i| ≤ |x j|) ∧ (∀ k, #{j | ℓ j = k} ≤ s) ∧
      (∀ k, (∃ i, k < ℓ i) → #{j | ℓ j = k} = s) ∧ ∀ j, ℓ j < Fintype.card ι := by
  -- Rank the coordinates by decreasing `|x|` and cut the ranks into intervals of length `s`.
  set e := Fintype.equivFin ι
  set f : Fin (Fintype.card ι) → ℝ := fun j ↦ |x (e.symm j)|
  set σ := Tuple.sortDesc f
  have hanti : Antitone (f ∘ σ) := Tuple.antitone_sortDesc f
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
      exact absurd (Nat.div_le_div_right (c := s) (Fin.val_fin_lt.2 (not_le.1 h)).le)
        (not_le.2 hij)
    -- The sorted value at the rank of a coordinate is its absolute value.
    have hf (j : ι) : f (σ (r j)) = |x j| := by
      simp only [f, r, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rw [← hf i, ← hf j]
    exact hanti hle
  -- A block followed by a nonempty block contains the `s` ranks `k s, …, k s + s - 1`.
  refine le_antisymm (hcard k) ?_
  have hbound : (k + 1) * s ≤ (r i : ℕ) :=
    (Nat.mul_le_mul_right s hi).trans (Nat.div_mul_le_self _ _)
  have hlt (t : ℕ) (ht : t < s) : k * s + t < Fintype.card ι := by
    have := (r i).isLt
    nlinarith
  calc s = #(univ : Finset (Fin s)) := (card_fin s).symm
    _ ≤ _ := by
        refine card_le_card_of_injOn (fun t : Fin s ↦ e.symm (σ ⟨k * s + t, hlt t t.isLt⟩))
          (fun t _ ↦ ?_) fun t _ t' _ h ↦ ?_
        · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ℓ, r,
            Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          rw [show k * s + t = t + k * s by ring, Nat.add_mul_div_right _ _ hs,
            Nat.div_eq_of_lt t.isLt, zero_add]
        · simpa [Fin.ext_iff] using congrArg Fin.val (σ.injective (e.symm.injective h))

end EuclideanSpace
