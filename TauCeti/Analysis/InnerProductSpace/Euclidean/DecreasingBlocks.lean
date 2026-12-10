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
`B` by zero; its sparsity and norms, and the decomposition of `x` into its truncations to the
fibres of a map `ℓ : ι → ℕ`, are in `TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity`.

The block argument of compressive sensing sorts the coordinates of `x` by decreasing absolute
value and cuts them into consecutive blocks of at most `s` coordinates: the leading block carries
the `min s (card ι)` largest coordinates of `|x|` (all of them if there are fewer than `s`), and
every coordinate of a block is at most the average of `|x|` over the preceding block.
`EuclideanSpace.exists_decreasing_blocks` constructs the block index of every coordinate.

## Main results

* `EuclideanSpace.exists_decreasing_blocks`: the decomposition into blocks of decreasing absolute
  value.
* `EuclideanSpace.sum_norm_toLp_indicator_succ_le`,
  `EuclideanSpace.restrictedL1Norm_le_sqrt_mul_norm_toLp_indicator`: the norm estimates of the
  block argument, `∑ₖ ‖x_{Bₖ₊₁}‖ ≤ ‖x‖₁ / √s` and `‖x_S‖₁ ≤ √s ‖x_{B₀}‖` for `#S ≤ s`.
* `EuclideanSpace.sum_norm_toLp_indicator_succ_le_add`: the sharpened estimate
  `∑ₖ ‖x_{Bₖ₊₁}‖ ≤ ‖x_{B₀ᶜ}‖₁ / √s + ‖x_{B₀}‖ / 4`, by square-root lifting.
* `EuclideanSpace.restrictedL1Norm_le_restrictedL1Norm_block_zero`: `‖x_S‖₁ ≤ ‖x_{B₀}‖₁` for
  `#S ≤ s`.
* `EuclideanSpace.exists_add_sum_eq_sparse`: the blocks of the coordinates off a set `S`,
  `x = u + ∑ₖ wₖ` with `u` carrying `x_S` and the first block, and `√t ∑ₖ ‖wₖ‖ ≤ ‖x_{Sᶜ}‖₁`.

## References

* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, proof of Prop 7.11 (p. 204).
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, proofs of Thm 6.9 (p. 141) and Thm 6.13 (p. 144).

The block construction and the two block estimates are adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Nonparametric/SparseRecovery/Nullspace.lean`
(`exists_decreasing_blocks`, `sum_le_sum_filter_eq_zero_of_decreasing_blocks` and steps of the
proof of `hasNullspaceProperty_of_hasRestrictedIsometry`), restated for an arbitrary finite index
type and for truncations instead of block vectors. The sharpened estimate is adapted from
`sum_norm_blockVector_succ_le` in `CKSD/Nonparametric/SparseRecovery/Robust.lean`, with the block
maxima as the only auxiliary sequence.
-/

public section

noncomputable section

open Finset

namespace EuclideanSpace

variable {ι : Type*}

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
        have hj : ℓ j = k + 1 := (mem_filter_univ j).1 hj
        rw [← hfull k ⟨j, by omega⟩, ← nsmul_eq_mul, restrictedL1Norm_def]
        refine card_nsmul_le_sum {i | ℓ i = k} _ _ fun i hi ↦ hcmp j i ?_
        rw [(mem_filter_univ i).1 hi, hj]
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
      ((x.restrictedL1Norm_le_sqrt_card_mul_norm_toLp_indicator _).trans (by rw [hfull h]))
    rw [mem_filter_univ] at hi hj
    omega
  · -- The first block is everything, so `‖x_S‖₁ ≤ √#S ‖x_S‖ ≤ √s ‖x‖`.
    push Not at h
    rw [filter_true_of_mem fun j _ ↦ Nat.le_zero.1 (h j), coe_univ, Set.indicator_univ,
      WithLp.toLp_ofLp]
    exact (x.restrictedL1Norm_le_sqrt_card_mul_norm S).trans (by gcongr)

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
          rw [mem_coe, mem_filter_univ] at hj
          rw [mem_coe, mem_Ico]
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
        · rw [mem_coe, mem_filter_univ]
          simp only [ℓ, r, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          rw [add_comm (k * s), Nat.add_mul_div_right _ _ hs,
            Nat.div_eq_of_lt t.isLt, zero_add]
        · simpa [Fin.ext_iff] using congrArg Fin.val (σ.injective (e.symm.injective h))

/-- **The later blocks, sharpened** (Foucart–Rauhut, proof of Thm 6.13). For `s > 0`, let `ℓ` cut
the coordinates of `x` into blocks decreasing in `|x|`, every block followed by a nonempty block
having exactly `s` coordinates. Then the truncations of `x` to the blocks `1, …, N` have norms
summing to at most `‖x_{B₀ᶜ}‖₁ / √s + ‖x_{B₀}‖ / 4`, where `B₀` is the first block. -/
theorem sum_norm_toLp_indicator_succ_le_add (x : EuclideanSpace ℝ ι) [Fintype ι] {s : ℕ}
    (hs : 0 < s) {ℓ : ι → ℕ} (hcmp : ∀ i j, ℓ j < ℓ i → |x i| ≤ |x j|)
    (hfull : ∀ k, (∃ i, k < ℓ i) → #{j | ℓ j = k} = s) (N : ℕ) :
    ∑ k ∈ range N, ‖WithLp.toLp 2 (((({j | ℓ j = k + 1} : Finset ι)) : Set ι).indicator
      (WithLp.ofLp x))‖ ≤
      (x.restrictedL1Norm univ - x.restrictedL1Norm {j | ℓ j = 0}) / √(s : ℝ) +
        ‖WithLp.toLp 2 (((({j | ℓ j = 0} : Finset ι)) : Set ι).indicator (WithLp.ofLp x))‖ /
          4 := by
  have hq : 0 < √(s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hs)
  -- `mx k` is the largest coordinate of `|x|` on block `k`, and `0` on an empty block.
  set mx : ℕ → ℝ := fun k ↦ ((({j | ℓ j = k} : Finset ι)).sup fun j ↦ ‖x j‖₊ : NNReal)
  have hle (k : ℕ) (j : ι) (hj : ℓ j = k) : |x j| ≤ mx k := by
    simpa using NNReal.coe_le_coe.2 (le_sup (f := fun j ↦ ‖x j‖₊) (mem_filter_univ j |>.2 hj))
  have hge (k : ℕ) (j : ι) (hj : ℓ j = k) : mx (k + 1) ≤ |x j| := by
    have h : (({j | ℓ j = k + 1} : Finset ι)).sup (fun j ↦ ‖x j‖₊) ≤ ‖x j‖₊ :=
      Finset.sup_le fun i hi ↦ by
        have := hcmp i j (by rw [(mem_filter_univ i).1 hi, hj]; omega)
        rwa [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    simpa using NNReal.coe_le_coe.2 h
  have hzero (k : ℕ) (hk : #{j | ℓ j = k} < s) : mx (k + 1) = 0 := by
    have : ({j | ℓ j = k + 1} : Finset ι) = ∅ :=
      filter_eq_empty_iff.2 fun i _ hi ↦ hk.ne (hfull k ⟨i, by omega⟩)
    simp [mx, this]
  have hmono (k : ℕ) : mx (k + 1) ≤ mx k := by
    rcases lt_or_ge #{j | ℓ j = k} s with h | h
    · rw [hzero k h]; exact NNReal.coe_nonneg _
    · obtain ⟨j, hj⟩ := card_pos.1 (hs.trans_le h)
      exact (hge k j ((mem_filter_univ j).1 hj)).trans (hle k j ((mem_filter_univ j).1 hj))
  -- The first drop is at most `‖x_{B₀}‖ / √s`.
  have h1 : √(s : ℝ) * mx 1 ≤ ‖WithLp.toLp 2 (((({j | ℓ j = 0} : Finset ι)) : Set ι).indicator
      (WithLp.ofLp x))‖ := by
    rcases lt_or_ge #{j | ℓ j = 0} s with h | h
    · rw [hzero 0 h, mul_zero]; exact norm_nonneg _
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_toLp_indicator, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc (s : ℝ) * mx 1 ^ 2 ≤ #{j | ℓ j = 0} • mx 1 ^ 2 := by rw [nsmul_eq_mul]; gcongr
      _ ≤ _ := card_nsmul_le_sum _ _ _ fun j hj ↦ by
        rw [← sq_abs (x j)]
        exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (hge 0 j ((mem_filter_univ j).1 hj)) 2
  -- The blocks `0, …, N` have `ℓ¹` norms summing to at most `‖x‖₁`.
  have hL : ∑ k ∈ range N, x.restrictedL1Norm {j | ℓ j = k + 1} ≤
      x.restrictedL1Norm univ - x.restrictedL1Norm {j | ℓ j = 0} := by
    have h : ∑ k ∈ range (N + 1), x.restrictedL1Norm {j | ℓ j = k} ≤ x.restrictedL1Norm univ := by
      simp only [restrictedL1Norm_def]
      exact sum_fiberwise_le_sum_of_sum_fiber_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [sum_range_succ'] at h
    linarith
  calc _ ≤ ∑ k ∈ range N, (x.restrictedL1Norm {j | ℓ j = k + 1} / √(s : ℝ) +
        √(s : ℝ) / 4 * (mx (k + 1) - mx (k + 1 + 1))) :=
        sum_le_sum fun k _ ↦ x.norm_toLp_indicator_le_div_sqrt_add hs (hmono (k + 1))
          (fun j hj ↦ ⟨hge _ j ((mem_filter_univ j).1 hj), hle _ j ((mem_filter_univ j).1 hj)⟩)
          fun h ↦ (hzero (k + 1) h).le
    _ = (∑ k ∈ range N, x.restrictedL1Norm {j | ℓ j = k + 1}) / √(s : ℝ) +
        √(s : ℝ) / 4 * (mx 1 - mx (N + 1)) := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_range_sub' (fun k ↦ mx (k + 1))]
    _ ≤ _ := by
      nlinarith [div_le_div_of_nonneg_right hL hq.le, show 0 ≤ mx (N + 1) from NNReal.coe_nonneg _]

/-- **The leading block dominates.** Let `ℓ` cut the coordinates of `x` into blocks decreasing
in `|x|`, the first block having exactly `s` coordinates if another block is nonempty. Then
`‖x_S‖₁ ≤ ‖x_{B₀}‖₁` for every set `S` of at most `s` coordinates, where `B₀` is the first
block. -/
theorem restrictedL1Norm_le_restrictedL1Norm_block_zero (x : EuclideanSpace ℝ ι) [Fintype ι]
    {s : ℕ}
    {ℓ : ι → ℕ} (hcmp : ∀ i j, ℓ j < ℓ i → |x i| ≤ |x j|)
    (hfull : (∃ i, 0 < ℓ i) → #{j | ℓ j = 0} = s) {S : Finset ι} (hS : #S ≤ s) :
    x.restrictedL1Norm S ≤ x.restrictedL1Norm {j | ℓ j = 0} := by
  by_cases h : ∃ i, 0 < ℓ i
  · refine x.restrictedL1Norm_le_of_card_le (hfull h ▸ hS) fun i hi j hj ↦ hcmp j i ?_
    rw [mem_filter_univ] at hi hj
    omega
  · push Not at h
    rw [filter_true_of_mem fun j _ ↦ Nat.le_zero.1 (h j)]
    exact x.restrictedL1Norm_mono (subset_univ S)

/-- **Blocks off a set of coordinates.** For `t > 0` and a set `S` of coordinates, `x` is the sum
`u + ∑ₖ wₖ` of a `(#S + t)`-sparse vector `u` with `‖x_S‖ ≤ ‖u‖` and `t`-sparse vectors `wₖ`
with `√t ∑ₖ ‖wₖ‖ ≤ ‖x_{Sᶜ}‖₁`. The coordinates off `S` are cut into blocks of `t` coordinates
of decreasing absolute value; `u` is the truncation of `x` to `S` and the first block, and the
`wₖ` are the truncations to the later blocks. -/
theorem exists_add_sum_eq_sparse [DecidableEq ι] [Fintype ι] (x : EuclideanSpace ℝ ι)
    (S : Finset ι) {t : ℕ} (ht : 0 < t) :
    ∃ (u : EuclideanSpace ℝ ι) (w : ℕ → EuclideanSpace ℝ ι),
      u + ∑ k ∈ range (Fintype.card ι), w k = x ∧ hammingNorm (WithLp.ofLp u) ≤ #S + t ∧
      (∀ k, hammingNorm (WithLp.ofLp (w k)) ≤ t) ∧
      ‖WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp x))‖ ≤ ‖u‖ ∧
      √(t : ℝ) * ∑ k ∈ range (Fintype.card ι), ‖w k‖ ≤ x.restrictedL1Norm Sᶜ := by
  -- Cut `y = x_{Sᶜ}` into blocks of `t` coordinates of decreasing absolute value, and join the
  -- coordinates of `S` to the leading block.
  set y : EuclideanSpace ℝ ι := WithLp.toLp 2 (((Sᶜ : Finset ι) : Set ι).indicator
    (WithLp.ofLp x)) with hy_def
  obtain ⟨ℓ, hcmp, hcard, hfull, hℓ⟩ := y.exists_decreasing_blocks ht
  set ℓ' : ι → ℕ := fun j ↦ if j ∈ S then 0 else ℓ j
  set u : ℕ → EuclideanSpace ℝ ι := fun k ↦
    WithLp.toLp 2 (((({j | ℓ' j = k} : Finset ι)) : Set ι).indicator (WithLp.ofLp x))
  -- The later blocks of `x` are the later blocks of `y`.
  have hu_succ (k : ℕ) : u (k + 1) = WithLp.toLp 2
      (((({j | ℓ j = k + 1} : Finset ι)) : Set ι).indicator (WithLp.ofLp y)) := by
    ext j
    by_cases hj : j ∈ S <;> simp [u, y, ℓ', hj, Set.indicator_apply]
  refine ⟨u 0, fun k ↦ u (k + 1), ?_, ?_, fun k ↦ ?_, ?_, ?_⟩
  · rw [add_comm, ← sum_range_succ']
    refine x.sum_toLp_indicator_fiber fun j ↦ ?_
    simp only [ℓ']
    split_ifs
    · omega
    · exact (hℓ j).trans (Nat.lt_succ_self _)
  · refine (x.hammingNorm_toLp_indicator_le _).trans ?_
    calc #{j | ℓ' j = 0} ≤ #(S ∪ ({j | ℓ j = 0} : Finset ι)) := by
          refine card_le_card fun j hj ↦ ?_
          simp only [ℓ', mem_filter_univ] at hj
          split_ifs at hj with h <;> simp [h, hj]
      _ ≤ #S + #{j | ℓ j = 0} := card_union_le _ _
      _ ≤ #S + t := add_le_add le_rfl (hcard 0)
  · simp only [hu_succ]
    exact (y.hammingNorm_toLp_indicator_le _).trans (hcard (k + 1))
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_toLp_indicator, norm_sq_toLp_indicator]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by simp [ℓ', hj]) fun _ _ _ ↦ sq_nonneg _
  · have h := y.sum_norm_toLp_indicator_succ_le hcmp hcard hfull (Fintype.card ι)
    simp only [← hu_succ] at h
    rw [hy_def, restrictedL1Norm_toLp_indicator, univ_inter] at h
    rwa [le_div_iff₀' (Real.sqrt_pos.2 (Nat.cast_pos.2 ht))] at h

end EuclideanSpace
