/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Combinatorics.Additive.GeneralizedProgression

import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Combinatorics.Additive.AvoidingSubset
import TauCeti.Data.Int.Interval

/-!
# Weak elements of a symmetric progression have many multiples near it

Let `Q` be a symmetric generalized arithmetic progression of rank `r` in a real seminormed space,
for instance the plane `ℂ`, and let `d` be the dimension of the span of its generators (so
`d ≤ r`, and `d ≤ 2` in the plane). Its *dispersion* is `D(Q) = #Q / #(Q ∩ B(0, 1))`, where
`B(0, ρ)` is the closed ball of radius `ρ`. Adjoining a new generator `z` with dimension `k` gives
`Q' = Q + {-k z, …, k z}`. The element `z` is *weak* when `Q'` is not much more dispersed than
`Q`: `D(Q') ≤ l D(Q)` for a small `l`.

This file proves that a weak element has many multiples near `Q`: at least
`(2 k + 1) / (2 · 24 ^ r · 17 ^ d · l) - 1` of the integers `j` with `|j| ≤ 2 k` have `j z`
within distance `2` of a point of `Q` (the hypothesis forces `l > 0`). This is a variant of
estimate (26) in Tao and Vu's proof that the weak elements have small metric entropy (Lemma 9.1
of their paper), which feeds the inverse Littlewood–Offord theorem behind the polynomial lower
bound for the least singular value of a random matrix. There `Q` lies in `ℂ`, and estimate (26)
reads `#L ≫_r k / l` for the set `L` of integers `j` with `|j| ≤ 2 k` and `j z` within distance
`2` of the progression `2 Q` with doubled dimensions. The set counted here uses `Q` itself, which
is contained in `2 Q`, so its lower bound implies theirs.

## Main results

* `TauCeti.two_mul_add_one_le_mul_card_filter_add_one_of_symmetricGAP_card_div_le`: if
  `D(Q') ≤ l D(Q)`, then `2 k + 1 ≤ 2 · 24 ^ r · 17 ^ d · l · (#L + 1)`, where
  `L = {j ∈ [-2 k, 2 k] | ‖j z - q‖ ≤ 2 for some q ∈ Q}`.

## Implementation notes

The proof follows Tao and Vu. Let `H` be the progression with the dimensions of `Q` divided by
`4` and `S = Q' ∩ B(0, 1)`. A maximal `2`-separated subset `W` of `H` covers `H` at radius `2`,
and its translates of `S` are disjoint, so `#W #S ≤ #(H + S)`
(`Finset.exists_isCover_card_mul_card_le_card_add`). The pigeonhole principle for differences
(`Metric.IsCover.card_le_card_filter_norm_le_mul_card`, then
`Finset.card_le_mul_card_filter_norm_le_of_subset_closedBall` inside the span of the generators)
gives `#Q ≤ 12 ^ r 17 ^ d #W #(Q ∩ B(0, 1))`. Tao and Vu take a `1`-net of `Q / 2` and refine it
to a `2`-net; covering `Q / 4` directly avoids the refinement. A greedy choice gives
`J ⊆ [-k, k]` with `2 k + 1 ≤ #J (#L + 1)` such that the differences of distinct elements of `J`
avoid `L`. The sums `j z + y` with `j ∈ J` and `y ∈ H + S` are then pairwise distinct and lie in
`Q' + Q'`, whose cardinality is at most `2 ^ (r + 1) #Q'` by the doubling property. Comparing the
two bounds with `D(Q') ≤ l D(Q)` gives `#J ≤ 2 · 24 ^ r · 17 ^ d · l`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, proof of Lemma 9.1, estimate (26).
-/

public section

open Finset Metric Module
open scoped NNReal Pointwise

namespace TauCeti

variable {E ι : Type*} [SeminormedAddCommGroup E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- The short differences of the progression `H` with the dimensions of `Q` divided by `4` number
at most `17 ^ d #(Q ∩ B(0, 1))`, where `d` is the dimension of the span of the generators: they lie
in that span, in a ball of radius `4` covered by `17 ^ d` balls of radius `1 / 2`, and their own
short differences lie in `Q ∩ B(0, 1)`. -/
private theorem card_filter_sub_le_mul_card_filter [NormedSpace ℝ E] (v : ι → E) (N : ι → ℕ) :
    (#{x ∈ symmetricGAP v (fun i ↦ N i / 4) - symmetricGAP v (fun i ↦ N i / 4) |
        ‖x‖ ≤ 2 * ((2 : ℝ≥0) : ℝ)} : ℝ) ≤
      17 ^ finrank ℝ (Submodule.span ℝ (Set.range v)) * #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1} := by
  classical
  set V := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  set H := symmetricGAP v fun i ↦ N i / 4
  set D := {x ∈ H - H | ‖x‖ ≤ 2 * ((2 : ℝ≥0) : ℝ)}
  have hsub : H - H - (H - H) ⊆ symmetricGAP v N := by
    rw [symmetricGAP_sub, symmetricGAP_sub]
    exact symmetricGAP_mono v fun i ↦ by simp only [Pi.add_apply]; omega
  have hDV : ∀ x ∈ D, x ∈ V := fun x hx ↦ by
    have hx' := (mem_filter.1 hx).1
    rw [symmetricGAP_sub] at hx'
    obtain ⟨n, -, rfl⟩ := mem_symmetricGAP.1 hx'
    exact Submodule.sum_mem _ fun i _ ↦ zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have h := card_le_mul_card_filter_norm_le_of_subset_closedBall (E := V)
    (A := D.subtype (· ∈ V)) (x := 0) (R := 2 * 2) (r := 2⁻¹) (by norm_num) fun x hx ↦ by
      simpa using (mem_filter.1 (mem_subtype.1 (mem_coe.1 hx))).2
  rw [card_subtype, filter_true_of_mem hDV] at h
  have hDD : #{y ∈ D.subtype (· ∈ V) - D.subtype (· ∈ V) | ‖y‖ ≤ 2 * ((2⁻¹ : ℝ≥0) : ℝ)} ≤
      #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1} := by
    refine card_le_card_of_injOn Subtype.val (fun y hy ↦ ?_) Subtype.val_injective.injOn
    obtain ⟨hy, hy1⟩ := mem_filter.1 (mem_coe.1 hy)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hy
    refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
    · rw [Submodule.coe_sub]
      exact hsub (sub_mem_sub (mem_filter.1 (mem_subtype.1 ha)).1
        (mem_filter.1 (mem_subtype.1 hb)).1)
    · exact (Submodule.norm_coe (a - b)).trans_le (hy1.trans_eq (by norm_num))
  refine h.trans ?_
  gcongr
  norm_num

/-- If every element of `S` has norm at most `1`, then
`#Q #S ≤ 12 ^ r 17 ^ d #(H + S) #(Q ∩ B(0, 1))`, where `H` is the progression with the dimensions
of `Q` divided by `4` and `d` is the dimension of the span of the generators. A maximal
`2`-separated subset `W` of `H` covers `H` at radius `2`, and its translates of `S` are disjoint,
so `#W #S ≤ #(H + S)`. -/
private theorem card_symmetricGAP_mul_card_le [NormedSpace ℝ E] (v : ι → E) (N : ι → ℕ)
    {S : Finset E} (hS : ∀ x ∈ S, ‖x‖ ≤ 1) :
    (#(symmetricGAP v N) * #S : ℝ) ≤ 12 ^ Fintype.card ι *
      17 ^ finrank ℝ (Submodule.span ℝ (Set.range v)) * #(symmetricGAP v (fun i ↦ N i / 4) + S) *
        #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1} := by
  set H := symmetricGAP v fun i ↦ N i / 4
  obtain ⟨W, -, hW, -, hWS⟩ := H.exists_isCover_card_mul_card_le_card_add (ρ := 1) (S := S)
    fun x hx ↦ by simpa using hS x hx
  rw [mul_one] at hW
  calc (#(symmetricGAP v N) * #S : ℝ) ≤ 12 ^ Fintype.card ι * #H * #S := by
        gcongr
        exact_mod_cast card_symmetricGAP_le_pow_mul_card_div v N (k := 4) (by norm_num)
    _ ≤ 12 ^ Fintype.card ι * (#{x ∈ H - H | ‖x‖ ≤ 2 * ((2 : ℝ≥0) : ℝ)} * #W) * #S := by
        gcongr
        rw [← Nat.cast_mul, Nat.cast_le]
        exact hW.card_le_card_filter_norm_le_mul_card
    _ ≤ 12 ^ Fintype.card ι * (17 ^ finrank ℝ (Submodule.span ℝ (Set.range v)) *
          #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1} * #W) * #S := by
        gcongr
        exact card_filter_sub_le_mul_card_filter v N
    _ = 12 ^ Fintype.card ι * 17 ^ finrank ℝ (Submodule.span ℝ (Set.range v)) * (#W * #S) *
          #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1} := by ring
    _ ≤ _ := by
        gcongr
        exact_mod_cast hWS

/-- Let `H` be the progression with the dimensions of `Q` divided by `4`, `Q' = Q + {-k z, …, k z}`
and `S = Q' ∩ B(0, 1)`. If `J ⊆ [-k, k]` and, for distinct `i, j ∈ J`, no point of `Q` lies
within distance `2` of `(i - j) z`, then the sums `j z + y` with `j ∈ J` and `y ∈ H + S` are
pairwise distinct and lie in `Q' + Q'`, which has at most `2 ^ (r + 1) #Q'` elements by the
doubling property. -/
private theorem card_mul_card_add_le_two_pow_mul_card (v : ι → E) (N : ι → ℕ) (z : E) (k : ℕ)
    {J : Finset ℤ} (hJ : J ⊆ Icc (-(k : ℤ)) k)
    (hJL : (J : Set ℤ).Pairwise fun i j ↦
      i - j ∉ {j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2}) :
    #J * #(symmetricGAP v (fun i ↦ N i / 4) +
        {x ∈ symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) (fun _ ↦ k) | ‖x‖ ≤ 1}) ≤
      2 ^ (Fintype.card ι + 1) *
        #(symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k) := by
  set Q := symmetricGAP v N
  set P := symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k
  set H := symmetricGAP v fun i ↦ N i / 4
  have hHQ : H ⊆ Q := symmetricGAP_mono v fun i ↦ Nat.div_le_self _ _
  have hHH : H - H ⊆ Q := by
    rw [symmetricGAP_sub]
    exact symmetricGAP_mono v fun i ↦ by simp only [Pi.add_apply]; omega
  have hdouble :=
    card_symmetricGAP_add_self_le (Sum.elim v fun _ : Unit ↦ z) (Sum.elim N fun _ ↦ k)
  rw [symmetricGAP_sumElim, Fintype.card_sum, Fintype.card_unit] at hdouble
  refine le_trans ?_ hdouble
  rw [← card_product]
  refine card_le_card_of_injOn (fun t ↦ t.1 • z + t.2) ?_ ?_
  · rintro ⟨j, y⟩ ht
    obtain ⟨hj, hy⟩ := mem_product.1 (mem_coe.1 ht)
    obtain ⟨w, hw, s, hs, rfl⟩ := mem_add.1 hy
    have hjP : j • z ∈ P := zsmul_mem_symmetricGAP _ (i := ()) (abs_le.2 (mem_Icc.1 (hJ hj)))
    rw [mem_coe]
    convert add_mem_add (add_mem_add (hHQ hw) hjP) (mem_filter.1 hs).1 using 1
    dsimp only
    abel
  rintro ⟨j, y⟩ ht ⟨j', y'⟩ ht' h
  obtain ⟨hj, hy⟩ := mem_product.1 (mem_coe.1 ht)
  obtain ⟨hj', hy'⟩ := mem_product.1 (mem_coe.1 ht')
  dsimp only at h
  by_cases hjj : j = j'
  · subst hjj
    rw [add_left_cancel h]
  -- Otherwise `(j - j') z` would be within `2` of the point `w' - w` of `Q`.
  obtain ⟨w, hw, s, hs, rfl⟩ := mem_add.1 hy
  obtain ⟨w', hw', s', hs', rfl⟩ := mem_add.1 hy'
  have hdiff : (j - j') • z - (w' - w) = s' - s := by
    have h' : j • z + (w + s) - (j' • z + (w' + s')) = 0 := sub_eq_zero.2 h
    rw [sub_smul, ← sub_eq_zero, ← h']
    abel
  have := mem_Icc.1 (hJ hj)
  have := mem_Icc.1 (hJ hj')
  refine (hJL (mem_coe.2 hj) (mem_coe.2 hj') hjj (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
    w' - w, hHH (sub_mem_sub hw' hw), ?_⟩)).elim
  rw [hdiff]
  calc ‖s' - s‖ ≤ ‖s'‖ + ‖s‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (mem_filter.1 hs').2 (mem_filter.1 hs).2
    _ = 2 := by norm_num

/-- **Weak elements have many multiples near the progression**, a variant of estimate (26) in Tao
and Vu's proof of their Lemma 9.1. Let `Q` be a symmetric progression of rank `r` in a real
seminormed space, let `d` be the dimension of the span of its generators, let
`Q' = Q + {-k z, …, k z}`, and suppose that the dispersion `#Q' / #(Q' ∩ B(0, 1))` of `Q'` is at
most `l` times the dispersion `#Q / #(Q ∩ B(0, 1))` of `Q`. Then the set `L` of integers `j` with
`|j| ≤ 2 k` and `‖j z - q‖ ≤ 2` for some `q ∈ Q` satisfies
`2 k + 1 ≤ 2 · 24 ^ r · 17 ^ d · l · (#L + 1)`. Tao and Vu count the integers `j` with `j z` near
the progression `2 Q` with doubled dimensions, a set containing `L`. -/
theorem two_mul_add_one_le_mul_card_filter_add_one_of_symmetricGAP_card_div_le [NormedSpace ℝ E]
    (v : ι → E) (N : ι → ℕ) (z : E) (k : ℕ) {l : ℝ}
    (hl : (#(symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k) : ℝ) /
        #{x ∈ symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) (fun _ ↦ k) | ‖x‖ ≤ 1} ≤
      l * (#(symmetricGAP v N) / #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1})) :
    (2 * k + 1 : ℝ) ≤ 2 * 24 ^ Fintype.card ι * 17 ^ finrank ℝ (Submodule.span ℝ (Set.range v)) *
      l * (#{j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2} + 1) := by
  classical
  set d := finrank ℝ (Submodule.span ℝ (Set.range v))
  set Q := symmetricGAP v N
  set P := symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k
  set H := symmetricGAP v fun i ↦ N i / 4
  set S := {x ∈ Q + P | ‖x‖ ≤ 1}
  set B := {x ∈ Q | ‖x‖ ≤ 1}
  set L := {j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ Q, ‖j • z - q‖ ≤ 2}
  -- The net bound `#Q #S ≤ 12 ^ r 17 ^ d #(H + S) #B`.
  have hQ : (#Q * #S : ℝ) ≤ 12 ^ Fintype.card ι * 17 ^ d * #(H + S) * #B :=
    card_symmetricGAP_mul_card_le v N fun x hx ↦ (mem_filter.1 hx).2
  -- A greedy choice of `J ⊆ [-k, k]` with `2 k + 1 ≤ #J (#L + 1)` such that the differences of
  -- distinct elements of `J` avoid `L`.
  have hLneg : ∀ j ∈ L, -j ∈ L := fun j hj ↦ by
    simp only [L, mem_filter, mem_Icc] at hj ⊢
    obtain ⟨⟨h₁, h₂⟩, q, hq, hjq⟩ := hj
    exact ⟨⟨by omega, by omega⟩, -q, neg_mem_symmetricGAP.2 hq,
      by rwa [neg_smul, neg_sub_neg, norm_sub_rev]⟩
  obtain ⟨J, hJ, hJL, hJcard⟩ :=
    (Icc (-(k : ℤ)) k).exists_subset_pairwise_sub_notMem_card_le L hLneg
  -- The translate count `#J #(H + S) ≤ 2 ^ (r + 1) #Q'`.
  have hJHS := card_mul_card_add_le_two_pow_mul_card v N z k hJ hJL
  -- Comparing with the hypothesis on the dispersions bounds `#J`.
  have h0S : (0 : E) ∈ S := mem_filter.2 ⟨by
    simpa using add_mem_add (zero_mem_symmetricGAP v N) (zero_mem_symmetricGAP (fun _ ↦ z) _),
    by simp⟩
  have hB : (0 : ℝ) < #B := by
    exact_mod_cast card_pos.2 ⟨0, mem_filter.2 ⟨zero_mem_symmetricGAP v N, by simp⟩⟩
  have hS : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨0, h0S⟩
  have hHS : (0 : ℝ) < #(H + S) := by
    exact_mod_cast card_pos.2 ⟨0, by simpa using add_mem_add (zero_mem_symmetricGAP v _) h0S⟩
  have hQ0 : (0 : ℝ) < #Q := by exact_mod_cast card_pos.2 ⟨0, zero_mem_symmetricGAP v N⟩
  have hl0 : 0 ≤ l :=
    nonneg_of_mul_nonneg_left ((div_nonneg (Nat.cast_nonneg _) hS.le).trans hl) (div_pos hQ0 hB)
  rw [← mul_div_assoc, div_le_div_iff₀ hS hB] at hl
  have hJ' : (#J : ℝ) ≤ 2 * 24 ^ Fintype.card ι * 17 ^ d * l := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hHS hB)
    calc (#J : ℝ) * (#(H + S) * #B) = #J * #(H + S) * #B := by ring
      _ ≤ 2 ^ (Fintype.card ι + 1) * #(Q + P) * #B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJHS) hB.le
      _ ≤ 2 ^ (Fintype.card ι + 1) * (l * (#Q * #S)) := by rw [mul_assoc, ← mul_assoc l]; gcongr
      _ ≤ 2 ^ (Fintype.card ι + 1) * (l * (12 ^ Fintype.card ι * 17 ^ d * #(H + S) * #B)) := by
        gcongr
      _ = 2 * 24 ^ Fintype.card ι * 17 ^ d * l * (#(H + S) * #B) := by
        rw [show (24 : ℝ) = 2 * 12 by norm_num, mul_pow, pow_succ]
        ring
  calc (2 * k + 1 : ℝ) ≤ #J * (#L + 1) := by
        exact_mod_cast (Int.card_Icc_neg_natCast_natCast k).symm.trans_le hJcard
    _ ≤ 2 * 24 ^ Fintype.card ι * 17 ^ d * l * (#L + 1) := by gcongr

end TauCeti
