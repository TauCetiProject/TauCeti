/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Cover
public import TauCeti.Combinatorics.Additive.GeneralizedProgression

import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Combinatorics.Additive.AvoidingSubset
import TauCeti.Combinatorics.Additive.MultiplesNearProgression
import TauCeti.Data.Int.Interval

/-!
# Weak elements of a symmetric progression

Let `Q` be a symmetric generalized arithmetic progression of rank `r` in a real seminormed space,
for instance the plane `ℂ`, and let `d` be the dimension of the span of its generators (so
`d ≤ r`, and `d ≤ 2` in the plane). Its *dispersion* is `D(Q) = #Q / #(Q ∩ B(0, 1))`, where
`B(0, ρ)` is the closed ball of radius `ρ`. Adjoining a new generator `z` with dimension `k` gives
`Q' = Q + {-k z, …, k z}`. The element `z` is *weak* when `Q'` is not much more dispersed than
`Q`: `D(Q') ≤ l D(Q)` for a small `l`.

This file proves Tao and Vu's Lemma 9.1: the weak elements have small metric entropy. In a space
of finite dimension `d` they have a `24`-net of at most
`1 + 2 · 4 ^ (d + 1) · 21 ^ d · 11 ^ r · (2 · 24 ^ r · 17 ^ d · l) ^ (d + 2) · D(Q) / (2 k + 1)`
points, provided `8 · 24 ^ r · 17 ^ d · l ≤ 2 k + 1`; in the plane this is their bound
`1 + O_r(l ^ 4 k⁻¹ D(Q))`. The factor `k⁻¹` is what makes the inverse Littlewood–Offord theorem
behind the polynomial lower bound for the least singular value of a random matrix give a net of
size `n ^ ((-1 / 2 + ε) n) p ^ (-n)` for the unit vectors whose random walks are concentrated with
probability at least `p`: there each coordinate outside a few exceptional ones is weak for a
progression of bounded rank and dimension `k = n ^ (1 / 2 - ε)`.

The first step, which needs no finite dimensionality, is that a weak element has many multiples
near `Q`: at least `(2 k + 1) / (2 · 24 ^ r · 17 ^ d · l) - 1` of the integers `j` with
`|j| ≤ 2 k` have `j z` within distance `2` of a point of `Q` (the hypothesis forces `l ≥ 0`). This
is a variant of estimate (26) in Tao and Vu's proof. There `Q` lies in `ℂ`, and estimate (26)
reads `#L ≫_r k / l` for the set `L` of integers `j` with `|j| ≤ 2 k` and `j z` within distance
`2` of the progression `2 Q` with doubled dimensions. The set counted here uses `Q` itself, which
is contained in `2 Q`, so its lower bound implies theirs. The second step, that the elements with
many multiples near `Q` have small metric entropy, is
`TauCeti.exists_finset_isCover_setOf_le_card_zsmul_near_symmetricGAP`.

## Main results

* `TauCeti.two_mul_add_one_le_mul_card_filter_add_one_of_symmetricGAP_card_div_le`: if
  `D(Q') ≤ l D(Q)`, then `2 k + 1 ≤ 2 · 24 ^ r · 17 ^ d · l · (#L + 1)`, where
  `L = {j ∈ [-2 k, 2 k] | ‖j z - q‖ ≤ 2 for some q ∈ Q}`.
* `TauCeti.exists_finset_isCover_setOf_symmetricGAP_card_div_le`: in a space of finite
  dimension `d`, if `0 ≤ l` and `8 · 24 ^ r · 17 ^ d · l ≤ 2 k + 1`, the weak elements have a
  `24`-net `Y` with `#Y ≤ 1 + 2 · 4 ^ (d + 1) · 21 ^ d · 11 ^ r · a ^ (d + 2) · D(Q) / (2 k + 1)`,
  where `a = 2 · 24 ^ r · 17 ^ d · l`.

## Implementation notes

The proof follows Tao and Vu. Let `H` be the progression with the dimensions of `Q` divided by
`4` and `S = Q' ∩ B(0, 1)`. A maximal `2`-separated subset `W` of `H` covers `H` at radius `2`,
and its translates of `S` are disjoint, so `#W #S ≤ #(H + S)`
(`Finset.exists_isCover_card_mul_card_le_card_add`). The pigeonhole principle for differences
(`Metric.IsCover.card_le_card_filter_norm_le_mul_card`, then
`Finset.card_le_mul_card_filter_norm_le_of_subset_closedBall_of_subset_submodule` for the span of
the generators)
gives `#Q ≤ 12 ^ r 17 ^ d #W #(Q ∩ B(0, 1))`. Tao and Vu take a `1`-net of `Q / 2` and refine it
to a `2`-net; covering `Q / 4` directly avoids the refinement. A greedy choice gives
`J ⊆ [-k, k]` with `2 k + 1 ≤ #J (#L + 1)` such that the differences of distinct elements of `J`
avoid `L`. The sums `j z + y` with `j ∈ J` and `y ∈ H + S` are then pairwise distinct and lie in
`Q' + Q'`, whose cardinality is at most `2 ^ (r + 1) #Q'` by the doubling property. Comparing the
two bounds with `D(Q') ≤ l D(Q)` gives `#J ≤ 2 · 24 ^ r · 17 ^ d · l`.

For the metric entropy, the first step shows that every weak element has at least
`m = ⌈(2 k + 1) / a⌉ - 1` multiples near `Q`, where `a = 2 · 24 ^ r · 17 ^ d · l` and
`m ≥ 3` by the hypothesis on `l`. The second step then gives a `24`-net of at most
`1 + 21 ^ d 11 ^ r I ^ (d + 1) D(Q) / m` points with `I = ⌊4 k / (m - 1)⌋`, and both `m` and
`m - 1` are at least `(2 k + 1) / (2 a)`, so `I ≤ 4 a`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, Lemma 9.1 and its proof.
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
  set V := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  set H := symmetricGAP v fun i ↦ N i / 4
  set D := {x ∈ H - H | ‖x‖ ≤ 2 * ((2 : ℝ≥0) : ℝ)}
  have hsub : D - D ⊆ symmetricGAP v N := by
    refine (sub_subset_sub (filter_subset _ _) (filter_subset _ _)).trans ?_
    rw [symmetricGAP_sub, symmetricGAP_sub]
    exact symmetricGAP_mono v fun i ↦ by simp only [Pi.add_apply]; omega
  have hDV : (D : Set E) ⊆ V := fun x hx ↦ by
    have hx' := (mem_filter.1 (mem_coe.1 hx)).1
    rw [symmetricGAP_sub] at hx'
    obtain ⟨n, -, rfl⟩ := mem_symmetricGAP.1 hx'
    exact Submodule.sum_mem _ fun i _ ↦ zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have hD : (D : Set E) ⊆ closedBall 0 (2 * 2 : ℝ≥0) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]
    exact (mem_filter.1 (mem_coe.1 hx)).2.trans_eq (by norm_num)
  have h := card_le_mul_card_filter_norm_le_of_subset_closedBall_of_subset_submodule
    (r := 2⁻¹) (by norm_num) hD hDV V.zero_mem
  have h17 : 1 + 2 * ((2 * 2 : ℝ≥0) : ℝ) / ((2⁻¹ : ℝ≥0) : ℝ) = 17 := by norm_num
  have h1 : 2 * ((2⁻¹ : ℝ≥0) : ℝ) = 1 := by norm_num
  rw [h17, h1] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mod_cast card_le_card (filter_subset_filter _ hsub)) (by positivity))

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
    fun x hx ↦ (hS x hx).trans_eq NNReal.coe_one.symm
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
`2 k + 1 ≤ 2 · 24 ^ r · 17 ^ d · l · (#L + 1)`. Tao and Vu count the integers `j` with `|j| ≤ 2 k`
and `j z` within distance `2` of the progression `2 Q` with doubled dimensions. Since `Q ⊆ 2 Q`,
their set of integers contains `L`, so this lower bound on `#L` implies theirs. -/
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
  have h24 : (24 : ℝ) = 2 * 12 := by norm_num
  have hJ' : (#J : ℝ) ≤ 2 * 24 ^ Fintype.card ι * 17 ^ d * l := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hHS hB)
    calc (#J : ℝ) * (#(H + S) * #B) = #J * #(H + S) * #B := by ring
      _ ≤ 2 ^ (Fintype.card ι + 1) * #(Q + P) * #B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJHS) hB.le
      _ ≤ 2 ^ (Fintype.card ι + 1) * (l * (#Q * #S)) := by rw [mul_assoc, ← mul_assoc l]; gcongr
      _ ≤ 2 ^ (Fintype.card ι + 1) * (l * (12 ^ Fintype.card ι * 17 ^ d * #(H + S) * #B)) := by
        gcongr
      _ = 2 * 24 ^ Fintype.card ι * 17 ^ d * l * (#(H + S) * #B) := by
        rw [h24, mul_pow, pow_succ]
        ring
  calc (2 * k + 1 : ℝ) ≤ #J * (#L + 1) := by
        exact_mod_cast (Int.card_Icc_neg_natCast_natCast k).symm.trans_le hJcard
    _ ≤ 2 * 24 ^ Fintype.card ι * 17 ^ d * l * (#L + 1) := by gcongr

/-- The arithmetic of the multiplicity threshold in Lemma 9.1: for `a > 0` and `4 a ≤ 2 k + 1`,
the number `m = ⌈(2 k + 1) / a⌉ - 1` satisfies `1 < m`, `(2 k + 1) / (2 a) ≤ m - 1` and
`⌊4 k / (m - 1)⌋ ≤ 4 a`. -/
private theorem natCeil_div_sub_one_bounds {a : ℝ} (ha : 0 < a) {k : ℕ}
    (hka : 4 * a ≤ 2 * k + 1) :
    1 < ⌈(2 * k + 1) / a⌉₊ - 1 ∧ (2 * k + 1) / (2 * a) ≤ ((⌈(2 * k + 1) / a⌉₊ - 1 - 1 : ℕ) : ℝ) ∧
      ((4 * k / (⌈(2 * k + 1) / a⌉₊ - 1 - 1) : ℕ) : ℝ) ≤ 4 * a := by
  have h4 : 4 ≤ (2 * k + 1) / a := by
    rw [le_div_iff₀ ha]
    linarith
  have hceil : (2 * k + 1) / a ≤ ⌈(2 * k + 1) / a⌉₊ := Nat.le_ceil _
  have hm4 : 4 ≤ ⌈(2 * k + 1) / a⌉₊ := by exact_mod_cast h4.trans hceil
  have hm1 : (2 * k + 1) / (2 * a) ≤ ((⌈(2 * k + 1) / a⌉₊ - 1 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have : (2 * k + 1) / (2 * a) = (2 * k + 1) / a / 2 := by ring
    push_cast
    linarith
  refine ⟨by omega, hm1, (Nat.cast_div_le).trans ?_⟩
  rw [div_le_iff₀ ((by positivity : (0 : ℝ) < (2 * k + 1) / (2 * a)).trans_le hm1)]
  calc ((4 * k : ℕ) : ℝ) ≤ 4 * a * ((2 * k + 1) / (2 * a)) := by
        rw [show 4 * a * ((2 * k + 1) / (2 * a)) = 2 * (2 * k + 1) by field_simp; ring]
        push_cast
        linarith
    _ ≤ _ := by gcongr

/-- A weak element `z`, with `D(Q + {-k z, …, k z}) ≤ l D(Q)`, has at least `⌈(2 k + 1) / a⌉ - 1`
multiples `j z` with `|j| ≤ 2 k` within distance `2` of `Q`, where `a = 2 · 24 ^ r · 17 ^ d · l`
and `d` is the dimension of the ambient space. -/
private theorem natCeil_div_sub_one_le_card_filter [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E) (N : ι → ℕ) (z : E) (k : ℕ) {l : ℝ}
    (hz : (#(symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k) : ℝ) /
        #{x ∈ symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) (fun _ ↦ k) | ‖x‖ ≤ 1} ≤
      l * (#(symmetricGAP v N) / #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1})) :
    ⌈(2 * k + 1) / (2 * 24 ^ Fintype.card ι * 17 ^ finrank ℝ E * l)⌉₊ - 1 ≤
      #{j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2} := by
  have h := two_mul_add_one_le_mul_card_filter_add_one_of_symmetricGAP_card_div_le v N z k hz
  have hspan : (17 : ℝ) ^ finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ 17 ^ finrank ℝ E :=
    pow_le_pow_right₀ (by norm_num) (Submodule.finrank_le _)
  rcases le_or_gt l 0 with hl | hl
  · -- For `l ≤ 0` the threshold is `⌈(2 k + 1) / a⌉ - 1 = 0`.
    rw [Nat.ceil_eq_zero.2 (div_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)), Nat.zero_sub]
    exact Nat.zero_le _
  refine Nat.sub_le_iff_le_add.2 (Nat.ceil_le.2 ((div_le_iff₀' (by positivity)).2 ?_))
  push_cast
  exact h.trans (by gcongr)

/-- **Weak elements of a progression have small metric entropy** (Tao–Vu, Lemma 9.1). Let `Q` be a
symmetric progression of rank `r` in a real seminormed space of finite dimension `d`, let `k` be a
natural number and let `0 ≤ l` with `8 · 24 ^ r · 17 ^ d · l ≤ 2 k + 1`. Call `z` *weak* if the
dispersion `#Q' / #(Q' ∩ B(0, 1))` of `Q' = Q + {-k z, …, k z}` is at most `l` times the dispersion
`D(Q) = #Q / #(Q ∩ B(0, 1))`, where `B(0, 1)` is the closed unit ball. The weak elements have a
`24`-net `Y` with `#Y ≤ 1 + 2 · 4 ^ (d + 1) · 21 ^ d · 11 ^ r · a ^ (d + 2) · D(Q) / (2 k + 1)`,
where `a = 2 · 24 ^ r · 17 ^ d · l`. In the plane, where `d = 2`, this is Tao and Vu's bound
`1 + O_r(l ^ 4 k⁻¹ D(Q))`. -/
theorem exists_finset_isCover_setOf_symmetricGAP_card_div_le [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : ι → E) (N : ι → ℕ) (k : ℕ) {l : ℝ} (hl₀ : 0 ≤ l)
    (hl : 8 * 24 ^ Fintype.card ι * 17 ^ finrank ℝ E * l ≤ 2 * k + 1) :
    ∃ Y : Finset E, IsCover 24 {z : E |
        (#(symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k) : ℝ) /
          #{x ∈ symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) (fun _ ↦ k) | ‖x‖ ≤ 1} ≤
        l * (#(symmetricGAP v N) / #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1})} (Y : Set E) ∧
      (#Y : ℝ) ≤ 1 + 2 * 4 ^ (finrank ℝ E + 1) * 21 ^ finrank ℝ E * 11 ^ Fintype.card ι *
        (2 * 24 ^ Fintype.card ι * 17 ^ finrank ℝ E * l) ^ (finrank ℝ E + 2) *
          #(symmetricGAP v N) / ((2 * k + 1) * #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1}) := by
  classical
  set r := Fintype.card ι
  set d := finrank ℝ E
  set Q := symmetricGAP v N
  set B := {x ∈ Q | ‖x‖ ≤ 1}
  set a : ℝ := 2 * 24 ^ r * 17 ^ d * l
  have hB : (0 : ℝ) < #B := by
    exact_mod_cast card_pos.2 ⟨0, mem_filter.2 ⟨zero_mem_symmetricGAP v N, by simp⟩⟩
  rcases hl₀.eq_or_lt with rfl | hl₀
  · -- For `l = 0` no element is weak, since every dispersion is positive.
    refine ⟨∅, Metric.IsCover.anti (fun z hz ↦ ?_) SetRel.IsCover.empty, by simp [a]⟩
    rw [Set.mem_ofPred_eq, zero_mul] at hz
    have h0 : (0 : E) ∈ Q + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k := by
      simpa using add_mem_add (zero_mem_symmetricGAP v N) (zero_mem_symmetricGAP _ _)
    have hpos : (0 : ℝ) < #(Q + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k) /
        #{x ∈ Q + symmetricGAP (fun _ : Unit ↦ z) (fun _ ↦ k) | ‖x‖ ≤ 1} :=
      div_pos (by exact_mod_cast card_pos.2 ⟨0, h0⟩)
        (by exact_mod_cast card_pos.2 ⟨0, mem_filter.2 ⟨h0, by simp⟩⟩)
    exact absurd hz hpos.not_ge
  -- Every weak element has at least `m = ⌈(2 k + 1) / a⌉ - 1 ≥ 2` multiples near `Q`, so the
  -- second half of the proof applies with this `m`.
  have ha : 0 < a := by positivity
  obtain ⟨hm, hm1, hI⟩ := natCeil_div_sub_one_bounds ha (k := k) (by linarith)
  set m := ⌈(2 * k + 1) / a⌉₊ - 1
  obtain ⟨Y, hY, hcard⟩ := exists_finset_isCover_setOf_le_card_zsmul_near_symmetricGAP v N k hm
  refine ⟨Y, hY.anti fun z hz ↦ natCeil_div_sub_one_le_card_filter v N z k hz,
    hcard.trans ?_⟩
  -- It remains to compare the bounds, using `(2 k + 1) / (2 a) ≤ m - 1 ≤ m` and `I ≤ 4 a`.
  have hmpos : (2 * k + 1) / (2 * a) ≤ m := hm1.trans (by exact_mod_cast Nat.sub_le m 1)
  gcongr 1 + ?_
  calc 21 ^ d * 11 ^ r * (((4 * k / (m - 1) : ℕ) : ℕ) : ℝ) ^ (d + 1) * #Q / (m * #B)
      ≤ 21 ^ d * 11 ^ r * (4 * a) ^ (d + 1) * #Q / ((2 * k + 1) / (2 * a) * #B) := by
        gcongr
    _ = 2 * 4 ^ (d + 1) * 21 ^ d * 11 ^ r * a ^ (d + 2) * #Q / ((2 * k + 1) * #B) := by
        field_simp
        rw [mul_pow, pow_succ a (d + 1)]
        ring

end TauCeti
