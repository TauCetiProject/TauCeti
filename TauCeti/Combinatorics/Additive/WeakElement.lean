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
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Weak elements of a symmetric progression have many multiples near it

Let `Q` be a symmetric generalized arithmetic progression of rank `r` in a finite-dimensional
real normed space of dimension `d`, for instance the plane `ℂ` (`d = 2`). Its *dispersion* is
`D(Q) = #Q / #(Q ∩ B(0, 1))`, where `B(0, ρ)` is the closed ball of radius `ρ`. Adjoining a new
generator `z` with dimension `k` gives `Q' = Q + {-k z, …, k z}`. The element `z` is *weak* when
`Q'` is not much more dispersed than `Q`: `D(Q') ≤ l D(Q)` for a small `l`.

This file proves that a weak element has many multiples near `Q`: at least
`(2 k + 1) / (2 · 24 ^ r · 17 ^ d · l) - 1` of the integers `j` with `|j| ≤ 2 k` have `j z`
within distance `2` of a point of `Q` (the hypothesis forces `l > 0`). This is estimate (26) in
Tao and Vu's proof that the weak elements have small metric entropy (Lemma 9.1 of their paper),
which feeds the inverse Littlewood–Offord theorem behind the polynomial lower bound for the
least singular value of a random matrix. There `Q` lies in `ℂ` and the conclusion reads
`#L ≫_r k / l` for the set `L` of such `j`.

## Main results

* `TauCeti.two_mul_add_one_le_mul_card_filter_of_div_le`: if `D(Q') ≤ l D(Q)`, then
  `2 k + 1 ≤ 2 · 24 ^ r · 17 ^ d · l · (#L + 1)`, where
  `L = {j ∈ [-2 k, 2 k] | ‖j z - q‖ ≤ 2 for some q ∈ Q}`.

## Implementation notes

The proof follows Tao and Vu. A maximal `2`-separated subset `W` of the progression `H` with
the dimensions of `Q` divided by `4` covers `H` at radius `2`. The pigeonhole principle for
differences (`Metric.IsCover.card_le_card_filter_norm_le_mul_card`), applied twice, then gives
`#Q ≤ 12 ^ r 17 ^ d #W #(Q ∩ B(0, 1))`. Tao and Vu take a `1`-net of `Q / 2` and refine it to a
`2`-net; covering `Q / 4` directly avoids the refinement. A greedy choice gives `J ⊆ [-k, k]`
with `2 k + 1 ≤ #J (#L + 1)` whose differences avoid `L`. The sums `j z + w + s` with `j ∈ J`,
`w ∈ W` and `s ∈ Q' ∩ B(0, 1)` are then pairwise distinct and lie in `Q' + Q'`, whose
cardinality is at most `2 ^ (r + 1) #Q'` by the doubling property. Comparing the two bounds with
`D(Q') ≤ l D(Q)` gives `#J ≤ 2 · 24 ^ r · 17 ^ d · l`. Tao and Vu ask for `j z` to be close to
`2 Q`; the argument gives the stronger conclusion with `Q`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, proof of Lemma 9.1, estimate (26).
-/

public section

open Finset Metric Module
open scoped NNReal Pointwise

namespace TauCeti

variable {E ι : Type*} [SeminormedAddCommGroup E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- If `W` covers the progression `H` with the dimensions of `Q` divided by `4` at radius `2`, then
`#Q ≤ 12 ^ r 17 ^ d #W #(Q ∩ B(0, 1))`. -/
private theorem card_symmetricGAP_le_mul_card_mul_card_filter [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : ι → E) (N : ι → ℕ) {W : Finset E}
    (hW : IsCover 2 (symmetricGAP v (fun i ↦ N i / 4) : Set E) W) :
    (#(symmetricGAP v N) : ℝ) ≤
      12 ^ Fintype.card ι * 17 ^ finrank ℝ E * #W * #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1} := by
  set H := symmetricGAP v fun i ↦ N i / 4
  set D := {x ∈ H - H | ‖x‖ ≤ 2 * ((2 : ℝ≥0) : ℝ)}
  -- The short differences of `H` lie in a ball of radius `4`, covered by `17 ^ d` balls of
  -- radius `1 / 2`, and their own short differences lie in `Q ∩ B(0, 1)`.
  have hD : (#D : ℝ) ≤ 17 ^ finrank ℝ E * #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1} := by
    have h := card_le_mul_card_filter_norm_le_of_subset_closedBall (A := D) (x := 0)
      (R := 2 * 2) (r := 2⁻¹) (by norm_num) fun x hx ↦ by simpa using (mem_filter.1 hx).2
    have hsub : H - H - (H - H) ⊆ symmetricGAP v N := by
      rw [symmetricGAP_sub, symmetricGAP_sub]
      exact symmetricGAP_mono v fun i ↦ by simp only [Pi.add_apply]; omega
    have hDD : {y ∈ D - D | ‖y‖ ≤ 2 * ((2⁻¹ : ℝ≥0) : ℝ)} ⊆ {x ∈ symmetricGAP v N | ‖x‖ ≤ 1} :=
      fun y hy ↦ by
        obtain ⟨hy, hy1⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨hsub (sub_subset_sub (filter_subset _ _) (filter_subset _ _) hy),
          by simpa using hy1⟩
    refine h.trans ?_
    gcongr
    norm_num
  calc (#(symmetricGAP v N) : ℝ) ≤ 12 ^ Fintype.card ι * #H := by
        exact_mod_cast card_symmetricGAP_le_pow_mul_card_div v N (k := 4) (by norm_num)
    _ ≤ 12 ^ Fintype.card ι * (#D * #W) := by
        gcongr
        rw [← Nat.cast_mul, Nat.cast_le]
        exact hW.card_le_card_filter_norm_le_mul_card
    _ ≤ 12 ^ Fintype.card ι * (17 ^ finrank ℝ E * #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1} * #W) := by
        gcongr
    _ = _ := by ring

/-- Let `H` be the progression with the dimensions of `Q` divided by `4`, `Q' = Q + {-k z, …, k z}`
and `S = Q' ∩ B(0, 1)`. If `J ⊆ [-k, k]` and `(i - j) z` is farther than `2` from every point of
`Q` for distinct `i, j ∈ J`, then the sums `j z + y` with `j ∈ J` and `y ∈ H + S` are pairwise
distinct and lie in `Q' + Q'`, which has at most `2 ^ (r + 1) #Q'` elements by the doubling
property. -/
private theorem card_mul_card_add_le_two_pow_mul_card (v : ι → E) (N : ι → ℕ) (z : E) (k : ℕ)
    {J : Finset ℤ} (hJ : J ⊆ Icc (-(k : ℤ)) k)
    (hJL : (J : Set ℤ).Pairwise fun i j ↦ ∀ q ∈ symmetricGAP v N, 2 < ‖(i - j) • z - q‖) :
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
  have hdouble := card_symmetricGAP_smul_le_pow_mul_card (Sum.elim v fun _ : Unit ↦ z)
    (Sum.elim N fun _ ↦ k) (k := 2) one_le_two
  rw [two_nsmul, ← symmetricGAP_add, symmetricGAP_sumElim, Fintype.card_sum,
    Fintype.card_unit] at hdouble
  refine le_trans ?_ hdouble
  rw [← card_product]
  refine card_le_card_of_injOn (fun t ↦ t.1 • z + t.2) ?_ ?_
  · rintro ⟨j, y⟩ ht
    obtain ⟨hj, hy⟩ := mem_product.1 ht
    obtain ⟨w, hw, s, hs, rfl⟩ := mem_add.1 hy
    have hjP : j • z ∈ P := zsmul_mem_symmetricGAP _ (i := ()) (abs_le.2 (mem_Icc.1 (hJ hj)))
    rw [mem_coe]
    convert add_mem_add (add_mem_add (hHQ hw) hjP) (mem_filter.1 hs).1 using 1
    dsimp only
    abel
  rintro ⟨j, y⟩ ht ⟨j', y'⟩ ht' h
  obtain ⟨hj, hy⟩ := mem_product.1 ht
  obtain ⟨hj', hy'⟩ := mem_product.1 ht'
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
  refine absurd ?_ (hJL hj hj' hjj (w' - w) (hHH (sub_mem_sub hw' hw))).not_ge
  rw [hdiff]
  calc ‖s' - s‖ ≤ ‖s'‖ + ‖s‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (mem_filter.1 hs').2 (mem_filter.1 hs).2
    _ = 2 := by norm_num

/-- The arithmetic of the last step: from `a b s ≤ 2 ^ (r + 1) q'`, `q' / s ≤ l (q / c)` and
`q ≤ 12 ^ r 17 ^ d b c` with `s, c, q > 0` and `q' ≥ 0`, it follows that
`a ≤ 2 · 24 ^ r · 17 ^ d · l`. -/
private theorem le_mul_of_mul_le_of_div_le_mul_div {a b s c q q' l : ℝ} {r d : ℕ}
    (hs : 0 < s) (hc : 0 < c) (hq : 0 < q) (hq' : 0 ≤ q') (h₁ : a * (b * s) ≤ 2 ^ (r + 1) * q')
    (hl : q' / s ≤ l * (q / c)) (hQ : q ≤ 12 ^ r * 17 ^ d * b * c) :
    a ≤ 2 * 24 ^ r * 17 ^ d * l := by
  have hb : 0 < b := by
    by_contra! h
    have : 12 ^ r * 17 ^ d * b * c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) hc.le
    linarith
  have hl0 : 0 ≤ l := by
    by_contra! h
    have h₂ := mul_neg_of_neg_of_pos h (div_pos hq hc)
    have h₃ : 0 ≤ q' / s := by positivity
    linarith
  rw [div_le_iff₀ hs] at hl
  have hl' : q' * c ≤ l * q * s :=
    calc q' * c ≤ l * (q / c) * s * c := by gcongr
      _ = l * q * s := by field_simp
  have h24 : (24 : ℝ) ^ r = 2 ^ r * 12 ^ r := by
    rw [← mul_pow]
    norm_num
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < b * s * c)
  calc a * (b * s * c) = a * (b * s) * c := by ring
    _ ≤ 2 ^ (r + 1) * q' * c := by gcongr
    _ ≤ 2 ^ (r + 1) * (l * q * s) := by rw [mul_assoc]; gcongr
    _ ≤ 2 ^ (r + 1) * (l * (12 ^ r * 17 ^ d * b * c) * s) := by gcongr
    _ = 2 * 24 ^ r * 17 ^ d * l * (b * s * c) := by
      rw [h24, pow_succ]
      ring

/-- **Weak elements have many multiples near the progression** (Tao–Vu, estimate (26) in the
proof of Lemma 9.1). Let `Q` be a symmetric progression of rank `r` in a real normed space of
finite dimension `d`, let `Q' = Q + {-k z, …, k z}`, and suppose that the dispersion
`#Q' / #(Q' ∩ B(0, 1))` of `Q'` is at most `l` times the dispersion `#Q / #(Q ∩ B(0, 1))` of `Q`.
Then the set `L` of integers `j` with `|j| ≤ 2 k` and `‖j z - q‖ ≤ 2` for some `q ∈ Q` satisfies
`2 k + 1 ≤ 2 · 24 ^ r · 17 ^ d · l · (#L + 1)`. -/
theorem two_mul_add_one_le_mul_card_filter_of_div_le [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E) (N : ι → ℕ) (z : E) (k : ℕ) {l : ℝ}
    (hl : (#(symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k) : ℝ) /
        #{x ∈ symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) (fun _ ↦ k) | ‖x‖ ≤ 1} ≤
      l * (#(symmetricGAP v N) / #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1})) :
    (2 * k + 1 : ℝ) ≤ 2 * 24 ^ Fintype.card ι * 17 ^ finrank ℝ E * l *
      (#{j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2} + 1) := by
  classical
  -- A maximal `2`-separated subset `W` of the progression `H` with the dimensions of `Q`
  -- divided by `4` covers `H` at radius `2`, so `#Q ≤ 12 ^ r 17 ^ d #W #B`.
  obtain ⟨W, hWH, hWcov, hWsep, -⟩ := exists_finset_isCover_isSeparated_card_eq_packingNumber
    (ε := 2) ((packingNumber_le_encard_self ((symmetricGAP v fun i ↦ N i / 4 : Finset E) :
      Set E)).trans_lt (finite_toSet _).encard_lt_top).ne
  rw [coe_subset] at hWH
  have hQ := card_symmetricGAP_le_mul_card_mul_card_filter v N hWcov
  set Q := symmetricGAP v N
  set P := symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k
  set S := {x ∈ Q + P | ‖x‖ ≤ 1}
  set B := {x ∈ Q | ‖x‖ ≤ 1}
  set L := {j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ Q, ‖j • z - q‖ ≤ 2}
  -- A greedy choice of `J ⊆ [-k, k]` with `2 k + 1 ≤ #J (#L + 1)` whose differences avoid `L`.
  have hLneg : ∀ j ∈ L, -j ∈ L := fun j hj ↦ by
    simp only [L, mem_filter, mem_Icc] at hj ⊢
    obtain ⟨⟨h₁, h₂⟩, q, hq, hjq⟩ := hj
    exact ⟨⟨by omega, by omega⟩, -q, neg_mem_symmetricGAP.2 hq,
      by rwa [neg_smul, neg_sub_neg, norm_sub_rev]⟩
  obtain ⟨J, hJ, hJL, hJcard⟩ :=
    (Icc (-(k : ℤ)) k).exists_subset_pairwise_sub_notMem_card_le L hLneg
  -- The sums `j z + w + s` with `j ∈ J`, `w ∈ W` and `s ∈ S` are pairwise distinct and lie in
  -- `Q' + Q'`, which has at most `2 ^ (r + 1) #Q'` elements by the doubling property.
  have hWsep' : IsSeparated (2 * 1 : ℝ≥0) (W : Set E) := by rwa [mul_one]
  have hJWS : #J * (#W * #S) ≤ 2 ^ (Fintype.card ι + 1) * #(Q + P) := by
    rw [← hWsep'.card_add_eq_mul_card fun x hx ↦ by simpa using (mem_filter.1 hx).2]
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card (add_subset_add_right hWH)))
      (card_mul_card_add_le_two_pow_mul_card v N z k hJ fun i hi j hj hij q hq ↦ ?_)
    refine lt_of_not_ge fun h ↦ hJL hi hj hij (mem_filter.2 ⟨mem_Icc.2 ?_, q, hq, h⟩)
    have := mem_Icc.1 (hJ hi)
    have := mem_Icc.1 (hJ hj)
    constructor <;> omega
  -- Comparing with the hypothesis on the dispersions bounds `#J`.
  have hB : (0 : ℝ) < #B := by
    exact_mod_cast card_pos.2 ⟨0, mem_filter.2 ⟨zero_mem_symmetricGAP v N, by simp⟩⟩
  have hS : (0 : ℝ) < #S := by
    refine Nat.cast_pos.2 (card_pos.2 ⟨0, mem_filter.2 ⟨?_, by simp⟩⟩)
    simpa using add_mem_add (zero_mem_symmetricGAP v N) (zero_mem_symmetricGAP (fun _ ↦ z) _)
  have hJ' := le_mul_of_mul_le_of_div_le_mul_div (a := #J) hS hB
    (by exact_mod_cast card_pos.2 ⟨0, zero_mem_symmetricGAP v N⟩) (Nat.cast_nonneg _)
    (by exact_mod_cast hJWS) hl hQ
  have hIcc : #(Icc (-(k : ℤ)) k) = 2 * k + 1 := by
    rw [Int.card_Icc]
    omega
  calc (2 * k + 1 : ℝ) = #(Icc (-(k : ℤ)) k) := by rw [hIcc]; push_cast; ring
    _ ≤ #J * (#L + 1) := by exact_mod_cast hJcard
    _ ≤ 2 * 24 ^ Fintype.card ι * 17 ^ finrank ℝ E * l * (#L + 1) := by gcongr

end TauCeti
