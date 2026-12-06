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

import TauCeti.Algebra.Order.Group.SmallestGap
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Elements with many multiples near a progression have small metric entropy

Let `Q` be a symmetric generalized arithmetic progression of rank `r` in a real seminormed space
`E` of finite dimension `d`, for instance the plane `ℂ`, where `d = 2`. Its *dispersion* is
`D(Q) = #Q / #(Q ∩ B(0, 1))`, where `B(0, ρ)` is the closed ball of radius `ρ`. For a point `z`
and a natural number `k`, let `L(z)` be the set of integers `j` with `|j| ≤ 2 k` such that `j z`
lies within distance `2` of a point of `Q`. This file proves that the points `z` for which `L(z)`
has at least `m ≥ 2` elements form a set of small metric entropy: it has a `24`-net of at most
`1 + 21 ^ d 11 ^ r I ^ (d + 1) D(Q) / m` points, where `I = ⌊4 k / (m - 1)⌋`.

This is the second half of Tao and Vu's proof that the weak elements of a progression have small
metric entropy (Lemma 9.1 of their paper on the circular law), which feeds their inverse
Littlewood–Offord theorem behind the polynomial lower bound for the least singular value of a
random matrix. The first half of their proof, estimate (26), shows that every weak element `z`
(one with `D(Q + {-k z, …, k z}) < l D(Q)`) has `≫_r k / l` multiples `j z` with `|j| ≤ 2 k`
within distance `2` of the progression `2 Q` with doubled dimensions, and a variant of their
argument gives the same count near `Q` itself. With `m ≍ k / l`, the bound here becomes their
`1 + O_r(l ^ 4 k⁻¹ D(Q))` in the plane. Their count near `2 Q` is the case of the progression
`2 Q`, whose dispersion is at most `2 ^ r D(Q)`.

## Main results

* `TauCeti.exists_finset_isCover_setOf_le_card_zsmul_near_symmetricGAP`: if `1 < m`, the set of
  points `z` with `m ≤ #L(z)` has a `24`-net `Y` with
  `#Y ≤ 1 + 21 ^ d 11 ^ r I ^ (d + 1) #Q / (m #(Q ∩ B(0, 1)))`.

## Implementation notes

The proof follows Tao and Vu. Choose the least radius `R₀` among `10 · 2 ^ t`, `t ∈ ℕ`, such that
`#(11 Q) < m #(10 Q ∩ B(0, R₀))`, or such that `10 Q ⊆ B(0, R₀)`. Tao and Vu take `R₀` minimal
among all radii; the dyadic choice gives the same estimates up to constants, and the second
alternative makes `R₀` exist for every `m`. If `‖z‖ > 2 R₀ + 4` and `#L(z) ≥ m`, the translates
of `10 Q ∩ B(0, R₀)` by points of `Q` near the multiples `j z`, `j ∈ L(z)`, are disjoint
(`Metric.IsSeparated.card_add_eq_mul_card`) and lie in `11 Q`, which is impossible; so
`‖z‖ ≤ 2 R₀ + 4`. If `R₀ = 10`, every such `z` lies within
`24` of `0`. Otherwise the minimality of `R₀` gives `m #(10 Q ∩ B(0, R₀ / 2)) ≤ #(11 Q)`. Two
elements of `L(z)` at distance `i ≤ I` (`Finset.exists_lt_card_sub_one_nsmul_sub_le`) give a
multiple `i z` within distance `4` of a point of `2 Q` of norm `O(I R₀)`. A `2`-net `W` of these
points has `#W #(Q ∩ B(0, 1)) ≤ #(3 Q ∩ B(0, O(I R₀)))`
(`Finset.exists_isCover_card_mul_card_le_card_add`), and the pigeonhole principle for differences
(`Finset.card_le_mul_card_filter_norm_le_of_subset_closedBall`) bounds the right-hand side by
`(21 I) ^ d #(10 Q ∩ B(0, R₀ / 2))`. The points `w / i` with `w ∈ W` and `1 ≤ i ≤ I` form the
net.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, proof of Lemma 9.1.
-/

public section

open Finset Metric Module
open scoped NNReal Pointwise

namespace TauCeti

variable {E ι : Type*} [SeminormedAddCommGroup E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- **Disjoint translates.** The translates of `10 Q ∩ B(0, R)` by points `ζ i` of `Q` that are
pairwise more than `2 R` apart are disjoint subsets of `11 Q`, so
`#L #(10 Q ∩ B(0, R)) ≤ #(11 Q)` for the index set `L` of these points. -/
private theorem card_mul_card_filter_le_card (v : ι → E) (N : ι → ℕ) {R : ℝ} {α : Type*}
    {L : Finset α} {ζ : α → E} (hζ : ∀ i ∈ L, ζ i ∈ symmetricGAP v N)
    (hsep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → 2 * R < ‖ζ i - ζ j‖) :
    #L * #{x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ R} ≤ #(symmetricGAP v (11 • N)) := by
  set S := {x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ R}
  rcases lt_or_ge R 0 with hR0 | hR0
  · have hS : S = ∅ := filter_false_of_mem fun x _ hx ↦ (hR0.trans_le (norm_nonneg x)).not_ge hx
    rw [hS, card_empty, mul_zero]
    exact Nat.zero_le _
  have hinj : Set.InjOn ζ L := fun i hi j hj hij ↦ by
    by_contra hne
    have h := hsep i hi j hj hne
    rw [hij, sub_self, norm_zero] at h
    linarith
  have hC : IsSeparated ((2 * R.toNNReal : ℝ≥0) : ENNReal) ((L.image ζ : Finset E) : Set E) := by
    rintro _ hx _ hy hne
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    have h := hsep i hi j hj (by rintro rfl; exact hne rfl)
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_
    simpa [Real.coe_toNNReal _ hR0] using h
  have hcard := hC.card_add_eq_mul_card (S := S) fun x hx ↦ by
    rw [Real.coe_toNNReal _ hR0]
    exact (mem_filter.1 hx).2
  rw [card_image_of_injOn hinj] at hcard
  rw [← hcard]
  refine card_le_card ((add_subset_add (image_subset_iff.2 hζ) (filter_subset _ _)).trans ?_)
  rw [symmetricGAP_add]
  have hle : N + 10 • N ≤ 11 • N := fun i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega
  exact symmetricGAP_mono v hle

/-- Let `R` be a radius such that either `#(11 Q) < m #(10 Q ∩ B(0, R))` or `10 Q ⊆ B(0, R)`. If at
least `m > 1` integers `j` with `|j| ≤ 2 k` have `j z` within distance `2` of a point of `Q`, then
`‖z‖ ≤ 2 R + 4`. In the first case, the points of `Q` near the multiples `j z` would otherwise be
more than `2 R` apart, so their translates of `10 Q ∩ B(0, R)` would be disjoint subsets of
`11 Q`; in the second case, `‖z‖ ≤ ‖j z‖ ≤ R + 2` for a nonzero such `j`. -/
private theorem norm_le_two_mul_add_four [NormedSpace ℝ E] (v : ι → E) (N : ι → ℕ) {k m : ℕ}
    {R : ℝ} {z : E} (hm : 1 < m)
    (hR : #(symmetricGAP v (11 • N)) < m * #{x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ R} ∨
      ∀ x ∈ symmetricGAP v (10 • N), ‖x‖ ≤ R)
    (hz : m ≤ #{j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2}) :
    ‖z‖ ≤ 2 * R + 4 := by
  set L := {j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2}
  have hjz : ∀ {j : ℤ}, j ≠ 0 → ‖z‖ ≤ ‖j • z‖ := fun hj ↦ by
    rw [norm_zsmul ℝ, Real.norm_eq_abs, ← Int.cast_abs]
    exact le_mul_of_one_le_left (norm_nonneg z) (mod_cast Int.one_le_abs hj)
  have hζ : ∀ j ∈ L, ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2 := fun j hj ↦ (mem_filter.1 hj).2
  choose! ζ hζQ hζ using hζ
  rcases hR with hR | hR
  · by_contra! hz'
    refine absurd (hR.trans_le ((Nat.mul_le_mul_right _ hz).trans
      (card_mul_card_filter_le_card v N hζQ fun i hi j hj hij ↦ ?_))) (lt_irrefl _)
    have hrepr : (i - j) • z = (i • z - ζ i) - (j • z - ζ j) + (ζ i - ζ j) := by
      rw [sub_smul]
      abel
    have h₁ := norm_add_le (i • z - ζ i - (j • z - ζ j)) (ζ i - ζ j)
    have h₂ := norm_sub_le (i • z - ζ i) (j • z - ζ j)
    rw [← hrepr] at h₁
    linarith [hjz (sub_ne_zero.2 hij), hζ i hi, hζ j hj]
  obtain ⟨j, hj, hj0⟩ := exists_mem_ne (hm.trans_le hz) 0
  have hle : N ≤ 10 • N := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    omega
  have hqR := hR _ (symmetricGAP_mono v hle (hζQ j hj))
  have hR0 := (norm_nonneg _).trans (hR 0 (zero_mem_symmetricGAP v _))
  calc ‖z‖ ≤ ‖j • z‖ := hjz hj0
    _ ≤ ‖ζ j‖ + ‖j • z - ζ j‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ 2 * R + 4 := by linarith [hζ j hj]

/-- If at least `m > 1` integers `j` with `|j| ≤ 2 k` have `j z` within distance `2` of a point
of `Q`, then two of them are at distance `i` with `0 < i ≤ 4 k / (m - 1)`, so the multiple `i z`
lies within distance `4` of a point of `Q - Q`, the progression with doubled dimensions. -/
private theorem exists_nsmul_norm_sub_le_four (v : ι → E) (N : ι → ℕ) {k m : ℕ} {z : E}
    (hm : 1 < m)
    (hz : m ≤ #{j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2}) :
    ∃ i : ℕ, 0 < i ∧ i ≤ 4 * k / (m - 1) ∧
      ∃ x ∈ symmetricGAP v (N + N), ‖i • z - x‖ ≤ 4 := by
  set L := {j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2}
  have hsub : (L : Set ℤ) ⊆ Set.Icc (-(2 * k : ℤ)) (2 * k) := fun j hj ↦
    mem_Icc.1 (mem_filter.1 (mem_coe.1 hj)).1
  obtain ⟨a, ha, b, hb, hab, hgap⟩ := exists_lt_card_sub_one_nsmul_sub_le hsub (by omega)
  obtain ⟨p, hp, hap⟩ := (mem_filter.1 ha).2
  obtain ⟨q, hq, hbq⟩ := (mem_filter.1 hb).2
  obtain ⟨i, hi⟩ : ∃ i : ℕ, b - a = i := ⟨(b - a).toNat, by omega⟩
  rw [hi, nsmul_eq_mul] at hgap
  have hgap' : (#L - 1) * i ≤ 4 * k := by
    have h : ((#L - 1 : ℕ) : ℤ) * i ≤ 4 * k := by linarith
    exact_mod_cast h
  refine ⟨i, by omega, (Nat.le_div_iff_mul_le (by omega)).2 ?_, q - p, ?_, ?_⟩
  · calc i * (m - 1) = (m - 1) * i := mul_comm _ _
      _ ≤ (#L - 1) * i := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 4 * k := hgap'
  · rw [← symmetricGAP_sub]
    exact sub_mem_sub hq hp
  · have hiz : i • z = b • z - a • z := by rw [← sub_smul, hi, natCast_zsmul]
    calc ‖i • z - (q - p)‖ = ‖(b • z - q) - (a • z - p)‖ := by rw [hiz]; congr 1; abel
      _ ≤ ‖b • z - q‖ + ‖a • z - p‖ := norm_sub_le _ _
      _ ≤ 2 + 2 := add_le_add hbq hap
      _ = 4 := by norm_num

/-- There is a dyadic radius `R₀ = 10 · 2 ^ t` such that every point `z` for which at least
`m > 1` integers `j` with `|j| ≤ 2 k` have `j z` within distance `2` of `Q` satisfies
`‖z‖ ≤ 2 R₀ + 4`, and either `t = 0` or `m #(10 Q ∩ B(0, R₀ / 2)) ≤ #(11 Q)`. Take the least `t`
with `#(11 Q) < m #(10 Q ∩ B(0, R₀))` or `10 Q ⊆ B(0, R₀)`. -/
private theorem exists_dyadic_radius [NormedSpace ℝ E] (v : ι → E) (N : ι → ℕ) (k : ℕ) {m : ℕ}
    (hm : 1 < m) :
    ∃ t : ℕ, (∀ z : E,
      m ≤ #{j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2} →
        ‖z‖ ≤ 2 * (10 * 2 ^ t) + 4) ∧
      (t = 0 ∨ m * #{x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ 10 * 2 ^ (t - 1)} ≤
        #(symmetricGAP v (11 • N))) := by
  classical
  let P : ℕ → Prop := fun t ↦
    #(symmetricGAP v (11 • N)) < m * #{x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ 10 * 2 ^ t} ∨
      ∀ x ∈ symmetricGAP v (10 • N), ‖x‖ ≤ 10 * 2 ^ t
  have hex : ∃ t, P t := by
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (∑ x ∈ symmetricGAP v (10 • N), ‖x‖) one_lt_two
    refine ⟨t, Or.inr fun x hx ↦ ?_⟩
    calc ‖x‖ ≤ ∑ x ∈ symmetricGAP v (10 • N), ‖x‖ :=
          single_le_sum (f := fun x ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) hx
      _ ≤ 2 ^ t := ht.le
      _ ≤ 10 * 2 ^ t := le_mul_of_one_le_left (by positivity) (by norm_num)
  refine ⟨Nat.find hex, fun z hz ↦ ?_, ?_⟩
  · exact norm_le_two_mul_add_four v N hm (Nat.find_spec hex) hz
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · exact Or.inl h0
  have := Nat.find_min hex (Nat.sub_one_lt hpos.ne')
  simp only [P, not_or, not_lt] at this
  exact Or.inr this.1

/-- The pigeonhole step: if `R = 10 · 2 ^ t` and `I ≥ 1`, the points of `3 Q` of the form `a + s`,
with `a ∈ 2 Q` of norm at most `I (4 R + 4) + 4` and `s ∈ Q ∩ B(0, 1)`, number at most
`(21 I) ^ d #(10 Q ∩ B(0, R))`, by the pigeonhole principle for differences at scale `R / 2`. -/
private theorem card_add_le_mul_card [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : ι → E)
    (N : ι → ℕ) {I t : ℕ} (hI : 0 < I) :
    (#({x ∈ symmetricGAP v (N + N) | ‖x‖ ≤ (I : ℝ) * (40 * 2 ^ t + 4) + 4} +
        {x ∈ symmetricGAP v N | ‖x‖ ≤ 1}) : ℝ) ≤
      (21 * I) ^ finrank ℝ E * #{x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ 10 * 2 ^ t} := by
  set A := {x ∈ symmetricGAP v (N + N) | ‖x‖ ≤ (I : ℝ) * (40 * 2 ^ t + 4) + 4}
  set S := {x ∈ symmetricGAP v N | ‖x‖ ≤ 1}
  have hpig := Finset.card_le_mul_card_filter_norm_le_of_subset_closedBall (A := A + S) (x := 0)
    (R := (I * (40 * 2 ^ t + 4) + 5 : ℝ≥0)) (r := (5 * 2 ^ t : ℝ≥0)) (by positivity) (by
      intro y hy
      obtain ⟨a, ha, s, hs, rfl⟩ := mem_add.1 (mem_coe.1 hy)
      rw [mem_closedBall, dist_zero_right]
      push_cast
      calc ‖a + s‖ ≤ ‖a‖ + ‖s‖ := norm_add_le _ _
        _ ≤ I * (40 * 2 ^ t + 4) + 4 + 1 := add_le_add (mem_filter.1 ha).2 (mem_filter.1 hs).2
        _ = I * (40 * 2 ^ t + 4) + 5 := by ring)
  -- Short differences of `A + S ⊆ 3 Q` lie in `10 Q ∩ B(0, R)`.
  have hsubF : {x ∈ (A + S) - (A + S) | ‖x‖ ≤ 2 * ((5 * 2 ^ t : ℝ≥0) : ℝ)} ⊆
      {x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ 10 * 2 ^ t} := by
    intro x hx
    obtain ⟨hx, hxn⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨?_, by push_cast at hxn; linarith⟩
    have hAS : A + S ⊆ symmetricGAP v (N + N + N) := by
      rw [← symmetricGAP_add]
      exact add_subset_add (filter_subset _ _) (filter_subset _ _)
    have h := sub_subset_sub hAS hAS hx
    rw [symmetricGAP_sub] at h
    have hle : N + N + N + (N + N + N) ≤ 10 • N := fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    exact symmetricGAP_mono v hle h
  have hfac : 1 + 2 * ((I * (40 * 2 ^ t + 4) + 5 : ℝ≥0) : ℝ) / ((5 * 2 ^ t : ℝ≥0) : ℝ) ≤
      21 * I := by
    have hI1 : (1 : ℝ) ≤ I := by exact_mod_cast hI
    have hp1 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ one_le_two
    push_cast
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hI1) (sub_nonneg.2 hp1)]
  exact hpig.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hfac _)
    (by exact_mod_cast card_le_card hsubF) (by positivity) (by positivity))

/-- Let `R = 10 · 2 ^ t` and let `W` be a `2`-net of the points of `2 Q` of norm at most
`I (4 R + 4) + 4`. A point `z` with `‖z‖ ≤ 4 R + 4` for which at least `m > 1` integers `j` with
`|j| ≤ 2 k` have `j z` within distance `2` of `Q` lies within `6` of a point `w / i` with `w ∈ W`
and `1 ≤ i ≤ I`: a short multiple `i z` is within `4` of a point of `2 Q`, which is within `2` of
a point of `W`. -/
private theorem exists_norm_sub_inv_smul_le [NormedSpace ℝ E] (v : ι → E) (N : ι → ℕ) (k : ℕ)
    {m t : ℕ} (hm : 1 < m) {W : Finset E}
    (hW : IsCover 2 (({x ∈ symmetricGAP v (N + N) |
      ‖x‖ ≤ ((4 * k / (m - 1) : ℕ) : ℝ) * (40 * 2 ^ t + 4) + 4} : Finset E) : Set E) W) {z : E}
    (hz : m ≤ #{j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2})
    (hzn : ‖z‖ ≤ 40 * 2 ^ t + 4) :
    ∃ w ∈ W, ∃ i ∈ Icc 1 (4 * k / (m - 1)), ‖z - ((i : ℝ))⁻¹ • w‖ ≤ 6 := by
  obtain ⟨i, hi0, hiI, x, hx, hzx⟩ := exists_nsmul_norm_sub_le_four v N hm hz
  have hi : (i : ℝ) ≠ 0 := by positivity
  have hiz : ‖i • z‖ = i * ‖z‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  have hiI' : (i : ℝ) ≤ (4 * k / (m - 1) : ℕ) := by exact_mod_cast hiI
  obtain ⟨w, hw, hxw⟩ := hW.exists_norm_sub_le (mem_coe.2 (mem_filter.2 ⟨hx, by
    calc ‖x‖ ≤ ‖i • z‖ + ‖x - i • z‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ _ := by
        rw [hiz, norm_sub_rev]
        exact add_le_add (mul_le_mul hiI' hzn (norm_nonneg _) (Nat.cast_nonneg _)) hzx⟩))
  refine ⟨w, hw, i, mem_Icc.2 ⟨hi0, hiI⟩, ?_⟩
  have hzw : z - ((i : ℝ))⁻¹ • w = ((i : ℝ))⁻¹ • (i • z - w) := by
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hi]
  rw [hzw, norm_smul, norm_inv, Real.norm_natCast]
  have hxw' : ‖x - w‖ ≤ 2 := by simpa using hxw
  calc ((i : ℝ))⁻¹ * ‖i • z - w‖ ≤ 1 * (4 + 2) := by
        refine mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast hi0)) ?_ (norm_nonneg _)
          zero_le_one
        exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add hzx hxw')
    _ = 6 := by norm_num

/-- The net in the case `R₀ = 2 R` with `R = 10 · 2 ^ t`: if every point `z` of the set has
`‖z‖ ≤ 4 R + 4` and `m #(10 Q ∩ B(0, R)) ≤ #(11 Q)`, then the points `w / i`, where `1 ≤ i ≤ I`
and `w` runs over a `2`-net `W` of the points of `2 Q` of norm at most `I (4 R + 4) + 4`, form a
`24`-net of at most `21 ^ d 11 ^ r I ^ (d + 1) #Q / (m #(Q ∩ B(0, 1)))` points. -/
private theorem exists_finset_isCover_of_norm_le [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E) (N : ι → ℕ) (k : ℕ) {m t : ℕ} (hm : 1 < m)
    (hnorm : ∀ z : E,
      m ≤ #{j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2} →
        ‖z‖ ≤ 40 * 2 ^ t + 4)
    (hmin : m * #{x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ 10 * 2 ^ t} ≤ #(symmetricGAP v (11 • N))) :
    ∃ Y : Finset E, IsCover 24
      {z : E | m ≤ #{j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2}}
        (Y : Set E) ∧
      (#Y : ℝ) ≤ 21 ^ finrank ℝ E * 11 ^ Fintype.card ι *
        ((4 * k / (m - 1) : ℕ) : ℝ) ^ (finrank ℝ E + 1) * #(symmetricGAP v N) /
          (m * #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1}) := by
  set d := finrank ℝ E
  set I := 4 * k / (m - 1)
  set Q := symmetricGAP v N
  set S := {x ∈ Q | ‖x‖ ≤ 1}
  set A := {x ∈ symmetricGAP v (N + N) | ‖x‖ ≤ (I : ℝ) * (40 * 2 ^ t + 4) + 4}
  obtain ⟨W, -, hW, -, hWS⟩ := A.exists_isCover_card_mul_card_le_card_add (ρ := 1) (S := S)
    fun x hx ↦ (mem_filter.1 hx).2.trans_eq NNReal.coe_one.symm
  refine ⟨(W ×ˢ Icc 1 I).image fun p ↦ ((p.2 : ℝ))⁻¹ • p.1, ?_, ?_⟩
  · rw [isCover_iff_subset_iUnion_closedBall]
    intro z hz
    obtain ⟨w, hw, i, hi, hzw⟩ :=
      exists_norm_sub_inv_smul_le v N k hm (by rwa [mul_one] at hW) hz (hnorm z hz)
    refine Set.mem_biUnion (x := ((i : ℝ))⁻¹ • w)
      (mem_coe.2 (mem_image.2 ⟨(w, i), mem_product.2 ⟨hw, hi⟩, rfl⟩)) ?_
    rw [mem_closedBall, dist_eq_norm]
    exact hzw.trans (by norm_num)
  -- The net has at most `I #W` points, and `#W #S ≤ #(A + S) ≤ (21 I) ^ d #(10 Q ∩ B(0, R))`.
  have hY : (#((W ×ˢ Icc 1 I).image fun p ↦ ((p.2 : ℝ))⁻¹ • p.1) : ℝ) ≤ I * #W := by
    rw [mul_comm]
    exact_mod_cast card_image_le.trans (by rw [card_product, Nat.card_Icc]; simp)
  rcases Nat.eq_zero_or_pos I with hI | hI
  · refine hY.trans ?_
    rw [hI, Nat.cast_zero, zero_mul]
    positivity
  have hS : (0 : ℝ) < #S := by
    exact_mod_cast card_pos.2 ⟨0, mem_filter.2 ⟨zero_mem_symmetricGAP v N, by simp⟩⟩
  have hF : (m : ℝ) * #{x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ 10 * 2 ^ t} ≤
      11 ^ Fintype.card ι * #Q := by
    exact_mod_cast hmin.trans (card_symmetricGAP_smul_le_pow_mul_card v N (by norm_num))
  have hWS' : (#W : ℝ) * #S ≤ #(A + S) := by exact_mod_cast hWS
  refine hY.trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc (I : ℝ) * #W * (m * #S) = I * m * (#W * #S) := by ring
    _ ≤ I * m * ((21 * I) ^ d * #{x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ 10 * 2 ^ t}) :=
      mul_le_mul_of_nonneg_left (hWS'.trans (card_add_le_mul_card v N hI)) (by positivity)
    _ = 21 ^ d * (I : ℝ) ^ (d + 1) *
        (m * #{x ∈ symmetricGAP v (10 • N) | ‖x‖ ≤ 10 * 2 ^ t}) := by ring
    _ ≤ 21 ^ d * (I : ℝ) ^ (d + 1) * (11 ^ Fintype.card ι * #Q) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by ring

/-- **Elements with many multiples near a progression have small metric entropy**, the second half
of Tao and Vu's proof of their Lemma 9.1. Let `Q` be a symmetric progression of rank `r` in a real
seminormed space of finite dimension `d`, let `k` be a natural number and `1 < m`, and let
`I = ⌊4 k / (m - 1)⌋`. The set of points `z` for which at least `m` integers `j` with `|j| ≤ 2 k`
have `‖j z - q‖ ≤ 2` for some `q ∈ Q` has a `24`-net `Y` with
`#Y ≤ 1 + 21 ^ d 11 ^ r I ^ (d + 1) #Q / (m #(Q ∩ B(0, 1)))`, where `B(0, 1)` is the closed unit
ball. For the weak elements `z`, those with `D(Q + {-k z, …, k z}) < l D(Q)` for the dispersion
`D(Q) = #Q / #(Q ∩ B(0, 1))`, estimate (26) of Tao and Vu gives `m ≫_r k / l` multiples near the
progression `2 Q` with doubled dimensions, whose dispersion is at most `2 ^ r D(Q)`. Applied to
`2 Q`, the bound becomes their `1 + O_r(l ^ 4 k⁻¹ D(Q))` in the plane, where `d = 2`. -/
theorem exists_finset_isCover_setOf_le_card_zsmul_near_symmetricGAP [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : ι → E) (N : ι → ℕ) (k : ℕ) {m : ℕ} (hm : 1 < m) :
    ∃ Y : Finset E, IsCover 24
      {z : E | m ≤ #{j ∈ Icc (-(2 * k : ℤ)) (2 * k) | ∃ q ∈ symmetricGAP v N, ‖j • z - q‖ ≤ 2}}
        (Y : Set E) ∧
      (#Y : ℝ) ≤ 1 + 21 ^ finrank ℝ E * 11 ^ Fintype.card ι *
        ((4 * k / (m - 1) : ℕ) : ℝ) ^ (finrank ℝ E + 1) * #(symmetricGAP v N) /
          (m * #{x ∈ symmetricGAP v N | ‖x‖ ≤ 1}) := by
  obtain ⟨t, hnorm, ht | hmin⟩ := exists_dyadic_radius v N k hm
  · -- If `R₀ = 10`, every point of the set lies within `24` of `0`.
    refine ⟨{0}, ?_, ?_⟩
    · rw [isCover_iff_subset_iUnion_closedBall]
      intro z hz
      refine Set.mem_biUnion (x := 0) (by simp) ?_
      have h := hnorm z hz
      rw [ht] at h
      rw [mem_closedBall, dist_zero_right]
      norm_num at h ⊢
      exact h
    · rw [card_singleton, Nat.cast_one]
      exact le_add_of_nonneg_right (by positivity)
  -- Otherwise `R₀ = 2 R` with `R = 10 · 2 ^ (t - 1)`.
  obtain ⟨Y, hY, hcard⟩ := exists_finset_isCover_of_norm_le v N k hm (t := t - 1)
    (fun z hz ↦ by
      have h2 : (2 : ℝ) ^ t ≤ 2 * 2 ^ (t - 1) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ one_le_two (by omega)
      linarith [hnorm z hz]) hmin
  exact ⟨Y, hY, hcard.trans (le_add_of_nonneg_left zero_le_one)⟩

end TauCeti
