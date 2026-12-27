/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Sum.PrefixSumSign
import TauCeti.Analysis.Convex.SupportingChord

/-!
# The Jensen–Steffensen inequality

Jensen's inequality `φ (∑ i, w i * x i) ≤ ∑ i, w i * φ (x i)` for a convex function `φ` holds for
weights `w i ≥ 0` of total `1`. Steffensen observed that, when the points `x i` are ordered, the
weights may be negative as long as all their prefix sums `W k = TauCeti.prefixSum k w` lie in
`[0, 1]`.

The proof uses two summations by parts. The first shows that the mean `m = ∑ i, w i * x i` lies
between the first and the last point, hence in the domain of `φ`. A line through `(m, φ m)` lies
below the graph of `φ` at all the points `x i`; subtracting it from `φ` leaves a convex
function `ψ` with `ψ m = 0` and `0 ≤ ψ (x i)` at every sampled point. Along the monotone tuple,
`ψ (x j) ≤ ψ (x i)` when `i ≤ j` and `x j ≤ m`, and `ψ (x i) ≤ ψ (x j)` when `i ≤ j` and
`m < x i`. The second summation by parts shows `0 ≤ ∑ i, w i * ψ (x i)`, which is the claim.

For strictness, transfer a small amount of weight between two indices in both directions.
All proper prefix sums remain admissible. The original mean is the midpoint of the two new
means, so strict convexity forces a strict inequality whenever the two sampled values differ.

## Main results

* `Convex.sum_mem_of_monotone_of_prefixSum`: the signed mean stays in the convex set.
* `ConvexOn.jensen_steffensen_of_monotone`: the inequality for a monotone tuple of points.
* `ConvexOn.jensen_steffensen`: the inequality for a monotone or antitone tuple of points.
* `StrictConvexOn.jensen_steffensen_eq_iff`: equality for strictly interior proper prefix sums
  holds exactly for constant tuples.

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities*, Kluwer, 2003, Chapter I, Section 4.3,
  Theorem 20, pp. 37–38.
* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, Springer, 2006,
  Theorem 1.9.4, p. 57.
-/

public section

open Finset TauCeti

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {n : ℕ} {s : Set 𝕜}
  {φ : 𝕜 → 𝕜} {w x : Fin n → 𝕜}

/-- A signed mean of a monotone tuple in a convex set stays in the set if its weights
sum to one and every prefix sum belongs to `[0, 1]`. -/
theorem Convex.sum_mem_of_monotone_of_prefixSum (hs : Convex 𝕜 s) (hx : Monotone x)
    (hxs : ∀ i, x i ∈ s) (hw1 : ∑ i, w i = 1)
    (hW : ∀ k, 0 ≤ prefixSum k w ∧ prefixSum k w ≤ 1) :
    (∑ i, w i * x i) ∈ s := by
  rcases n with _ | n
  · simp at hw1
  have hT (k : ℕ) : prefixSum k w ≤ ∑ i, w i := hw1 ▸ (hW k).2
  -- The mean lies between the first and the last point, hence in `s`.
  have hm0 : x 0 ≤ ∑ i, w i * x i := by
    simpa only [hw1, smul_eq_mul, mul_one, one_mul, mul_comm (x _)] using
      hx.smul_sum_le_sum_smul_of_monotone (fun i ↦ hx (Fin.zero_le i)) hT
  have hm1 : ∑ i, w i * x i ≤ x (Fin.last n) := by
    simpa only [hw1, smul_eq_mul, mul_one, one_mul, mul_comm (x _)] using
      hx.sum_smul_le_smul_sum_of_monotone (fun i ↦ hx (Fin.le_last i)) fun k ↦ (hW k).1
  exact hs.ordConnected.out (hxs 0) (hxs _) ⟨hm0, hm1⟩

namespace ConvexOn

/-- **The Jensen–Steffensen inequality** for a monotone tuple of points: if `φ` is convex on `s`,
the points `x i ∈ s` are monotone in `i`, and the weights `w i`, of any sign, have total `1` and
all prefix sums in `[0, 1]`, then `φ (∑ i, w i * x i) ≤ ∑ i, w i * φ (x i)`. -/
theorem jensen_steffensen_of_monotone (hφ : ConvexOn 𝕜 s φ) (hx : Monotone x)
    (hxs : ∀ i, x i ∈ s) (hw1 : ∑ i, w i = 1)
    (hW : ∀ k, 0 ≤ prefixSum k w ∧ prefixSum k w ≤ 1) :
    φ (∑ i, w i * x i) ≤ ∑ i, w i * φ (x i) := by
  have hT (k : ℕ) : prefixSum k w ≤ ∑ i, w i := hw1 ▸ (hW k).2
  set m := ∑ i, w i * x i with hm
  have hms : m ∈ s := hφ.1.sum_mem_of_monotone_of_prefixSum hx hxs hw1 hW
  -- Subtract a line through `(m, φ m)` that lies below the graph at the points `x i`.
  obtain ⟨c, hc⟩ := hφ.exists_forall_mem_add_mul_sub_le m (univ.image x)
    fun y hy ↦ by obtain ⟨i, -, rfl⟩ := mem_image.1 hy; exact hxs i
  let ψ : 𝕜 → 𝕜 := fun y ↦ φ y + (-c * y + (c * m - φ m))
  have hψ : ConvexOn 𝕜 s ψ :=
    hφ.add ((((-c) • LinearMap.id).convexOn hφ.1).add_const (c * m - φ m))
  have hψm : ψ m = 0 := by simp only [ψ]; ring
  have hψ0 (i : Fin n) : 0 ≤ ψ (x i) := by
    have := hc (x i) (mem_image_of_mem x (mem_univ i))
    simp only [ψ]
    linarith
  -- `ψ ∘ x` decreases while `x i ≤ m` and increases afterwards.
  have key := sum_smul_nonneg_of_prefixSum_nonneg_of_prefixSum_le (g := fun i ↦ ψ (x i))
    (fun i ↦ x i ≤ m) hψ0
    (fun i j hij hj ↦ (hψ.le_on_segment (hxs i) hms
      (segment_eq_Icc ((hx hij).trans hj) ▸ ⟨hx hij, hj⟩)).trans_eq
      (by rw [hψm, max_eq_left (hψ0 i)]))
    (fun i j hij hi ↦ (hψ.le_on_segment hms (hxs j)
      (segment_eq_Icc ((not_le.1 hi).le.trans (hx hij)) ▸ ⟨(not_le.1 hi).le, hx hij⟩)).trans_eq
      (by rw [hψm, max_eq_right (hψ0 j)]))
    (fun k ↦ (hW k).1) hT
  have hsum : ∑ i, ψ (x i) • w i =
      ∑ i, w i * φ (x i) - c * m + (c * m - φ m) * ∑ i, w i := by
    have hterm (i : Fin n) : ψ (x i) • w i =
        w i * φ (x i) - c * (w i * x i) + (c * m - φ m) * w i := by
      simp only [ψ, smul_eq_mul]
      ring
    simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hm]
  rw [hsum, hw1] at key
  linarith

/-- **The Jensen–Steffensen inequality**: if `φ` is convex on `s`, the points `x i ∈ s` are
monotone or antitone in `i`, and the weights `w i`, of any sign, have total `1` and all prefix
sums in `[0, 1]`, then `φ (∑ i, w i * x i) ≤ ∑ i, w i * φ (x i)`. -/
theorem jensen_steffensen (hφ : ConvexOn 𝕜 s φ) (hx : Monotone x ∨ Antitone x)
    (hxs : ∀ i, x i ∈ s) (hw1 : ∑ i, w i = 1)
    (hW : ∀ k, 0 ≤ prefixSum k w ∧ prefixSum k w ≤ 1) :
    φ (∑ i, w i * x i) ≤ ∑ i, w i * φ (x i) := by
  rcases hx with hx | hx
  · exact jensen_steffensen_of_monotone hφ hx hxs hw1 hW
  · -- Reflect the points: `i ↦ -x i` is monotone and `y ↦ φ (-y)` is convex on `-s`.
    have h := jensen_steffensen_of_monotone (hφ.comp_linearMap (-LinearMap.id))
      (x := fun i ↦ -x i) hx.neg (fun i ↦ by simpa using hxs i) hw1 hW
    simpa only [Function.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, neg_neg, mul_neg,
      sum_neg_distrib] using h

end ConvexOn

/-- Transfer `δ` from index `j` to index `i`. The bounds on each proper prefix
leave enough room for a transfer in either direction. -/
private theorem steffensen_transfer (hφ : ConvexOn 𝕜 s φ) (hx : Monotone x ∨ Antitone x)
    (hxs : ∀ i, x i ∈ s) (hw1 : ∑ i, w i = 1) {δ : 𝕜} (hδ : 0 ≤ δ)
    (hW : ∀ k, 0 < k → k < n → δ ≤ prefixSum k w ∧ δ ≤ 1 - prefixSum k w)
    (i j : Fin n) :
    (∑ l, w l * x l) + δ * (x i - x j) ∈ s ∧
      φ ((∑ l, w l * x l) + δ * (x i - x j)) ≤
        (∑ l, w l * φ (x l)) + δ * (φ (x i) - φ (x j)) := by
  let v := w + (Pi.single i δ - Pi.single j δ)
  have hv : ∑ l, v l = 1 := by
    simp [v, sum_add_distrib, sum_sub_distrib, hw1]
  have hV (k : ℕ) : 0 ≤ prefixSum k v ∧ prefixSum k v ≤ 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    rcases le_or_gt n k with hnk | hkn
    · simp [prefixSum_of_le hnk, hv]
    obtain ⟨h₀, h₁⟩ := hW k hk hkn
    simp only [v, prefixSum_add, prefixSum_sub, prefixSum_single]
    split_ifs <;> constructor <;> linarith
  have hmean (y : Fin n → 𝕜) :
      ∑ l, v l * y l = (∑ l, w l * y l) + δ * (y i - y j) := by
    simp [v, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Pi.single_apply,
      ite_mul, mul_sub]
  rw [← hmean x, ← hmean (fun l ↦ φ (x l))]
  refine ⟨?_, hφ.jensen_steffensen hx hxs hv hV⟩
  rcases hx with h | h
  · exact hφ.1.sum_mem_of_monotone_of_prefixSum h hxs hv hV
  · have hm := (hφ.1.linear_preimage (-LinearMap.id)).sum_mem_of_monotone_of_prefixSum
      h.neg (fun l ↦ by simpa using hxs l) hv hV
    simpa only [Set.mem_preimage, LinearMap.neg_apply, LinearMap.id_apply, mul_neg,
      sum_neg_distrib, neg_neg] using hm

/-- For a strictly convex function and monotone or antitone data, the Jensen–Steffensen
inequality is an equality exactly for constant data if every proper nonempty prefix sum
lies strictly between zero and one. The weights may have either sign. -/
theorem StrictConvexOn.jensen_steffensen_eq_iff (hφ : StrictConvexOn 𝕜 s φ)
    (hx : Monotone x ∨ Antitone x) (hxs : ∀ i, x i ∈ s) (hw1 : ∑ i, w i = 1)
    (hW : ∀ k, 0 < k → k < n → 0 < prefixSum k w ∧ prefixSum k w < 1) :
    φ (∑ i, w i * x i) = ∑ i, w i * φ (x i) ↔ ∀ i j, x i = x j := by
  constructor
  · intro heq i j
    by_contra hne
    have hij : i ≠ j := ne_of_apply_ne x hne
    have hn : 1 < n := by omega
    let d (k : ℕ) := min (prefixSum k w) (1 - prefixSum k w)
    obtain ⟨k, hk, hmin⟩ := exists_min_image (Ioo 0 n) d ⟨1, mem_Ioo.mpr ⟨one_pos, hn⟩⟩
    obtain ⟨h₀, h₁⟩ := hW k (mem_Ioo.mp hk).1 (mem_Ioo.mp hk).2
    have hd : 0 < d k := lt_min h₀ (sub_pos.mpr h₁)
    have h := steffensen_transfer hφ.convexOn hx hxs hw1 hd.le
      (fun l hl hln ↦ le_min_iff.mp (hmin l (mem_Ioo.mpr ⟨hl, hln⟩)))
    obtain ⟨hu, hfu⟩ := h i j
    obtain ⟨hv, hfv⟩ := h j i
    let m := ∑ l, w l * x l
    have hdiff : m + d k * (x i - x j) ≠ m + d k * (x j - x i) := by
      intro hh
      exact hne (by linarith [mul_left_cancel₀ hd.ne' (add_left_cancel hh)])
    have hlt := hφ.2 hu hv hdiff (half_pos one_pos) (half_pos one_pos) (add_halves 1)
    have hmid : (1 / 2 : 𝕜) • (m + d k * (x i - x j)) +
        (1 / 2 : 𝕜) • (m + d k * (x j - x i)) = m := by
      simp only [smul_eq_mul]
      ring
    rw [hmid, smul_eq_mul, smul_eq_mul] at hlt
    dsimp only [m] at hlt
    linarith
  · intro h
    rcases n with _ | n
    · simp at hw1
    simp_rw [fun i ↦ h i 0, ← sum_mul, hw1, one_mul]
