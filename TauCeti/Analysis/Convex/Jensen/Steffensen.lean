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

## Main results

* `ConvexOn.jensen_steffensen_of_monotone`: the inequality for a monotone tuple of points.
* `ConvexOn.jensen_steffensen`: the inequality for a monotone or antitone tuple of points.

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities*, Kluwer, 2003, Chapter I, §4.3,
  Theorem 20, pp. 37–38.
* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, Springer, 2006,
  Theorem 1.9.4, p. 57.
-/

public section

namespace ConvexOn

open Finset TauCeti

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {n : ℕ} {s : Set 𝕜}
  {φ : 𝕜 → 𝕜} {w x : Fin n → 𝕜}

/-- **The Jensen–Steffensen inequality** for a monotone tuple of points: if `φ` is convex on `s`,
the points `x i ∈ s` are monotone in `i`, and the weights `w i`, of any sign, have total `1` and
all prefix sums in `[0, 1]`, then `φ (∑ i, w i * x i) ≤ ∑ i, w i * φ (x i)`. -/
theorem jensen_steffensen_of_monotone (hφ : ConvexOn 𝕜 s φ) (hx : Monotone x)
    (hxs : ∀ i, x i ∈ s) (hw1 : ∑ i, w i = 1)
    (hW : ∀ k, 0 ≤ prefixSum k w ∧ prefixSum k w ≤ 1) :
    φ (∑ i, w i * x i) ≤ ∑ i, w i * φ (x i) := by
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
  set m := ∑ i, w i * x i with hm
  have hms : m ∈ s := hφ.1.ordConnected.out (hxs 0) (hxs _) ⟨hm0, hm1⟩
  -- Subtract a line through `(m, φ m)` that lies below the graph at the points `x i`.
  obtain ⟨c, hc⟩ := hφ.exists_forall_mem_add_mul_sub_le m (univ.image x)
    fun y hy ↦ by obtain ⟨i, -, rfl⟩ := mem_image.1 hy; exact hxs i
  let ψ : 𝕜 → 𝕜 := fun y ↦ φ y + (-c * y + (c * m - φ m))
  have hψ : ConvexOn 𝕜 s ψ :=
    hφ.add ((((-c) • LinearMap.id).convexOn hφ.1).add_const (c * m - φ m))
  have hψm : ψ m = 0 := by simp only [ψ]; ring
  have hψ0 (i : Fin (n + 1)) : 0 ≤ ψ (x i) := by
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
    have hterm (i : Fin (n + 1)) : ψ (x i) • w i =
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
