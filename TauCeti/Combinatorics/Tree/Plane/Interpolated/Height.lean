/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Contour

/-!
# The height function of a plane tree on the unit interval

Let `t` be a plane tree with `n` vertices. Its heights `H_0, …, H_{n - 1}` are the depths of its
vertices in depth-first order, and `H_n = 0` by convention. The function
`TauCeti.PlaneTree.heightFunction t` is the continuous function on `[0, 1]` that interpolates
`H_0, …, H_n` linearly, at speed `n`.

The `k`-th vertex is first visited by the depth-first walk around `t` at the step `2 k - H_k`, and
the contour function runs through the `2(n - 1)` steps of this walk. So the heights are values of
the contour function, at times that differ from `k / n` by at most `height t / n` for `k < n`. If
the contour function varies little over times of length `(height t + 1) / n`, it is therefore
uniformly close to the height function.

## Main definitions

* `TauCeti.PlaneTree.heightFunction t`: the interpolated height function.

## Main results

* `TauCeti.PlaneTree.norm_heightFunction`: its largest value is the height of the tree.
* `TauCeti.PlaneTree.abs_contourTime_sub_div_le`: the time of the first visit of the `k`-th vertex.
* `TauCeti.PlaneTree.dist_heightFunction_contourFunction_le`: the comparison with the contour
  function.
* `TauCeti.PlaneTree.dist_smul_heightFunction_smul_contourFunction_le`: the comparison for the
  functions multiplied by a scaling factor, for contour functions in a bounded set of paths with a
  common modulus of continuity.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1, p. 249, for the
  height function, and p. 265 for the convention `H_n = 0`.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV, Lecture Notes in Math. 2078 (2013),
  arXiv:1109.4138v3, proof of Theorem 3, pp. 13–14, for the comparison at the times of first
  visits.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, modules
  `BGW.Tree.ContourBracket` (`heightLin`, `heightSeq_le`) and `BGW.StableTrees.ExactContourGlobal`
  (`firstVisit_clock`, `eventually_globalError_le_of_compact`): an earlier formalization of the
  height function, of the times of first visits and of the comparison for contour functions in a
  compact set of paths. There the contour function runs at speed `2 n` and the bounds are for the
  scaling of a stable domain of attraction; here it runs at speed `2(n - 1)`, and the comparison is
  for one tree, from its height and the modulus of continuity of its contour function.
-/

public noncomputable section

open Set unitInterval

namespace TauCeti

namespace PlaneTree

variable {α : Type*}

/-- The height function of a plane tree with `n` vertices: the linear interpolation of the depths
`H_0, …, H_{n - 1}` of its vertices in depth-first order, followed by `H_n = 0`, run on `[0, 1]` at
speed `n`. -/
def heightFunction (t : PlaneTree α) : C(I, ℝ) :=
  interpolate t.size fun k ↦ t.heights.getD k 0

/-- The height function is the interpolation at speed `n` of the depths of the vertices. -/
theorem heightFunction_eq_interpolate (t : PlaneTree α) :
    t.heightFunction = interpolate t.size fun k ↦ (t.heights.getD k 0 : ℝ) :=
  (rfl)

/-- The height function has the value `H_k` at the time `s = k / n`, stated as `n * s = k`. -/
theorem heightFunction_apply_of_mul_eq (t : PlaneTree α) {k : ℕ} {s : I}
    (hs : (t.size : ℝ) * s = k) : t.heightFunction s = t.heights.getD k 0 := by
  rw [heightFunction_eq_interpolate, interpolate_apply_of_mul_eq _ hs]

/-- The height function is nonnegative. -/
theorem heightFunction_nonneg (t : PlaneTree α) (s : I) : 0 ≤ t.heightFunction s := by
  rw [heightFunction_eq_interpolate]
  exact (convex_Ici 0).interpolate_apply_mem fun _ _ _ ↦ Nat.cast_nonneg _

/-- The height function starts at height `0`. -/
@[simp]
theorem heightFunction_apply_zero (t : PlaneTree α) : t.heightFunction 0 = 0 := by
  rw [heightFunction_apply_of_mul_eq (k := 0) t (by simp)]
  cases t
  simp

/-- The height function ends at height `0`. -/
@[simp]
theorem heightFunction_apply_one (t : PlaneTree α) : t.heightFunction 1 = 0 := by
  rw [heightFunction_apply_of_mul_eq (k := t.size) t (by simp),
    List.getD_eq_default _ _ (by simp), Nat.cast_zero]

/-- The largest value of the height function is the height of the tree. -/
@[simp]
theorem norm_heightFunction (t : PlaneTree α) : ‖t.heightFunction‖ = t.height := by
  refine le_antisymm (norm_interpolate_le fun k _ ↦ ?_) ?_
  · rw [Nat.abs_cast]
    exact_mod_cast t.heights_getD_le_height k
  · obtain ⟨u, hu, hlen⟩ := t.exists_mem_vertices_length_eq_height
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have h := t.heightFunction.norm_coe_le_norm (projIcc 0 1 zero_le_one ((k : ℝ) / t.size))
    rwa [heightFunction_apply_of_mul_eq t
      (natCast_mul_projIcc_div (t.length_vertices ▸ hk.le)), Real.norm_natCast,
      heights_eq_map_length_vertices, List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_map, hlen] at h

/-- The height function of a tree with one vertex is `0`. -/
@[simp]
theorem heightFunction_leaf (a : α) : (leaf a).heightFunction = 0 := by
  simp [← norm_eq_zero]

/-- The walk around a tree with `n` vertices first visits the `k`-th vertex, at its step
`2 k - H_k`, at a time that differs from `k / n` by at most the height of the tree divided by
`n`. -/
theorem abs_contourTime_sub_div_le (t : PlaneTree α) {k : ℕ} (hk : k < t.size) :
    |(t.contourTime (2 * k - t.heights.getD k 0) : ℝ) - k / t.size| ≤ t.height / t.size := by
  have hn : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  rcases (Nat.succ_le_of_lt t.size_pos).eq_or_lt with ht | ht
  · obtain rfl : k = 0 := by omega
    simp [div_nonneg]
  -- The time `x` of the first visit satisfies `2 (n - 1) x = 2 k - H_k`, so
  -- `n x - k = x - H_k / 2`.
  have hH : t.heights.getD k 0 ≤ 2 * k := (t.heights_getD_le k).trans (by omega)
  have hx := t.mul_contourTime (k := 2 * k - t.heights.getD k 0) (by omega)
  have hM : (1 : ℝ) ≤ t.height := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (height_eq_zero_iff.not.2 ht.ne')
  have hHM : (t.heights.getD k 0 : ℝ) ≤ t.height := by exact_mod_cast t.heights_getD_le_height k
  set x := t.contourTime (2 * k - t.heights.getD k 0)
  have h0 := x.property.1
  have h1 := x.property.2
  push_cast [Nat.cast_sub hH, Nat.cast_sub (Nat.succ_le_of_lt t.size_pos)] at hx
  have hxk : (x : ℝ) - k / t.size = (x - t.heights.getD k 0 / 2) / t.size := by
    field_simp
    linarith
  rw [hxk, abs_div, abs_of_pos hn]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The height function is close to the contour function.** For a tree with `n` vertices, if the
contour function varies by at most `ε` between any two times at distance at most
`(height t + 1) / n`, it is within `ε` of the height function, uniformly on `[0, 1]`. -/
theorem dist_heightFunction_contourFunction_le (t : PlaneTree α) {ε : ℝ}
    (h : ∀ u v : I, dist u v ≤ (t.height + 1) / t.size →
      dist (t.contourFunction u) (t.contourFunction v) ≤ ε) :
    dist t.heightFunction t.contourFunction ≤ ε := by
  have hn : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  have hε : 0 ≤ ε := by simpa using h 0 0 (by rw [dist_self]; positivity)
  refine (ContinuousMap.dist_le hε).2 fun s ↦ ?_
  rw [heightFunction_eq_interpolate]
  refine Metric.mem_closedBall.1 <|
    (convex_closedBall (t.contourFunction s) ε).interpolate_apply_mem fun k hk hks ↦ ?_
  have hsk : |(k : ℝ) / t.size - s| ≤ 1 / t.size := by
    rw [div_sub' hn.ne', abs_div, abs_of_pos hn, abs_sub_comm]
    gcongr
  -- `H_k` is the value of the contour function at a time `u` close to `k / n`, hence to `s`.
  obtain ⟨u, hu, huk⟩ : ∃ u : I, t.contourFunction u = t.heights.getD k 0 ∧
      |(u : ℝ) - k / t.size| ≤ t.height / t.size := by
    rcases hk.lt_or_eq with hk | rfl
    · exact ⟨_, by rw [contourFunction_contourTime, contour_getD_two_mul_sub t hk],
        t.abs_contourTime_sub_div_le hk⟩
    · exact ⟨1, by rw [contourFunction_apply_one, List.getD_eq_default _ _ (by simp),
        Nat.cast_zero], by simp [hn.ne', div_nonneg]⟩
  rw [← hu]
  refine h u s ?_
  rw [Subtype.dist_eq, Real.dist_eq, add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add huk hsk)

/-- **Comparison of the rescaled functions.** If the norm of `c • t.contourFunction` is at most `R`,
this path varies by less than `ε` over times shorter than `δ > 0`, and `t` has at least `n` vertices
with `2 R / δ < n c`, which forces `c > 0`, then `c • t.heightFunction` is within `ε` of it,
uniformly on `[0, 1]`. -/
theorem dist_smul_heightFunction_smul_contourFunction_le (t : PlaneTree α)
    {c R δ ε : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : n ≤ t.size) (hnc : 2 * R / δ < n * c)
    (hR : ‖c • t.contourFunction‖ ≤ R)
    (h : ∀ u v : I, dist u v < δ →
      dist ((c • t.contourFunction) u) ((c • t.contourFunction) v) < ε) :
    dist (c • t.heightFunction) (c • t.contourFunction) ≤ ε := by
  rcases Nat.eq_zero_or_pos t.height with h0 | h0
  · have hH : t.heightFunction = 0 := norm_eq_zero.1 (by simp [h0])
    have hC : t.contourFunction = 0 := norm_eq_zero.1 (by simp [h0])
    simpa [hH, hC] using (h 0 0 (by simpa using hδ)).le
  have hc : 0 < c := by
    have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
    exact pos_of_mul_pos_right ((by positivity : 0 ≤ 2 * R / δ).trans_lt hnc) n.cast_nonneg
  rw [norm_smul, norm_contourFunction, Real.norm_of_nonneg hc.le] at hR
  have h1 : (1 : ℝ) ≤ t.height := by exact_mod_cast h0
  have hs : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  have hns : (n : ℝ) ≤ t.size := by exact_mod_cast hn
  have hlt : ((t.height : ℝ) + 1) / t.size < δ := by
    rw [div_lt_iff₀ hδ] at hnc
    rw [div_lt_iff₀ hs, ← mul_lt_mul_iff_right₀ hc]
    calc c * ((t.height : ℝ) + 1) ≤ 2 * R := by nlinarith
      _ < n * c * δ := hnc
      _ ≤ t.size * c * δ := by gcongr
      _ = c * (δ * t.size) := by ring
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm,
    ← le_div_iff₀' hc]
  refine t.dist_heightFunction_contourFunction_le fun u v huv ↦ (le_div_iff₀' hc).2 ?_
  simpa [dist_smul₀, abs_of_pos hc] using (h u v (huv.trans_lt hlt)).le

end PlaneTree

end TauCeti
