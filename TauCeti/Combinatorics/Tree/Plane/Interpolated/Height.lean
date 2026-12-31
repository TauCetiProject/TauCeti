/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Contour
public import TauCeti.Topology.ContinuousMap.Stopped
import TauCeti.Combinatorics.Tree.Plane.ForestContour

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

Conversely, the walk has visited the vertices `0, …, m` by the time `(2 m - H_m) / (2(n - 1))`.
If the height function, stopped at a time `a'`, is bounded by `M` and varies little over times of
length `(M + 2) / n`, it is therefore close to the contour function before every time
`a ≤ a' - (M + 2) / n`. This uses no information on the height function after the time `a'`.

## Main definitions

* `TauCeti.PlaneTree.heightFunction t`: the interpolated height function.

## Main results

* `TauCeti.PlaneTree.norm_heightFunction`: its largest value is the height of the tree.
* `TauCeti.PlaneTree.dist_interpolate_heights_heightFunction`: the convention `H_n = 0` changes the
  interpolation by exactly the depth `H_{n - 1}` of the last vertex.
* `TauCeti.PlaneTree.abs_contourTime_sub_div_le`: the time of the first visit of the `k`-th vertex.
* `TauCeti.PlaneTree.dist_heightFunction_contourFunction_le`: the comparison with the contour
  function.
* `TauCeti.PlaneTree.dist_smul_heightFunction_smul_contourFunction_le`: the comparison for the
  functions multiplied by a scaling factor, for contour functions in a bounded set of paths with a
  common modulus of continuity.
* `TauCeti.PlaneTree.dist_stopAt_heightFunction_contourFunction_le`: the comparison before a
  time `a`, from the height function before a later time `a'`.
* `TauCeti.PlaneTree.dist_stopAt_smul_heightFunction_smul_contourFunction_le`: the same
  comparison for the functions multiplied by a scaling factor.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1, p. 249, for the
  height function, and p. 265 for the convention `H_n = 0`.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV, Lecture Notes in Math. 2078 (2013),
  arXiv:1109.4138v3, proof of Theorem 3, pp. 12–14, for the comparison at the times of first
  visits and for the comparison before a fixed time.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, modules
  `BGW.Tree.ContourBracket` (`heightLin`, `heightSeq_le`) and `BGW.StableTrees.ExactContourGlobal`
  (`firstVisit_clock`, `eventually_globalError_le_of_compact`): an earlier formalization of the
  height function, of the times of first visits and of the comparison for contour functions in a
  compact set of paths. There the contour function runs at speed `2 n` and the bounds are for the
  scaling of a stable domain of attraction; here it runs at speed `2(n - 1)`, and the comparison is
  for one tree, from its height and the modulus of continuity of its contour function. The modules
  `BGW.StableTrees.ExactContourPrefix` (`contourLin_bracket_prefix`,
  `contourLin_two_mul_sub_heightLin_le_prefix`) and `BGW.StableTrees.ExactContourCompact`
  (`eventually_contourHeightError_le_of_compact`) formalize the comparison before a fixed time from
  the heights before a later time, by the same bracketing; the differences are the same.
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

/-- The effect of the convention `H_n = 0`. If the depths `H_0, …, H_{n - 1}` are followed by
`H_{n - 1}` instead of `0`, the interpolation at speed `n` moves by the depth `H_{n - 1}` of the
last vertex, in the uniform distance. -/
theorem dist_interpolate_heights_heightFunction (t : PlaneTree α) :
    dist (interpolate t.size fun k ↦ (t.heights.getD (min k (t.size - 1)) 0 : ℝ))
      t.heightFunction = t.heights.getD (t.size - 1) 0 := by
  refine le_antisymm ?_ ?_
  · rw [heightFunction_eq_interpolate, dist_eq_norm, ← interpolate_sub]
    refine norm_interpolate_le fun k hk ↦ ?_
    obtain hk | rfl := hk.lt_or_eq
    · rw [min_eq_left (Nat.le_sub_one_of_lt hk), sub_self, abs_zero]
      positivity
    · rw [min_eq_right (Nat.sub_le _ _), List.getD_eq_default _ _ t.length_heights.le,
        Nat.cast_zero, sub_zero, Nat.abs_cast]
  · -- The two functions differ by `H_{n - 1}` at the time `1`.
    have h := ContinuousMap.dist_apply_le_dist
      (f := interpolate t.size fun k ↦ (t.heights.getD (min k (t.size - 1)) 0 : ℝ))
      (g := t.heightFunction) 1
    rwa [interpolate_apply_one, min_eq_right (Nat.sub_le _ _), heightFunction_apply_one,
      Real.dist_0_eq_abs, Nat.abs_cast] at h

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

/-- Until the second vertex, the height function of a tree with `n ≥ 2` vertices is `s ↦ n s`. -/
theorem heightFunction_apply_of_mul_le_one {t : PlaneTree α} (ht : 1 < t.size) {s : I}
    (hs : (t.size : ℝ) * s ≤ 1) : t.heightFunction s = t.size * s := by
  rw [heightFunction_eq_interpolate, interpolate_apply_of_mem_Icc (k := 0) _
    ⟨by simpa using mul_nonneg t.size.cast_nonneg s.property.1, by simpa using hs⟩]
  have h0 : t.heights.getD 0 0 = 0 := Nat.le_zero.1 (t.heights_getD_le 0)
  rw [h0, heights_getD_one ht]
  simp

/-- Let `n ≥ 1` and `M ≥ 1`, and let the vertices `0, …, m` have height at most `M`, where
`a' n - 1 ≤ m`. At a step `k` which differs by less than `1` from `2 (n - 1) r`, where `0 ≤ r ≤ 1`
and `r n + M + 2 ≤ a' n`, the walk is between the first visits of two consecutive vertices `i` and
`i + 1` with `i < m`, and `i` differs from `n r` by at most `M + 2`. -/
private theorem exists_firstVisit_le_lt {x : ℕ → ℕ} {n m k : ℕ} {M r a' : ℝ} (hn : 1 ≤ n)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr : r * n + (M + 2) ≤ a' * n) (hm : a' * n - 1 ≤ m)
    (hM1 : 1 ≤ M) (hM : ∀ i ≤ m, (forestHeight x i : ℝ) ≤ M)
    (hk : |((2 * (n - 1) : ℕ) : ℝ) * r - k| < 1) :
    ∃ i < m, firstVisit x i ≤ k ∧ k < firstVisit x (i + 1) ∧ |(i : ℝ) - n * r| ≤ M + 2 := by
  obtain ⟨i, ⟨hi, hi'⟩, -⟩ := existsUnique_firstVisit_le_lt x k.cast_nonneg
  push_cast [Nat.cast_sub hn] at hk
  obtain ⟨hk1, hk2⟩ := abs_lt.1 hk
  have him : i < m := by
    by_contra h
    have hmi : (firstVisit x m : ℝ) ≤ firstVisit x i := by
      exact_mod_cast (strictMono_firstVisit x).monotone (not_lt.1 h)
    have hv : (firstVisit x m : ℝ) + forestHeight x m = 2 * m := by
      exact_mod_cast firstVisit_add_forestHeight x m
    linarith [hM m le_rfl]
  have hik := abs_le.1 (abs_sub_half_le_of_firstVisit hi hi'.le)
  have hMi := hM i him.le
  exact ⟨i, him, by exact_mod_cast hi, by exact_mod_cast hi',
    abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The height function stopped at the time `a'` has the value `H_j` at the time `j / n`, if
`j / n ≤ a'`. -/
private theorem exists_stopAt_heightFunction_eq (t : PlaneTree α) {a' : I} {j : ℕ}
    (hj : (j : ℝ) ≤ a' * t.size) :
    ∃ u : I, t.size * (u : ℝ) = j ∧ stopAt a' t.heightFunction u = t.heights.getD j 0 := by
  have hn : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  have hu := natCast_mul_projIcc_div (n := t.size) (k := j)
    (by exact_mod_cast hj.trans (mul_le_of_le_one_left hn.le a'.property.2))
  have hua : projIcc 0 1 zero_le_one ((j : ℝ) / t.size) ≤ a' :=
    Subtype.coe_le_coe.1 (le_of_mul_le_mul_left (by rwa [hu, mul_comm]) hn)
  exact ⟨_, hu, by rw [stopAt_apply, min_eq_left hua, heightFunction_apply_of_mul_eq t hu]⟩

/-- Let the heights `H_j`, `j ≤ a' n`, be at most `M`, where `M ≥ 1`, and let the height function
stopped at `a'` vary by at most `ε` between times at distance at most `(M + 2) / n`. At a step `k`
which differs by less than `1` from `2 (n - 1) r`, where `r n + M + 2 ≤ a' n`, the contour is within
`2 ε + 1` of the stopped height function at the time `r`, since the walk is then between two
consecutive first visits. -/
private theorem abs_contour_getD_sub_stopAt_heightFunction_le (t : PlaneTree α) {a' r : I} {k : ℕ}
    {M ε : ℝ} (hM1 : 1 ≤ M) (hr : (r : ℝ) * t.size + (M + 2) ≤ a' * t.size)
    (hM : ∀ j : ℕ, (j : ℝ) ≤ a' * t.size → (t.heights.getD j 0 : ℝ) ≤ M)
    (h : ∀ u v : I, |t.size * (u : ℝ) - t.size * v| ≤ M + 2 →
      |stopAt a' t.heightFunction u - stopAt a' t.heightFunction v| ≤ ε)
    (hk : |((2 * (t.size - 1) : ℕ) : ℝ) * r - k| < 1) :
    |(t.contour.getD k 0 : ℝ) - stopAt a' t.heightFunction r| ≤ 2 * ε + 1 := by
  have hn : 1 ≤ t.size := t.size_pos
  have h0 : 0 ≤ (a' : ℝ) * t.size := mul_nonneg a'.property.1 t.size.cast_nonneg
  let m := min ⌊(a' : ℝ) * t.size⌋₊ (t.size - 1)
  have hma : (m : ℝ) ≤ a' * t.size := (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)
  have hm : (a' : ℝ) * t.size - 1 ≤ m := by
    rw [Nat.cast_min, le_min_iff, Nat.cast_sub hn, Nat.cast_one]
    exact ⟨(Nat.sub_one_lt_floor _).le,
      sub_le_sub_right (mul_le_of_le_one_left t.size.cast_nonneg a'.property.2) 1⟩
  have hx {j : ℕ} (hj : j ≤ m) := t.forestHeight_degrees (n := j) (by omega)
  obtain ⟨i, him, hi, hi', hir⟩ := exists_firstVisit_le_lt (x := fun j ↦ t.degrees.getD j 0)
    hn r.property.1 r.property.2 hr hm hM1
    (fun j hj ↦ (hx hj).symm ▸ hM j ((Nat.cast_le.2 hj).trans hma)) hk
  rw [firstVisit_def, hx him.le] at hi
  rw [firstVisit_def, hx him] at hi'
  have hC : |(t.contour.getD k 0 : ℝ) - t.heights.getD i 0| ≤
      |(t.heights.getD (i + 1) 0 : ℝ) - t.heights.getD i 0| + 1 := by
    exact_mod_cast t.abs_contour_sub_heights_le (by omega) hi hi'.le
  obtain ⟨u, hu, hu'⟩ := t.exists_stopAt_heightFunction_eq ((Nat.cast_le.2 him.le).trans hma)
  obtain ⟨v, hv, hv'⟩ := t.exists_stopAt_heightFunction_eq ((Nat.cast_le.2 him).trans hma)
  have hur := h u r (by rwa [hu])
  have hvu := h v u (by rw [hu, hv, Nat.cast_succ, add_sub_cancel_left, abs_one]; linarith)
  rw [hu'] at hur
  rw [hu', hv'] at hvu
  linarith [abs_sub_le (t.contour.getD k 0 : ℝ) (t.heights.getD i 0) (stopAt a' t.heightFunction r)]

/-- **The contour function is close to the height function before a fixed time.** Let `H` be the
height function of a tree with `n` vertices, stopped at the time `a'`, and let `M` bound its norm.
If `H` varies by at most `ε` between any two times at distance at most `(M + 2) / n`, the contour
function is within `3 ε` of the height function on `[0, a]`, for `a ≤ a' - (M + 2) / n`. -/
theorem dist_stopAt_heightFunction_contourFunction_le (t : PlaneTree α) {a a' : I}
    {M ε : ℝ} (hM : ‖stopAt a' t.heightFunction‖ ≤ M) (ha : (a : ℝ) + (M + 2) / t.size ≤ a')
    (h : ∀ u v : I, dist u v ≤ (M + 2) / t.size →
      dist (stopAt a' t.heightFunction u) (stopAt a' t.heightFunction v) ≤ ε) :
    dist (stopAt a t.heightFunction) (stopAt a t.contourFunction) ≤ 3 * ε := by
  have hn : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hsize : (a : ℝ) * t.size + (M + 2) ≤ a' * t.size := by
    simpa [add_mul, div_mul_cancel₀ _ hn.ne'] using mul_le_mul_of_nonneg_right ha hn.le
  have ha0 : 0 ≤ (a : ℝ) * t.size := mul_nonneg a.property.1 hn.le
  have h2 : 1 < t.size := by
    have := mul_le_of_le_one_left hn.le a'.property.2
    exact_mod_cast (by linarith : (1 : ℝ) < t.size)
  have hdist (u v : I) (huv : |t.size * (u : ℝ) - t.size * v| ≤ M + 2) :
      |stopAt a' t.heightFunction u - stopAt a' t.heightFunction v| ≤ ε := by
    refine h u v ?_
    rw [Subtype.dist_eq, Real.dist_eq, le_div_iff₀' hn]
    simpa only [← mul_sub, abs_mul, abs_of_pos hn] using huv
  have hle (j : ℕ) (hj : (j : ℝ) ≤ a' * t.size) : (t.heights.getD j 0 : ℝ) ≤ M := by
    obtain ⟨u, -, hu⟩ := t.exists_stopAt_heightFunction_eq hj
    exact (le_abs_self _).trans (hu ▸ (ContinuousMap.norm_coe_le_norm _ u).trans hM)
  -- The second vertex, at height `1`, shows that `1 ≤ M` and `1 ≤ ε`.
  have h1 : ((1 : ℕ) : ℝ) ≤ a' * t.size := by push_cast; linarith
  have hM1 : 1 ≤ M := by simpa only [heights_getD_one h2, Nat.cast_one] using hle 1 h1
  have hε1 : 1 ≤ ε := by
    obtain ⟨u, hu, hu1⟩ := t.exists_stopAt_heightFunction_eq h1
    have := hdist u 0 (by rw [hu]; simp; linarith)
    rw [hu1, heights_getD_one h2] at this
    simpa using this
  refine (ContinuousMap.dist_le (by positivity)).2 fun s ↦ ?_
  have hr : ((min s a : I) : ℝ) * t.size ≤ a * t.size :=
    mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.2 (min_le_right s a)) hn.le
  have ha' : min s a ≤ a' := (min_le_right s a).trans <| Subtype.coe_le_coe.1 <|
    le_of_mul_le_mul_right (by linarith) hn
  rw [stopAt_apply, stopAt_apply, dist_comm]
  -- The contour function is an average of its values at steps run at about the same time.
  rw [contourFunction_eq_interpolate, ← Metric.mem_closedBall]
  refine (convex_closedBall _ _).interpolate_apply_mem fun k _ hk ↦ Metric.mem_closedBall.2 ?_
  have hC := t.abs_contour_getD_sub_stopAt_heightFunction_le hM1 (by linarith) hle hdist hk
  rw [stopAt_apply, min_eq_left ha'] at hC
  rw [Real.dist_eq]
  linarith

/-- **Comparison of the rescaled functions before a fixed time.** Let `H` be the function
`c • t.heightFunction` stopped at the time `a'`. If the norm of `H` is at most `R`, this path varies
by less than `ε` over times shorter than `δ`, where `0 < δ ≤ a' - a`, and `t` has at least `n`
vertices with `3 R / δ < n c`, which forces `c > 0`, then `c • t.contourFunction` is within `3 ε` of
`c • t.heightFunction` on `[0, a]`. -/
theorem dist_stopAt_smul_heightFunction_smul_contourFunction_le (t : PlaneTree α)
    {a a' : I} {c R δ ε : ℝ} {n : ℕ} (hδ : 0 < δ) (ha : (a : ℝ) + δ ≤ a') (hn : n ≤ t.size)
    (hnc : 3 * R / δ < n * c) (hR : ‖stopAt a' (c • t.heightFunction)‖ ≤ R)
    (h : ∀ u v : I, dist u v < δ →
      dist (stopAt a' (c • t.heightFunction) u) (stopAt a' (c • t.heightFunction) v) < ε) :
    dist (stopAt a (c • t.heightFunction)) (stopAt a (c • t.contourFunction)) ≤ 3 * ε := by
  have hε : 0 < ε := by simpa using h 0 0 (by simpa using hδ)
  rcases (Nat.succ_le_of_lt t.size_pos).eq_or_lt with ht | ht
  · have h0 : t.height = 0 := height_eq_zero_iff.2 ht.symm
    have hH : t.heightFunction = 0 := norm_eq_zero.1 (by simp [h0])
    have hC : t.contourFunction = 0 := norm_eq_zero.1 (by simp [h0])
    simp [hH, hC, hε.le]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hc : 0 < c := pos_of_mul_pos_right ((by positivity : 0 ≤ 3 * R / δ).trans_lt hnc)
    n.cast_nonneg
  have hs : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  have hsize : 3 * R < t.size * c * δ := by
    rw [div_lt_iff₀ hδ] at hnc
    refine hnc.trans_le ?_
    gcongr
  -- The height function reaches `1` before the time `a'`, so `c ≤ R`.
  have hcR : c ≤ R := by
    have hle (u : I) : c * stopAt a' t.heightFunction u ≤ R := by
      have := (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm _ u).trans hR)
      rwa [stopAt_smul, smul_apply, smul_eq_mul] at this
    rcases le_total ((1 : ℕ) : ℝ) (a' * t.size) with h1 | h1
    · obtain ⟨u, -, hu⟩ := t.exists_stopAt_heightFunction_eq h1
      simpa only [hu, heights_getD_one ht, Nat.cast_one, mul_one] using hle u
    · -- Otherwise the function has the value `c n a' ≥ c n δ > 3 R` at the time `a'`.
      have h2 := hle a'
      rw [stopAt_apply, min_self, heightFunction_apply_of_mul_le_one ht
        (by rwa [mul_comm, ← Nat.cast_one])] at h2
      have hδa : δ ≤ a' := by linarith [a.property.1]
      linarith [mul_le_mul_of_nonneg_left hδa (mul_pos hs hc).le]
  have hM : ((R / c + 2) / t.size : ℝ) < δ := by
    rw [div_lt_iff₀ hs, ← mul_lt_mul_iff_right₀ hc, mul_add, mul_div_cancel₀ _ hc.ne']
    linarith
  rw [stopAt_smul, stopAt_smul, dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm,
    Real.norm_of_nonneg hc.le, ← le_div_iff₀' hc, mul_div_assoc]
  refine t.dist_stopAt_heightFunction_contourFunction_le (M := R / c) (a' := a') ?_
    (by linarith) fun u v huv ↦ (le_div_iff₀' hc).2 ?_
  · rwa [le_div_iff₀' hc, ← Real.norm_of_nonneg hc.le, ← norm_smul, ← stopAt_smul]
  · simpa [dist_smul₀, abs_of_pos hc, ← mul_sub, abs_mul, Real.dist_eq] using
      (h u v (huv.trans_lt hM)).le

end PlaneTree

end TauCeti
