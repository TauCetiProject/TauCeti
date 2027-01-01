/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.CosSub
import TauCeti.MeasureTheory.Covering.Besicovitch
import TauCeti.MeasureTheory.Group.Action.Overlap
import TauCeti.MeasureTheory.Measure.Haar.SmulAdd
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Interior
import TauCeti.Topology.Order.IntermediateValue

/-!
# Projections of self-similar sets of similarity dimension at most one

Let `K` be a compact totally disconnected set in the Euclidean plane that is the union of its images
under the maps `x ↦ r • x + b i`, `i ∈ ι`, where `|r| < 1` and `#ι * |r| ≤ 1`. If `r ≠ 0` and `ι` is
not empty, the last condition says that the similarity dimension of the system is at most `1`. Then
the projection of `K` onto the line in the direction `(cos θ, sin θ)` has length zero for almost
every `θ` (`IsCompact.ae_volume_image_planeLineProj_eq_zero_of_iUnion_image_eq`).

The four-corner Cantor set, with `r = 1 / 4` and four maps, is of this kind and has Hausdorff
dimension `1`. So Marstrand's theorem, that a compact set of dimension greater than `1` has
projections of positive length in almost every direction
(`IsSigmaCompact.ae_volume_image_planeLineProj_pos`), fails for sets of dimension `1`. A segment is
self-similar with two maps of ratio `1 / 2`, so the hypothesis that `K` is totally disconnected
cannot be dropped.

## The proof

Let `T` be the projection of `K` in the direction `θ`, and suppose that it has positive length. It
is the attractor of the maps `x ↦ r * x + planeLineProj θ (b i)`, whose ratios then add up to `1`,
so its images under these maps overlap in null sets
(`TauCeti.IFS.IsAttractor.hausdorffMeasure_image_inter_eq_zero`). Let `Z` be the set of the vectors
`z` of the plane such that, in every direction `θ` in which the projection `T` has positive length,
`T` and its translate by `planeLineProj θ z` overlap in a null set. By induction on the level, `Z`
contains the differences of the positions of two different pieces of `K` of the same level, rescaled
to unit size. A compact set of positive length overlaps its small translates in sets of positive
length, so for each such `θ` there is `δ > 0` with `|planeLineProj θ z| ≥ δ` for all `z ∈ Z`. Hence
the directions in which the projection of `K` has positive length are covered by the countably many
sets `S k`, `k ∈ ℕ`, where `S k` consists of those of them in which
`|planeLineProj θ z| ≥ 1 / (k + 1)` for all `z ∈ Z`. It remains to show that each `S k` is null.

Let `θ ∈ S k` and `δ = 1 / (k + 1)`. The projection `T` has nonempty interior, being self-similar of
similarity dimension `1` (`TauCeti.IFS.IsAttractor.interior_nonempty_iff_hausdorffMeasure_pos`). As
`K` is totally disconnected, the projection is not injective on `K`. Let `x ≠ y` be points of `K`
with the same projection. The pieces of level `n` containing them give `z ∈ Z` with
`z = r⁻¹ ^ n • (x - y) + O(1)`, so the norm of `z` is arbitrarily large while `planeLineProj θ z`
stays bounded. Hence there is a direction at distance `O(1 / ‖z‖)` from `θ` in which the projection
of `z` vanishes, and in the directions within `δ / ‖z‖` of it the projection of `z` is smaller than
`δ`, so none of them is in `S k`. So `S k` has holes of comparable size at arbitrarily small
distances from each of its points: it is porous, and null by Lebesgue's density theorem.

Bishop and Peres state the theorem for the four-corner Cantor set.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 9.5.3.
* R. Kenyon, *Projecting the one-dimensional Sierpinski gasket*, Israel J. Math. 97 (1997),
  221–238.
* Y. Peres, K. Simon and B. Solomyak, *Self-similar sets of zero Hausdorff measure and positive
  packing measure*, Israel J. Math. 117 (2000), 353–379.
-/

public section

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Pointwise Real

namespace TauCeti

/-! ### Self-similar sets on the line -/

section Line

variable {ι : Type*} {r : ℝ} {d : ι → ℝ} {T : Set ℝ}

/-- If a compact set `T` of positive length is the union of its images under the maps
`x ↦ r * x + d i`, where `|r| < 1` and `#ι * |r| ≤ 1`, then these maps form a similarity system with
attractor `T`, and their ratios add up to `1`. -/
private theorem exists_isAttractor [Fintype ι] (hT : IsCompact T) (h₀ : volume T ≠ 0)
    (hr₁ : |r| < 1) (hinv : ⋃ i, (fun x ↦ r * x + d i) '' T = T) (hr : Fintype.card ι * |r| ≤ 1) :
    ∃ F : IFS ι ℝ, (∀ i, F i = fun x ↦ r * x + d i) ∧ F.IsSimilarity ∧ F.IsAttractor T ∧
      ∑ i, F.ratio i ^ (1 : ℝ) = 1 := by
  have hr₀ : r ≠ 0 := by
    rintro rfl
    rw [← hinv] at h₀
    exact h₀ (measure_iUnion_null fun i ↦ measure_mono_null (t := {d i})
      (by rintro _ ⟨x, -, rfl⟩; simp) (by simp))
  have hdist (i : ι) (x y : ℝ) :
      dist (r * x + d i) (r * y + d i) = (‖r‖₊ : ℝ) * dist x y := by
    rw [coe_nnNorm, Real.norm_eq_abs, dist_add_right, Real.dist_eq, Real.dist_eq, ← mul_sub,
      abs_mul]
  let F : IFS ι ℝ :=
    { toFun := fun i x ↦ r * x + d i
      ratio := fun _ ↦ ‖r‖₊
      ratio_pos := fun _ ↦ nnNorm_pos.2 hr₀
      ratio_lt_one := fun _ ↦ by simpa [← NNReal.coe_lt_coe] using hr₁
      lipschitz := fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ (hdist i x y).le }
  have hF : F.IsAttractor T := ⟨hT, nonempty_of_measure_ne_zero h₀, hinv⟩
  refine ⟨F, fun i ↦ rfl, ⟨hdist⟩, hF, le_antisymm ?_ (hF.one_le_sum_ratio_rpow ?_)⟩
  · rw [← NNReal.coe_le_coe]
    simpa [F] using hr
  · rwa [hausdorffMeasure_real]

/-- If the translate by `a` of the image of `T` under the map with translation part `d i` and the
image of `T` under the map with translation part `d j` overlap in a null set, then so do the
translate of `T` by `r⁻¹ * (a + d i - d j)` and `T`, as one sees by applying the inverse of the
latter map. -/
private theorem aedisjoint_vadd (hr₀ : r ≠ 0) {i j : ι} {a : ℝ}
    (h : AEDisjoint volume (a +ᵥ (fun x ↦ r * x + d i) '' T) ((fun x ↦ r * x + d j) '' T)) :
    AEDisjoint volume ((r⁻¹ * (a + d i - d j)) +ᵥ T) T := by
  refine (h.preimage (Measure.quasiMeasurePreserving_smulAddMap volume hr₀ (d j))).mono ?_
    fun x hx ↦ ⟨x, hx, by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨r * x + d i, mem_image_of_mem _ hx, ?_⟩
  simp only [vadd_eq_add, smulAddMap_apply, smul_eq_mul]
  field_simp
  ring

end Line

/-! ### Self-similar sets in the plane -/

/-- Let `K` be the union of its images under the maps `x ↦ r • x + b i`, and let `Z` contain
`r⁻¹ • (z + b i - b j)` for all `z ∈ Z`, and for `z = 0` if `i ≠ j`. Then for `x, y ∈ K` the vector
`r⁻¹ ^ n • (x - y)` differs from an element of `Z`, or from `0`, by a difference of points of
`K`. -/
private theorem exists_pow_smul_sub_sub_mem {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {r : ℝ} {b : ι → E}
    (hinv : ⋃ i, (fun x ↦ r • x + b i) '' K = K)
    {Z : Set E} (hZ : ∀ z ∈ insert 0 Z, ∀ i j, z ≠ 0 ∨ i ≠ j → r⁻¹ • (z + b i - b j) ∈ Z)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (n : ℕ) :
    ∃ x' ∈ K, ∃ y' ∈ K, r⁻¹ ^ n • (x - y) - (x' - y') ∈ insert 0 Z := by
  rcases eq_or_ne r 0 with rfl | hr₀
  · cases n with
    | zero => exact ⟨x, hx, y, hy, by simp⟩
    | succ n => exact ⟨x, hx, x, hx, by simp⟩
  induction n with
  | zero => exact ⟨x, hx, y, hy, by simp⟩
  | succ n ih =>
    obtain ⟨x', hx', y', hy', hz⟩ := ih
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 (hinv.ge hx')
    obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 (hinv.ge hy')
    refine ⟨u, hu, v, hv, ?_⟩
    set z := r⁻¹ ^ n • (x - y) - (r • u + b i - (r • v + b j)) with hzdef
    have key : r⁻¹ ^ (n + 1) • (x - y) - (u - v) = r⁻¹ • (z + b i - b j) := by
      have : z + b i - b j = r⁻¹ ^ n • (x - y) - r • (u - v) := by
        rw [hzdef, smul_sub r]
        abel
      rw [this, smul_sub r⁻¹, smul_smul, inv_smul_smul₀ hr₀, pow_succ']
    rw [key]
    by_cases h : z ≠ 0 ∨ i ≠ j
    · exact mem_insert_of_mem _ (hZ z hz i j h)
    · push Not at h
      simp [h.1, h.2]

/-- Let `S` be a set of directions in which the projection of every vector of `Z` has absolute
value at least `δ`. If in every direction of `S` there are arbitrarily long vectors of `Z` whose
projections are bounded by `R`, then `S` is porous, hence null. -/
private theorem volume_eq_zero_of_forall_exists_lt_norm {S : Set ℝ}
    {Z : Set (EuclideanSpace ℝ (Fin 2))} {δ R : ℝ} (hδ : 0 < δ)
    (hS : ∀ θ ∈ S, ∀ z ∈ Z, δ ≤ |planeLineProj θ z|)
    (hZ : ∀ θ ∈ S, ∀ M : ℝ, ∃ z ∈ Z, M < ‖z‖ ∧ |planeLineProj θ z| ≤ R) : volume S = 0 := by
  refine measure_eq_zero_of_forall_exists_ball_subset_closedBall_sdiff _ fun θ hθ ↦ ?_
  have hR : 0 ≤ R := by
    obtain ⟨z, -, -, hz⟩ := hZ θ hθ 0
    exact (abs_nonneg _).trans hz
  set M := π / 2 * R + δ with hM
  have hM₀ : 0 < M := by positivity
  choose z hzZ hz hzR using fun n : ℕ ↦ hZ θ hθ n
  have hz₀ (n : ℕ) : 0 < ‖z n‖ := (Nat.cast_nonneg n).trans_lt (hz n)
  have hlim : Tendsto (fun n ↦ M / ‖z n‖) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun n ↦ (hz n).le) tendsto_natCast_atTop_atTop),
      Eventually.of_forall fun n ↦ div_pos hM₀ (hz₀ n)⟩
  refine ⟨δ / M, by positivity, hlim.frequently (Eventually.of_forall fun n ↦ ?_).frequently⟩
  -- The direction orthogonal to `z n` closest to `θ`.
  obtain ⟨φ, hφ⟩ := exists_planeLineProj_eq_norm_mul_cos (z n)
  obtain ⟨y, hy, hθy⟩ := Real.exists_cos_eq_zero_abs_sub_le (θ - φ)
  have hθy' : |θ - (φ + y)| ≤ π / 2 * R / ‖z n‖ := by
    rw [le_div_iff₀ (hz₀ n), ← sub_sub]
    have := hzR n
    rw [hφ, abs_mul, abs_norm] at this
    calc |θ - φ - y| * ‖z n‖ ≤ π / 2 * |Real.cos (θ - φ)| * ‖z n‖ := by gcongr
      _ = π / 2 * (‖z n‖ * |Real.cos (θ - φ)|) := by ring
      _ ≤ π / 2 * R := by gcongr
  refine ⟨φ + y, fun ψ hψ ↦ ?_⟩
  rw [mem_ball, Real.dist_eq, div_mul_div_cancel₀ hM₀.ne', lt_div_iff₀ (hz₀ n)] at hψ
  refine ⟨?_, fun hψS ↦ (hS ψ hψS _ (hzZ n)).not_gt ?_⟩
  · rw [mem_closedBall, Real.dist_eq, hM, add_div]
    calc |ψ - θ| ≤ |ψ - (φ + y)| + |φ + y - θ| := abs_sub_le _ _ _
      _ ≤ δ / ‖z n‖ + π / 2 * R / ‖z n‖ := by
        rw [abs_sub_comm (φ + y)]
        exact add_le_add ((le_div_iff₀ (hz₀ n)).2 hψ.le) hθy'
      _ = _ := add_comm _ _
  · rw [hφ, abs_mul, abs_norm, mul_comm]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (hz₀ n).le) hψ
    calc |Real.cos (ψ - φ)| = |Real.cos (ψ - φ) - Real.cos y| := by rw [hy, sub_zero]
      _ ≤ |ψ - φ - y| := Real.abs_cos_sub_cos_le _ _
      _ = |ψ - (φ + y)| := by rw [sub_sub]

variable {ι : Type*} [Fintype ι] {K : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
  {b : ι → EuclideanSpace ℝ (Fin 2)}

omit [Fintype ι] in
/-- The projection of `K` is the union of its images under the projected maps. -/
private theorem iUnion_image_planeLineProj (θ : ℝ)
    (hinv : ⋃ i, (fun x ↦ r • x + b i) '' K = K) :
    ⋃ i, (fun t ↦ r * t + planeLineProj θ (b i)) '' (planeLineProj θ '' K) =
      planeLineProj θ '' K := by
  conv_rhs => rw [← hinv, image_iUnion]
  refine iUnion_congr fun i ↦ ?_
  simp_rw [image_image, map_add, map_smul, smul_eq_mul]

omit [Fintype ι] in
/-- Let `Z` be as in `exists_pow_smul_sub_sub_mem`. If two different points of `K` have the same
projection in the direction `θ`, then there are arbitrarily long vectors in `Z` whose projections
are bounded by twice a bound for the norm on `K`. -/
private theorem exists_mem_lt_norm_abs_planeLineProj_le (hr₀ : r ≠ 0) (hr₁ : |r| < 1)
    (hinv : ⋃ i, (fun x ↦ r • x + b i) '' K = K) {Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hZ : ∀ z ∈ insert 0 Z, ∀ i j, z ≠ 0 ∨ i ≠ j → r⁻¹ • (z + b i - b j) ∈ Z) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ K) (hy : y ∈ K)
    (hne : x ≠ y) {θ : ℝ} (hxy : planeLineProj θ x = planeLineProj θ y) (M : ℝ) :
    ∃ z ∈ Z, M < ‖z‖ ∧ |planeLineProj θ z| ≤ R + R := by
  have hlim : Tendsto (fun n : ℕ ↦ |r⁻¹| ^ n * ‖x - y‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by
      rw [abs_inv]
      exact (one_lt_inv₀ (abs_pos.2 hr₀)).2 hr₁)).atTop_mul_const
        (norm_pos_iff.2 (sub_ne_zero.2 hne))
  obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop (max M 0 + (R + R))).exists
  obtain ⟨x', hx', y', hy', hz⟩ := exists_pow_smul_sub_sub_mem hinv hZ hx hy n
  have hR' : ‖x' - y'‖ ≤ R + R := (norm_sub_le _ _).trans (add_le_add (hR _ hx') (hR _ hy'))
  have hnorm : max M 0 < ‖r⁻¹ ^ n • (x - y) - (x' - y')‖ := by
    have := norm_sub_norm_le (r⁻¹ ^ n • (x - y)) (x' - y')
    rw [norm_smul, norm_pow, Real.norm_eq_abs] at this
    linarith
  refine ⟨_, hz.resolve_left (norm_pos_iff.1 ((le_max_right _ _).trans_lt hnorm)),
    (le_max_left _ _).trans_lt hnorm, ?_⟩
  have hproj : planeLineProj θ (r⁻¹ ^ n • (x - y) - (x' - y')) = -planeLineProj θ (x' - y') := by
    simp [map_sub, map_smul, hxy]
  rw [hproj, abs_neg, ← Real.norm_eq_abs]
  exact ((planeLineProj θ).le_opNorm _).trans (by rwa [norm_planeLineProj, one_mul])

/-- **Projections of self-similar sets of similarity dimension at most one.** Let `K` be a compact
totally disconnected set in the plane that is the union of its images under the finitely many maps
`x ↦ r • x + b i`, `i ∈ ι`, where `|r| < 1` and `#ι * |r| ≤ 1`. Then the projection of `K` onto the
line in the direction `(cos θ, sin θ)` has length zero for almost every `θ`. -/
theorem _root_.IsCompact.ae_volume_image_planeLineProj_eq_zero_of_iUnion_image_eq (hK : IsCompact K)
    (hKd : IsTotallyDisconnected K) (hr₁ : |r| < 1) (hr : Fintype.card ι * |r| ≤ 1)
    (hinv : ⋃ i, (fun x ↦ r • x + b i) '' K = K) :
    ∀ᵐ θ, volume (planeLineProj θ '' K) = 0 := by
  rcases eq_or_ne r 0 with rfl | hr₀
  · have hfin : K.Finite := by
      rw [← hinv]
      refine finite_iUnion fun i ↦ (finite_singleton (b i)).subset ?_
      rintro _ ⟨x, -, rfl⟩
      simp
    exact ae_of_all _ fun θ ↦ (hfin.image _).measure_zero _
  have hT (θ : ℝ) : IsCompact (planeLineProj θ '' K) := hK.image (planeLineProj θ).continuous
  have hinvT (θ : ℝ) := iUnion_image_planeLineProj θ hinv
  -- The translations that separate, up to a null set, every projection of positive length.
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ θ, volume (planeLineProj θ '' K) ≠ 0 →
    AEDisjoint volume (planeLineProj θ z +ᵥ planeLineProj θ '' K) (planeLineProj θ '' K)}
  have hZ : ∀ z ∈ insert 0 Z, ∀ i j, z ≠ 0 ∨ i ≠ j → r⁻¹ • (z + b i - b j) ∈ Z := by
    intro z hz i j hij θ hθ
    obtain ⟨F, hF, -, hFT, hF₁⟩ := exists_isAttractor (hT θ) hθ hr₁ (hinvT θ) hr
    simp only [map_smul, map_sub, map_add, smul_eq_mul]
    refine aedisjoint_vadd (d := fun i ↦ planeLineProj θ (b i)) hr₀ ?_
    rw [← hF, ← hF]
    rcases eq_or_ne z 0 with rfl | hz₀
    · simpa [AEDisjoint, hausdorffMeasure_real] using
        hFT.hausdorffMeasure_image_inter_eq_zero hF₁ (hij.resolve_left (by simp))
    · exact (hz.resolve_left hz₀ θ hθ).mono (vadd_set_mono (hFT.image_subset i))
        (hFT.image_subset j)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  -- The directions in which the projection has positive length and the projections of the vectors
  -- in `Z` are bounded below by `(k + 1)⁻¹`.
  let S (k : ℕ) : Set ℝ := {θ | volume (planeLineProj θ '' K) ≠ 0 ∧
    ∀ z ∈ Z, 1 / ((k : ℝ) + 1) ≤ |planeLineProj θ z|}
  refine measure_mono_null (t := ⋃ k, S k) (fun θ hθ ↦ ?_) (measure_iUnion_null fun k ↦ ?_)
  · obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
      (eventually_measure_inter_preimage_vadd_ne_zero ℝ (hT θ).isClosed.nullMeasurableSet hθ
        (hT θ).measure_lt_top.ne)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.2 ⟨k, hθ, fun z hz ↦ hk.le.trans (not_lt.1 fun hlt ↦ ?_)⟩
    refine h (y := -planeLineProj θ z) (by rwa [dist_zero_right, norm_neg, Real.norm_eq_abs]) ?_
    rw [preimage_vadd_neg]
    exact (hz θ hθ).symm
  refine volume_eq_zero_of_forall_exists_lt_norm (R := R + R) (by positivity)
    (fun θ hθ ↦ hθ.2) fun θ hθ M ↦ ?_
  -- Two points of `K` with the same projection.
  obtain ⟨x, hx, y, hy, hxy, hne⟩ : ∃ x ∈ K, ∃ y ∈ K, planeLineProj θ x = planeLineProj θ y ∧
      x ≠ y := by
    by_contra! hinj
    obtain ⟨F, -, hF, hFT, hF₁⟩ := exists_isAttractor (hT θ) hθ.1 hr₁ (hinvT θ) hr
    refine ((hFT.interior_nonempty_iff_hausdorffMeasure_pos hF (by simpa using hF₁)).2
      (by simpa [hausdorffMeasure_real, pos_iff_ne_zero] using hθ.1)).ne_empty ?_
    exact isTotallyDisconnected_iff_interior_eq_empty.1 <| hKd.image_of_injOn hK
      (planeLineProj θ).continuous.continuousOn fun x hx y hy hxy ↦ hinj x hx y hy hxy
  exact exists_mem_lt_norm_abs_planeLineProj_le hr₀ hr₁ hinv hZ hR hx hy hne hxy M

end TauCeti
