/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Covering.Besicovitch
import TauCeti.MeasureTheory.Measure.DisjointUnion
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Interior
import TauCeti.Topology.Order.IntermediateValue

/-!
# Projections of self-similar sets of similarity dimension at most one

Let `K` be a compact totally disconnected set in the Euclidean plane that is the union of its images
under the homotheties `x ↦ r • x + b i`, `i ∈ ι`, where `|r| < 1` and `#ι * |r| ≤ 1`; that is, the
similarity dimension of the system is at most `1`. Then the projection of `K` onto the line in the
direction `(cos θ, sin θ)` has length zero for almost every `θ`
(`TauCeti.ae_volume_image_planeLineProj_eq_zero_of_iUnion_image_eq`).

The four-corner Cantor set, with `r = 1 / 4` and four maps, is of this kind and has Hausdorff
dimension `1`. So Marstrand's theorem, that a compact set of dimension greater than `1` has
projections of positive length in almost every direction
(`IsSigmaCompact.ae_volume_image_planeLineProj_pos`), fails for sets of dimension `1`. A segment is
self-similar with two maps of ratio `1 / 2`, so the hypothesis that `K` is totally disconnected
cannot be dropped.

## The proof

Let `T` be the projection of `K` in the direction `θ`, and suppose that it has positive length. It
is the union of its images under the maps `x ↦ r * x + planeLineProj θ (b i)`, whose lengths add up
to at most that of `T`, so these images overlap in null sets. Iterating, `T` and its translate by
`planeLineProj θ z` overlap in a null set for every `z` in a set `Z` of vectors of the plane that
does not depend on `θ`: the differences of the positions of the pieces of `K` at each level,
rescaled to unit size. A compact set of positive length meets its small translates in sets of
positive length, so `|planeLineProj θ z| ≥ δ` for all `z ∈ Z` and some `δ > 0`.

On the other hand `T` has nonempty interior, being self-similar of similarity dimension `1`
(`TauCeti.IFS.IsAttractor.interior_nonempty_iff_hausdorffMeasure_pos`). As `K` is totally
disconnected, the projection is not injective on `K`. Let `x ≠ y` be points of `K` with the same
projection. The pieces of level `n` containing them give `z ∈ Z` with
`z = r⁻¹ ^ n • (x - y) + O(1)`, so the norm of `z` is arbitrarily large while `planeLineProj θ z`
stays bounded. Hence there is a direction at distance `O(1 / ‖z‖)` from `θ` in which the projection
of `z` vanishes, and in the directions within `δ / ‖z‖` of it the projection of `z` is smaller than
`δ`. So the set of the directions in which `|planeLineProj θ z| ≥ δ` for all `z ∈ Z` is porous, and
null by Lebesgue's density theorem.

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

/-- An affine map of slope `r` multiplies lengths by `|r|`. -/
private theorem volume_image_mul_add (r a : ℝ) (s : Set ℝ) :
    volume ((fun x ↦ r * x + a) '' s) = ENNReal.ofReal |r| * volume s := by
  rw [← image_image (· + a) (r * ·) s, image_add_right, measure_preimage_add_right]
  exact (Measure.addHaar_smul volume r s).trans (by rw [finrank_self, pow_one])

variable [Fintype ι]

/-- The lengths of the images of `T` under the maps `x ↦ r * x + d i` add up to `#ι * |r|` times the
length of `T`. -/
private theorem sum_volume_image_mul_add (r : ℝ) (d : ι → ℝ) (T : Set ℝ) :
    ∑ i, volume ((fun x ↦ r * x + d i) '' T) =
      ENNReal.ofReal (Fintype.card ι * |r|) * volume T := by
  simp [volume_image_mul_add, ENNReal.ofReal_mul, mul_assoc]

/-- If `T` has positive length, the ratios of the maps of its system add up to at least one. -/
private theorem card_mul_eq_one (hT : IsCompact T) (h₀ : volume T ≠ 0)
    (hinv : ⋃ i, (fun x ↦ r * x + d i) '' T = T) (hr : Fintype.card ι * |r| ≤ 1) :
    Fintype.card ι * |r| = 1 := by
  refine hr.antisymm ?_
  have h : 1 * volume T ≤ ENNReal.ofReal (Fintype.card ι * |r|) * volume T := by
    calc 1 * volume T = volume (⋃ i, (fun x ↦ r * x + d i) '' T) := by rw [hinv, one_mul]
      _ ≤ ∑ i, volume ((fun x ↦ r * x + d i) '' T) := measure_iUnion_fintype_le _ _
      _ = _ := sum_volume_image_mul_add r d T
  exact ENNReal.one_le_ofReal.1 ((ENNReal.mul_le_mul_iff_left h₀ hT.measure_ne_top).1 h)

/-- The images of `T` under the maps of its system overlap in null sets, because their lengths add
up to at most the length of `T`. -/
private theorem pairwise_aedisjoint_image (hT : IsCompact T)
    (hinv : ⋃ i, (fun x ↦ r * x + d i) '' T = T) (hr : Fintype.card ι * |r| ≤ 1) :
    Pairwise (AEDisjoint volume on fun i ↦ (fun x ↦ r * x + d i) '' T) := by
  have hc (i : ι) : IsCompact ((fun x ↦ r * x + d i) '' T) := hT.image (by fun_prop)
  refine pairwise_aedisjoint_of_sum_measure_le (fun i ↦ (hc i).measurableSet.nullMeasurableSet)
    (fun i ↦ (hc i).measure_ne_top) ?_
  rw [hinv, sum_volume_image_mul_add]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hr)

omit [Fintype ι] in
/-- If the image of `T` under the map with translation part `d j` and the translate by `a` of the
image with translation part `d i` overlap in a null set, then so do `T` and its translate by
`r⁻¹ * (a + d i - d j)`, as one sees by applying the inverse of the former map. -/
private theorem aedisjoint_image_add (hr₀ : r ≠ 0) {i j : ι} {a : ℝ}
    (h : AEDisjoint volume ((fun x ↦ r * x + d j) '' T)
      ((· + a) '' ((fun x ↦ r * x + d i) '' T))) :
    AEDisjoint volume T ((· + r⁻¹ * (a + d i - d j)) '' T) := by
  have hsub : (fun x ↦ r * x + d j) '' (T ∩ (· + r⁻¹ * (a + d i - d j)) '' T) ⊆
      (fun x ↦ r * x + d j) '' T ∩ (· + a) '' ((fun x ↦ r * x + d i) '' T) := by
    rintro _ ⟨x, ⟨hx, y, hy, rfl⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, ?_⟩
    simp only
    field_simp
    ring
  have := measure_mono_null hsub h
  rw [volume_image_mul_add, mul_eq_zero] at this
  exact this.resolve_left (by simpa using hr₀)

/-- A compact set of positive length meets its small translates in a set of positive length. -/
private theorem exists_pos_forall_aedisjoint_le (hT : IsCompact T) (h₀ : volume T ≠ 0) :
    ∃ δ > 0, ∀ a, AEDisjoint volume T ((· + a) '' T) → δ ≤ |a| := by
  have hlim := tendsto_measure_vadd_sdiff_isCompact_isClosed (μ := volume) hT hT.isClosed
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    (hlim.eventually_lt_const (pos_iff_ne_zero.2 h₀))
  refine ⟨δ, hδ, fun a ha ↦ not_lt.1 fun hlt ↦ (h (y := a) (by simpa using hlt)).ne ?_⟩
  have himage : a +ᵥ T = (· + a) '' T := by simp_rw [← image_vadd, vadd_eq_add, add_comm]
  rw [himage, ha.measure_sdiff_right, image_add_right, measure_preimage_add_right]

/-- If `T` has positive length, then it has nonempty interior. -/
private theorem interior_nonempty_of_volume_ne_zero (hT : IsCompact T) (h₀ : volume T ≠ 0)
    (hr₀ : r ≠ 0) (hr₁ : |r| < 1) (hinv : ⋃ i, (fun x ↦ r * x + d i) '' T = T)
    (hr : Fintype.card ι * |r| ≤ 1) : (interior T).Nonempty := by
  have hdist (i : ι) (x y : ℝ) : dist (r * x + d i) (r * y + d i) = |r| * dist x y := by
    rw [dist_add_right, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
  let F : IFS ι ℝ :=
    { toFun := fun i x ↦ r * x + d i
      ratio := fun _ ↦ ‖r‖₊
      ratio_pos := fun _ ↦ by simpa using hr₀
      ratio_lt_one := fun _ ↦ by simpa [← NNReal.coe_lt_coe] using hr₁
      lipschitz := fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ (hdist i x y).le }
  have hF : F.IsSimilarity := ⟨hdist⟩
  have hK : F.IsAttractor T := ⟨hT, nonempty_of_measure_ne_zero h₀, hinv⟩
  refine (hK.interior_nonempty_iff_hausdorffMeasure_pos hF ?_).2 ?_
  · rw [← NNReal.coe_inj]
    simpa [F] using card_mul_eq_one hT h₀ hinv hr
  · simpa [hausdorffMeasure_real, pos_iff_ne_zero] using h₀

end Line

/-! ### Self-similar sets in the plane -/

/-- Let `K` be the union of its images under the maps `x ↦ r • x + b i`, and let `Z` contain
`r⁻¹ • (z + b i - b j)` for all `z ∈ Z`, and for `z = 0` if `i ≠ j`. Then for `x, y ∈ K` the vector
`r⁻¹ ^ n • (x - y)` differs from an element of `Z`, or from `0`, by a difference of points of
`K`. -/
private theorem exists_pow_smul_sub_sub_mem {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {r : ℝ} {b : ι → E} (hr₀ : r ≠ 0)
    (hinv : ⋃ i, (fun x ↦ r • x + b i) '' K = K)
    {Z : Set E} (hZ : ∀ z ∈ insert 0 Z, ∀ i j, z ≠ 0 ∨ i ≠ j → r⁻¹ • (z + b i - b j) ∈ Z)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (n : ℕ) :
    ∃ x' ∈ K, ∃ y' ∈ K, r⁻¹ ^ n • (x - y) - (x' - y') ∈ insert 0 Z := by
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
  obtain ⟨y, hy, hθy⟩ := exists_cos_eq_zero_abs_sub_le (θ - φ)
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
  obtain ⟨x', hx', y', hy', hz⟩ := exists_pow_smul_sub_sub_mem hr₀ hinv hZ hx hy n
  have hR' : ‖x' - y'‖ ≤ R + R := (norm_sub_le _ _).trans (add_le_add (hR _ hx') (hR _ hy'))
  have hnorm : max M 0 < ‖r⁻¹ ^ n • (x - y) - (x' - y')‖ := by
    have := norm_sub_norm_le (r⁻¹ ^ n • (x - y)) (x' - y')
    rw [norm_smul, norm_pow, Real.norm_eq_abs] at this
    linarith
  refine ⟨_, hz.resolve_left (norm_pos_iff.1 ((le_max_right _ _).trans_lt hnorm)),
    (le_max_left _ _).trans_lt hnorm, ?_⟩
  rw [map_sub, map_smul, map_sub, hxy, sub_self, smul_zero, zero_sub, abs_neg, ← Real.norm_eq_abs]
  exact ((planeLineProj θ).le_opNorm _).trans (by rwa [norm_planeLineProj, one_mul])

/-- **Projections of self-similar sets of similarity dimension at most one.** Let `K` be a compact
totally disconnected set in the plane that is the union of its images under the finitely many
homotheties `x ↦ r • x + b i`, where `|r| < 1` and the number of maps is at most `|r|⁻¹`. Then the
projection of `K` onto the line in the direction `(cos θ, sin θ)` has length zero for almost every
`θ`. -/
theorem ae_volume_image_planeLineProj_eq_zero_of_iUnion_image_eq (hK : IsCompact K)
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
    AEDisjoint volume (planeLineProj θ '' K)
      ((· + planeLineProj θ z) '' (planeLineProj θ '' K))}
  have hZ : ∀ z ∈ insert 0 Z, ∀ i j, z ≠ 0 ∨ i ≠ j → r⁻¹ • (z + b i - b j) ∈ Z := by
    intro z hz i j hij θ hθ
    simp only [map_smul, map_sub, map_add, smul_eq_mul]
    refine aedisjoint_image_add (d := fun i ↦ planeLineProj θ (b i)) hr₀ ?_
    rcases eq_or_ne z 0 with rfl | hz₀
    · simpa using pairwise_aedisjoint_image (hT θ) (hinvT θ) hr (hij.resolve_left (by simp)).symm
    · have hsub (i : ι) := (subset_iUnion (fun i ↦ (fun t ↦ r * t + planeLineProj θ (b i)) ''
        (planeLineProj θ '' K)) i).trans (hinvT θ).subset
      exact (hz.resolve_left hz₀ θ hθ).mono (hsub j) (image_mono (hsub i))
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  -- The directions whose projection overlaps all its translates by less than `(k + 1)⁻¹`.
  let S (k : ℕ) : Set ℝ := {θ | volume (planeLineProj θ '' K) ≠ 0 ∧
    ∀ z ∈ Z, 1 / ((k : ℝ) + 1) ≤ |planeLineProj θ z|}
  refine measure_mono_null (t := ⋃ k, S k) (fun θ hθ ↦ ?_) (measure_iUnion_null fun k ↦ ?_)
  · obtain ⟨δ, hδ, h⟩ := exists_pos_forall_aedisjoint_le (hT θ) hθ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact mem_iUnion.2 ⟨k, hθ, fun z hz ↦ hk.le.trans (h _ (hz θ hθ))⟩
  refine volume_eq_zero_of_forall_exists_lt_norm (R := R + R) (by positivity)
    (fun θ hθ ↦ hθ.2) fun θ hθ M ↦ ?_
  -- Two points of `K` with the same projection.
  obtain ⟨x, hx, y, hy, hxy, hne⟩ : ∃ x ∈ K, ∃ y ∈ K, planeLineProj θ x = planeLineProj θ y ∧
      x ≠ y := by
    by_contra! hinj
    refine (interior_nonempty_of_volume_ne_zero (hT θ) hθ.1 hr₀ hr₁ (hinvT θ) hr).ne_empty ?_
    exact isTotallyDisconnected_iff_interior_eq_empty.1 <| hKd.image_of_injOn hK
      (planeLineProj θ).continuous.continuousOn fun x hx y hy hxy ↦ hinj x hx y hy hxy
  exact exists_mem_lt_norm_abs_planeLineProj_le hr₀ hr₁ hinv hZ hR hx hy hne hxy M

end TauCeti
