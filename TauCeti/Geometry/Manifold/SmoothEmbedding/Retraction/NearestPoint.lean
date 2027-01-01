/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Retraction.Controlled
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import TauCeti.Topology.MetricSpace.Reach
import TauCeti.Analysis.InnerProductSpace.Projection.NearestPoint
import TauCeti.Geometry.Manifold.TubularNeighborhood.NearestPoint

/-!
# Nearest-point retractions of embedded manifolds

Let `V` be a real normed space. A smooth retractive embedding `e : M → V` with retraction
`r : U → M` is a *nearest-point* one when `e (r z)` is a point of the image of `e` nearest to `z`,
for every `z ∈ U`. This is `TauCeti.SmoothRetractiveEmbedding.IsNearestPoint`. When `V` is an inner
product space, the differential of `e ∘ r` at a point `e x` of the image, for such a retraction, is
the orthogonal projection of `V` onto the tangent space `de_x (T_x M)`. For a general retraction
this differential is an idempotent with the same range, but it need not be symmetric.

A compact manifold without boundary embedded in a finite-dimensional inner product space has a
nearest-point retraction, defined on the `δ`-neighbourhood of the image for some `δ > 0`, and
`e ∘ r` agrees on the `δ / 2`-neighbourhood with a compactly supported smooth map of the ambient
space. By the Whitney embedding theorem every smooth compact Hausdorff manifold without boundary has
such an embedding into a Euclidean space.

## Main results

* `TauCeti.SmoothRetractiveEmbedding.IsNearestPoint.projection_mem_nearestPoints`: for a
  nearest-point retraction, `e (r z)` belongs to `TauCeti.nearestPoints (range e) z`.
* `TauCeti.SmoothRetractiveEmbedding.IsNearestPoint.fderiv_projection`: the differential of a
  nearest-point retraction at a point of the image is the orthogonal projection onto the tangent
  space.
* `TauCeti.exists_smoothRetractiveEmbedding_isNearestPoint`: the nearest-point retraction of an
  embedded compact manifold without boundary, with a controlling map.
* `TauCeti.exists_smoothRetractiveEmbedding_euclidean`: every smooth compact Hausdorff
  manifold without boundary has a smooth retractive embedding into a Euclidean space with
  nearest-point retraction and a controlling map.
-/

public section

open Function Manifold Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothRetractiveEmbedding

/-- The retraction of the smooth retractive embedding `e` sends every point `z` of its domain to a
point `y` such that `e y` is a point of the image nearest to `z`: `dist z (e y) ≤ dist z (e y')` for
every `y'`. -/
def IsNearestPoint (e : SmoothRetractiveEmbedding I 𝓘(ℝ, F) n M F) : Prop :=
  ∀ z : e.nhd, IsMinOn (fun y ↦ dist (z : F) (e y)) univ (e.retract z)

section NormedSpace

variable {e : SmoothRetractiveEmbedding I 𝓘(ℝ, F) n M F}

/-- A retraction is a nearest-point retraction when no point of the image is closer to `z` than
the retraction of `z`. -/
theorem isNearestPoint_iff :
    e.IsNearestPoint ↔ ∀ z ∈ e.nhd, ∀ y, ‖z - e.projection z‖ ≤ ‖z - e y‖ := by
  simp only [IsNearestPoint, isMinOn_univ_iff, Subtype.forall, dist_eq_norm]
  exact forall₂_congr fun z hz ↦ by rw [e.projection_of_mem hz]

/-- For a nearest-point retraction `r`, the point `e (r z)` is a nearest point of the image of `e`
to `z`. -/
theorem IsNearestPoint.projection_mem_nearestPoints (h : e.IsNearestPoint) {z : F}
    (hz : z ∈ e.nhd) : e.projection z ∈ nearestPoints (range e) z :=
  mem_nearestPoints_iff_forall_dist_le.2 ⟨e.projection_mem_range hz, forall_mem_range.2 fun y ↦ by
    simpa only [dist_eq_norm] using isNearestPoint_iff.1 h z hz y⟩

/-- The distance from `z` to its retraction is the distance from `z` to the image. -/
theorem IsNearestPoint.norm_sub_projection (h : e.IsNearestPoint) {z : F} (hz : z ∈ e.nhd) :
    ‖z - e.projection z‖ = infDist z (range e) := by
  rw [← dist_eq_norm]
  exact (mem_nearestPoints_iff.1 (h.projection_mem_nearestPoints hz)).2

end NormedSpace

/-- **The differential of a nearest-point retraction.** At a point `e x` of the image, the
differential of `e ∘ r`, for a nearest-point retraction `r`, is the orthogonal projection onto the
tangent space `de_x (T_x M)`, which in particular admits an orthogonal projection. -/
theorem IsNearestPoint.fderiv_projection {e : SmoothRetractiveEmbedding I 𝓘(ℝ, V) n M V}
    (h : e.IsNearestPoint) (hn : n ≠ 0) (x : M) :
    ∃ _ : (mvfderiv I e x).range.HasOrthogonalProjection,
      fderiv ℝ e.projection (e x) = (mvfderiv I e x).range.starProjection := by
  have hd : HasFDerivAt e.projection (fderiv ℝ e.projection (e x)) (e x) :=
    ((e.contMDiffAt_projection x).mdifferentiableAt hn).differentiableAt.hasFDerivAt
  have hnear : ∀ᶠ z in 𝓝 (e x), ‖z - e.projection z‖ ≤ ‖z - e x‖ :=
    Filter.eventually_of_mem (e.nhd.isOpen.mem_nhds (e.apply_mem_nhd x)) fun z hz ↦
      isNearestPoint_iff.1 h z hz x
  rw [← e.range_fderiv_projection hn x]
  exact hd.eq_starProjection_of_eventually_norm_sub_le (e.isIdempotentElem_fderiv_projection hn x)
    hnear

end SmoothRetractiveEmbedding

section Compact

open SmoothRetractiveEmbedding

variable [I.Boundaryless] [CompactSpace M]

/-- **Compact submanifolds of a finite-dimensional inner product space are retractive.** Let `f` be
an injective `C^(n + 1)` immersion of a compact manifold without boundary into a
finite-dimensional inner product space. For some `δ > 0` it carries a `C^n` nearest-point retraction
defined on the `δ`-neighbourhood of its image, and is controlled with width `δ` by a map which is
`C^m`, for a given `1 ≤ m ≤ n`, has compact support, and has bounded derivatives of order at
most `m`. -/
theorem exists_smoothRetractiveEmbedding_isNearestPoint [FiniteDimensional ℝ V]
    [IsManifold I (n + 1) M] {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) (n + 1) f)
    (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) f x)) (hinj : Injective f)
    {m : ℕ∞} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ e : SmoothRetractiveEmbedding I 𝓘(ℝ, V) n M V, ⇑e = f ∧ e.IsNearestPoint ∧
      ∃ δ > 0, (e.nhd : Set V) = thickening δ (range f) ∧ ∃ Q : V → V, e.IsControlledBy δ Q ∧
        ContDiff ℝ m Q ∧ HasCompactSupport Q ∧
        ∀ k : ℕ, k ≤ m → ∃ C, ∀ z, ‖iteratedFDeriv ℝ k Q z‖ ≤ C := by
  have hn : 1 ≤ n := le_trans (by exact_mod_cast hm) hmn
  suffices h : ∃ e : SmoothRetractiveEmbedding I 𝓘(ℝ, V) n M V, ⇑e = f ∧ e.IsNearestPoint ∧
      ∃ δ > 0, (e.nhd : Set V) = thickening δ (range f) by
    obtain ⟨e, he, hmin, δ, hδ, hnhd⟩ := h
    exact ⟨e, he, hmin, δ, hδ, hnhd,
      e.exists_isControlledBy_of_thickening_subset hδ (by rw [hnhd, he]) hm hmn⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · -- The empty manifold is retracted on the empty set.
    refine ⟨{ nhd := ⊥
              incl := ⟨isEmptyElim, continuous_of_const isEmptyElim⟩
              retract := ⟨fun z ↦ (Opens.mem_bot.1 z.property).elim,
                continuous_of_const fun z ↦ (Opens.mem_bot.1 z.property).elim⟩
              retract_incl := isEmptyElim
              contMDiff_coe_incl := isEmptyElim
              contMDiff_retract := fun z ↦ (Opens.mem_bot.1 z.property).elim },
      funext isEmptyElim, fun z ↦ (Opens.mem_bot.1 z.property).elim, 1, one_pos, ?_⟩
    simp [range_eq_empty]
  · obtain ⟨δ, hδ, r, hr, hrf, hmin, -⟩ :=
      exists_contMDiffOn_nearestPoint_retraction_of_injective hf hn himm hinj
    refine ⟨.ofContMDiffOn f (hf.of_le le_self_add) ⟨_, isOpen_thickening⟩
      (self_subset_thickening hδ _) r hr hrf, coe_ofContMDiffOn, fun z ↦ ?_, δ, hδ, ?_⟩
    · rw [coe_ofContMDiffOn, retract_ofContMDiffOn]
      exact hmin z
    · rw [nhd_ofContMDiffOn, Opens.coe_mk]

/-- **Compact manifolds have controlled retractive embeddings.** Every smooth compact
Hausdorff manifold without boundary has a smooth embedding into a Euclidean space with a smooth
nearest-point retraction, defined on the `δ`-neighbourhood of the image for some `δ > 0`. The
embedding is controlled with width `δ` by a smooth map with compact support, all of whose
derivatives are bounded. -/
theorem exists_smoothRetractiveEmbedding_euclidean [T2Space M] [IsManifold I ∞ M] :
    ∃ (N : ℕ) (e : SmoothRetractiveEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ M
      (EuclideanSpace ℝ (Fin N))), e.IsNearestPoint ∧
      ∃ δ > 0, (e.nhd : Set (EuclideanSpace ℝ (Fin N))) = thickening δ (range e) ∧
        ∃ Q, e.IsControlledBy δ Q ∧ ContDiff ℝ ∞ Q ∧ HasCompactSupport Q ∧
          ∀ k : ℕ, ∃ C, ∀ z, ‖iteratedFDeriv ℝ k Q z‖ ≤ C := by
  obtain ⟨N, f, hf, hinj, himm⟩ : ∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f ∧ Injective f ∧
        ∀ x, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x) := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨0, isEmptyElim, isEmptyElim, injective_of_subsingleton _, isEmptyElim⟩
    · have : FiniteDimensional ℝ E := .of_locallyCompact_manifold (M := M) I
      obtain ⟨N, f, hf, hemb, himm⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
      exact ⟨N, f, hf, hemb.injective, himm⟩
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  obtain ⟨e, rfl, hmin, δ, hδ, hnhd, Q, hQ, hQs, hQc, hbound⟩ :=
    exists_smoothRetractiveEmbedding_isNearestPoint (n := ∞) (m := ⊤) (by simpa using hf)
      himm hinj le_top le_rfl
  exact ⟨N, e, hmin, δ, hδ, hnhd, Q, hQ, hQs, hQc, fun k ↦ hbound k le_top⟩

end Compact

end TauCeti
