/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LambdaTree.Basic
public import TauCeti.Topology.MetricSpace.Length

/-!
# Metric spaces as `ℝ`-metric spaces

The distance of a metric space `X` is a `Λ`-metric for `Λ = ℝ`, written
`TauCeti.LambdaMetric.ofDist X`. This file translates the notions of `Λ`-metric spaces into those
of metric spaces. A segment from `x` to `y` is the range of an isometry `[0, d(x, y)] → X` sending
`0` to `x` and `d(x, y)` to `y`, and the `ℝ`-metric is geodesic if and only if `X` is a geodesic
space. The metric `|a - b|` of `ℝ`, as a `Λ`-metric, is the one given by its distance, and an
isometry of metric spaces induces the distance of its domain.

The segments of `ℝ`-metric spaces are connected. So in a totally disconnected metric space, such
as a finite one, the only segments are the singletons.

## Main definitions

* `TauCeti.LambdaMetric.ofDist X`: the distance of a metric space `X`, as an `ℝ`-metric.

## Main results

* `Isometry.isSegment_ofDist_image_iff`: an isometry preserves and reflects segments.
* `TauCeti.LambdaMetric.isSegment_ofDist_iff`: the segments are the ranges of isometries from
  `[0, d(x, y)]`.
* `TauCeti.LambdaMetric.isSegment_ofDist_iff_exists_isGeodesicSegment`: the segments are the
  images of the geodesic segments parametrized by `[0, 1]`.
* `TauCeti.LambdaMetric.isGeodesic_ofDist_iff`: `ofDist X` is geodesic if and only if `X` is a
  geodesic space.
* `TauCeti.LambdaMetric.IsSegment.isConnected`: segments are connected.
* `TauCeti.LambdaMetric.isSegment_ofDist_iff_of_totallyDisconnectedSpace`: in a totally
  disconnected metric space a segment is a singleton.

## References

* I. Chiswell, *Introduction to Λ-trees*, World Scientific, 2001, §1.2.
-/

public section

open Set

namespace TauCeti.LambdaMetric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {σ : Set X} {x y : X}

variable (X) in
/-- The distance of a metric space `X`, as a `Λ`-metric for `Λ = ℝ`. -/
def ofDist : LambdaMetric ℝ X where
  toFun := dist
  refl' := dist_self
  symm' := dist_comm
  triangle' := dist_triangle
  eq_of_eq_zero' := eq_of_dist_eq_zero

@[simp]
theorem ofDist_apply (x y : X) : ofDist X x y = dist x y :=
  (rfl)

/-- The `ℝ`-metric given by the distance of `ℝ` is the metric `|a - b|`. -/
theorem ofDist_real : ofDist ℝ = self ℝ :=
  ext fun a b => by rw [ofDist_apply, self_apply, Real.dist_eq]

/-- The `ℝ`-metric induced by an isometry of metric spaces is the distance of its domain. -/
theorem _root_.Isometry.comap_ofDist {f : Y → X} (hf : Isometry f) :
    (ofDist X).comap f hf.injective = ofDist Y :=
  ext fun a b => by rw [comap_apply, ofDist_apply, ofDist_apply, hf.dist_eq]

/-- A subset of `Y` is a segment if and only if its image under an isometry `f : Y → X` is a
segment. -/
theorem _root_.Isometry.isSegment_ofDist_image_iff {f : Y → X} (hf : Isometry f) {τ : Set Y}
    {a b : Y} :
    (ofDist X).IsSegment (f '' τ) (f a) (f b) ↔ (ofDist Y).IsSegment τ a b := by
  rw [← isSegment_comap_iff (hf := hf.injective), hf.comap_ofDist]

/-- A segment of a metric space from `x` to `y` is the range of an isometry `[0, d(x, y)] → X`
sending `0` to `x` and `d(x, y)` to `y`. -/
theorem isSegment_ofDist_iff :
    (ofDist X).IsSegment σ x y ↔ ∃ f : Icc (0 : ℝ) (dist x y) → X, Isometry f ∧
      f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = x ∧ f ⟨dist x y, right_mem_Icc.2 dist_nonneg⟩ = y ∧
        range f = σ := by
  simp only [isSegment_iff, isometricOn_iff, ofDist_apply]
  constructor
  · rintro ⟨f, h0, h1, hf, hσ⟩
    refine ⟨fun s => f s, Isometry.of_dist_eq fun s t => ?_, h0, h1, ?_⟩
    · rw [hf s s.property t t.property, Subtype.dist_eq, Real.dist_eq]
    · rw [← hσ, image_eq_range]
  · rintro ⟨f, hf, h0, h1, hσ⟩
    refine ⟨IccExtend dist_nonneg f, (IccExtend_left _ _).trans h0, (IccExtend_right _ _).trans h1,
      fun s hs t ht => ?_, ?_⟩
    · rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht, hf.dist_eq, Subtype.dist_eq,
        Real.dist_eq]
    · simp only [← hσ, image_eq_range, IccExtend_val]

/-- The segments of a metric space from `x` to `y` are the images of the geodesic segments from `x`
to `y` parametrized by `[0, 1]`. -/
theorem isSegment_ofDist_iff_exists_isGeodesicSegment :
    (ofDist X).IsSegment σ x y ↔ ∃ γ : ℝ → X, IsGeodesicSegment γ x y ∧ γ '' Icc 0 1 = σ := by
  have himage : (· * dist x y) '' Icc (0 : ℝ) 1 = Icc 0 (dist x y) := by
    rw [image_mul_right_Icc zero_le_one dist_nonneg, zero_mul, one_mul]
  constructor
  · intro h
    simp only [isSegment_iff, isometricOn_iff, ofDist_apply] at h
    obtain ⟨f, h0, h1, hf, rfl⟩ := h
    have hmem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * dist x y ∈ Icc 0 (dist x y) :=
      himage ▸ mem_image_of_mem _ hs
    refine ⟨fun s => f (s * dist x y), ⟨by simpa using h0, by simpa using h1,
      fun s hs t ht => ?_⟩, ?_⟩
    · rw [hf _ (hmem hs) _ (hmem ht), ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    · rw [← himage, image_image]
  · rintro ⟨γ, hγ, rfl⟩
    rcases eq_or_ne x y with rfl | hxy
    · refine isSegment_self_iff.2 (Subset.antisymm ?_
        (singleton_subset_iff.2 ⟨0, left_mem_Icc.2 zero_le_one, hγ.source⟩))
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_singleton_iff, eq_comm, ← dist_eq_zero, hγ.dist_source_apply ht, dist_self, mul_zero]
    have hd : dist x y ≠ 0 := dist_ne_zero.2 hxy
    simp only [isSegment_iff, isometricOn_iff, ofDist_apply]
    refine ⟨fun s => γ (s / dist x y), by simpa using hγ.source, by simpa [hd] using hγ.target,
      fun s hs t ht => hγ.dist_apply_div hs ht, ?_⟩
    rw [← himage, image_image]
    exact image_congr fun s _ => by rw [mul_div_cancel_right₀ _ hd]

/-- The distance of `X` is geodesic as an `ℝ`-metric if and only if `X` is a geodesic space. -/
@[simp]
theorem isGeodesic_ofDist_iff : (ofDist X).IsGeodesic ↔ IsGeodesicSpace X := by
  simp only [isGeodesic_iff, isSegment_ofDist_iff_exists_isGeodesicSegment]
  exact ⟨fun h => ⟨fun x y => let ⟨_, γ, hγ, _⟩ := h x y; ⟨γ, hγ⟩⟩,
    fun h x y => let ⟨γ, hγ⟩ := h.exists_isGeodesicSegment x y; ⟨_, γ, hγ, rfl⟩⟩

/-- The segments of a metric space are connected. -/
theorem IsSegment.isConnected (h : (ofDist X).IsSegment σ x y) : IsConnected σ := by
  obtain ⟨γ, hγ, rfl⟩ := isSegment_ofDist_iff_exists_isGeodesicSegment.1 h
  exact (isConnected_Icc zero_le_one).image γ hγ.continuousOn

/-- In a totally disconnected metric space, a segment is a singleton. In particular distinct
points are not joined by a segment. -/
theorem isSegment_ofDist_iff_of_totallyDisconnectedSpace [TotallyDisconnectedSpace X] :
    (ofDist X).IsSegment σ x y ↔ x = y ∧ σ = {x} := by
  refine ⟨fun h => ?_, fun ⟨hxy, hσ⟩ => hxy ▸ isSegment_self_iff.2 hσ⟩
  obtain rfl := h.isConnected.isPreconnected.subsingleton h.left_mem h.right_mem
  exact ⟨rfl, isSegment_self_iff.1 h⟩

end TauCeti.LambdaMetric
