/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.FullSimplex
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Euclidean barycentric simplex

The image of the standard simplex in Euclidean barycentric coordinates has finite
normalized Hausdorff measure in its own dimension. The proof maps the full-dimensional
standard simplex to this image by inserting the missing weight as an affine coordinate.
-/

public section

noncomputable section

open Convexity MeasureTheory Set WithLp
open scoped ENNReal

namespace TauCeti.Convexity
open _root_.Convexity.StdSimplex

/-- The standard simplex embedded by Euclidean barycentric weights. -/
def euclideanWeightSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  range (fun x : StdSimplex ℝ (Fin (n + 1)) ↦ toLp 2 (⇑x.weights))

/-- The standard simplex is homeomorphic to its Euclidean weight image. -/
def euclideanWeightHomeomorph (n : ℕ) :
    StdSimplex ℝ (Fin (n + 1)) ≃ₜ euclideanWeightSimplex n :=
  ((PiLp.homeomorph 2 (fun _ : Fin (n + 1) ↦ ℝ)).symm.isEmbedding.comp
    (isEmbedding_toFun_comp_weights ℝ _)).toHomeomorph

/-- The weight homeomorphism has the original weights as Euclidean coordinates. -/
@[simp]
theorem euclideanWeightHomeomorph_val (n : ℕ) (x : StdSimplex ℝ (Fin (n + 1))) :
    (euclideanWeightHomeomorph n x).val = toLp 2 (⇑x.weights) := by
  unfold euclideanWeightHomeomorph
  rfl

/-- The Euclidean weight simplex has finite normalized Hausdorff measure in its own
dimension. The full-dimensional simplex parametrizes it by an affine map. -/
theorem euclideanHausdorffMeasure_euclideanWeightSimplex_lt_top (n : ℕ) :
    μHE[n] (euclideanWeightSimplex n) < ⊤ := by
  let D := EuclideanSpace ℝ (Fin n)
  let L : D →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (Fin.cons
        (-(∑ i, (EuclideanSpace.proj i : D →L[ℝ] ℝ))) fun i ↦ EuclideanSpace.proj i))
  let p : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hp : Isometry (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ p + x) :=
    Isometry.of_dist_eq fun x y ↦ dist_add_left _ _ _
  have hl := hp.lipschitzWith.comp L.lipschitzWith
  have ha (x : TauCeti.fullSimplex n) :
      p + L x.val = toLp 2 (⇑(TauCeti.fullSimplexEquivStdSimplex n x).weights) := by
    ext i
    cases i using Fin.cases
    · simp [p, L, TauCeti.fullSimplexEquivStdSimplex_weights_zero, sub_eq_add_neg,
        EuclideanSpace.proj, PiLp.proj, PiLp.projₗ]
      rfl
    · simp [p, L, TauCeti.fullSimplexEquivStdSimplex_weights_succ, EuclideanSpace.proj,
        PiLp.proj, PiLp.projₗ]
      rfl
  have he : euclideanWeightSimplex n = (fun x : D ↦ p + L x) '' TauCeti.fullSimplex n := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := (TauCeti.fullSimplexEquivStdSimplex n).surjective x
      exact ⟨z.val, z.property, ha z⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨TauCeti.fullSimplexEquivStdSimplex n ⟨x, hx⟩, (ha ⟨x, hx⟩).symm⟩
  rw [he]
  refine (hl.lipschitzOnWith.euclideanHausdorffMeasure_image_le n).trans_lt ?_
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    (TauCeti.isCompact_fullSimplex n).measure_lt_top

end TauCeti.Convexity
