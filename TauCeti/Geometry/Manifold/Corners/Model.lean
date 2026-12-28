/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The faces of the Euclidean quadrant model

A face `{z | z i = 0}` of the quadrant `[0, ∞)^(m + 1)` is a copy of the quadrant `[0, ∞)^m` one
dimension down: deleting the vanishing coordinate `i` identifies them. This file provides the
coordinate maps realising this identification, for use by charts of faces of manifolds modelled on
the quadrant `𝓡c (m + 1)`, in the same way as `TauCeti.Geometry.Manifold.Boundary.Model` does for
the boundary hyperplane of the half-space model `𝓡∂ (n + 1)`.

## Main definitions

* `TauCeti.euclideanQuadrantFaceParam i`: insertion of a zero coordinate in slot `i`, the extension
  by zero along `Fin.succAboveEmb i`.
* `TauCeti.euclideanQuadrantFaceProj i`: deletion of the coordinate `i`. On the hyperplane
  `z i = 0` it inverts `TauCeti.euclideanQuadrantFaceParam i`.
* `TauCeti.euclideanQuadrantFaceNormalEquiv i`: the identification of
  `EuclideanSpace ℝ (Fin m) × ℝ` with `EuclideanSpace ℝ (Fin (m + 1))` which extends
  `TauCeti.euclideanQuadrantFaceParam i` by the normal coordinate in slot `i`.
* `TauCeti.euclideanQuadrantFaceInclusion i`: the inclusion of the quadrant of dimension `m` onto
  the face `z i = 0` of the quadrant of dimension `m + 1`.
* `TauCeti.euclideanQuadrantFaceRetract i`: the retraction of the quadrant of dimension `m + 1`
  onto its face `z i = 0`, read in the quadrant of dimension `m`; it inverts
  `TauCeti.euclideanQuadrantFaceInclusion i` on that face.

Inserting two zero coordinates in either order gives the same parametrization of a
codimension-two corner (`TauCeti.euclideanQuadrantFaceParam_comp_faceParam`).
-/

public section

noncomputable section

open Set

open scoped Manifold

namespace TauCeti

variable {m : ℕ}

/-- Insert a zero in slot `i`. This parametrizes the coordinate hyperplane `z i = 0` of
`EuclideanSpace ℝ (Fin (m + 1))` by `EuclideanSpace ℝ (Fin m)`, and maps the quadrant of
dimension `m` onto the face `z i = 0` of the quadrant of dimension `m + 1`. It is the extension by
zero `LinearIsometry.piLpExtendByZero` along `Fin.succAboveEmb i`. -/
def euclideanQuadrantFaceParam (i : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (LinearIsometry.piLpExtendByZero 2 ℝ ℝ i.succAboveEmb).toContinuousLinearMap

@[simp]
theorem euclideanQuadrantFaceParam_apply_self (i : Fin (m + 1)) (q : EuclideanSpace ℝ (Fin m)) :
    euclideanQuadrantFaceParam i q i = 0 := by
  simp [euclideanQuadrantFaceParam, Function.extend_apply']

@[simp]
theorem euclideanQuadrantFaceParam_apply_succAbove (i : Fin (m + 1))
    (q : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    euclideanQuadrantFaceParam i q (i.succAbove k) = q k := by
  simp [euclideanQuadrantFaceParam, Fin.succAbove_right_injective.extend_apply]

/-- Delete the coordinate `i`. On the hyperplane `z i = 0` this inverts
`TauCeti.euclideanQuadrantFaceParam i`. -/
def euclideanQuadrantFaceProj (i : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun z := WithLp.toLp 2 (Fin.removeNth i z)
      map_add' z z' := by ext k; simp [Fin.removeNth]
      map_smul' c z := by ext k; simp [Fin.removeNth] }

@[simp]
theorem euclideanQuadrantFaceProj_apply (i : Fin (m + 1)) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (k : Fin m) : euclideanQuadrantFaceProj i z k = z (i.succAbove k) := by
  simp [euclideanQuadrantFaceProj, Fin.removeNth]

@[simp]
theorem euclideanQuadrantFaceProj_faceParam (i : Fin (m + 1)) (q : EuclideanSpace ℝ (Fin m)) :
    euclideanQuadrantFaceProj i (euclideanQuadrantFaceParam i q) = q := by
  ext k
  simp

@[simp]
theorem euclideanQuadrantFaceParam_faceProj {i : Fin (m + 1)}
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z i = 0) :
    euclideanQuadrantFaceParam i (euclideanQuadrantFaceProj i z) = z := by
  ext j
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j <;> simp [hz]

/-- Identify `EuclideanSpace ℝ (Fin m) × ℝ` with `EuclideanSpace ℝ (Fin (m + 1))` by placing the
real factor in slot `i` and the first factor in the other slots. The first factor parametrizes the
coordinate hyperplane `z i = 0` through `TauCeti.euclideanQuadrantFaceParam i`
(`TauCeti.euclideanQuadrantFaceNormalEquiv_apply_zero_eq_faceParam`), and the second is the
normal coordinate `z i`. -/
def euclideanQuadrantFaceNormalEquiv (i : Fin (m + 1)) :
    (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  .ofContinuousLinearMap
    ((euclideanQuadrantFaceParam i).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)))
    ((euclideanQuadrantFaceProj i).prod (EuclideanSpace.proj i))
    (ContinuousLinearMap.ext fun z ↦ by
      ext j
      refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
      · simp
      · simp [Fin.succAbove_ne])
    (ContinuousLinearMap.ext fun p ↦ by
      ext k
      · simp [Fin.succAbove_ne]
      · simp)

theorem euclideanQuadrantFaceNormalEquiv_apply (i : Fin (m + 1))
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    euclideanQuadrantFaceNormalEquiv i p =
      euclideanQuadrantFaceParam i p.1 + p.2 • EuclideanSpace.single i 1 :=
  (rfl)

/-- The equivalence `TauCeti.euclideanQuadrantFaceNormalEquiv i` places the normal coordinate in
slot `i`. -/
@[simp]
theorem euclideanQuadrantFaceNormalEquiv_apply_self (i : Fin (m + 1))
    (p : EuclideanSpace ℝ (Fin m) × ℝ) : euclideanQuadrantFaceNormalEquiv i p i = p.2 := by
  simp [euclideanQuadrantFaceNormalEquiv_apply]

/-- The equivalence `TauCeti.euclideanQuadrantFaceNormalEquiv i` places the coordinates of the
first factor in the slots other than `i`. -/
@[simp]
theorem euclideanQuadrantFaceNormalEquiv_apply_succAbove (i : Fin (m + 1))
    (p : EuclideanSpace ℝ (Fin m) × ℝ) (k : Fin m) :
    euclideanQuadrantFaceNormalEquiv i p (i.succAbove k) = p.1 k := by
  simp [euclideanQuadrantFaceNormalEquiv_apply, Fin.succAbove_ne]

@[simp]
theorem euclideanQuadrantFaceNormalEquiv_symm_apply (i : Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin (m + 1))) :
    (euclideanQuadrantFaceNormalEquiv i).symm z = (euclideanQuadrantFaceProj i z, z i) :=
  (rfl)

/-- On the hyperplane `EuclideanSpace ℝ (Fin m) × {0}` the equivalence
`TauCeti.euclideanQuadrantFaceNormalEquiv i` is the insertion of a zero coordinate in slot `i`. -/
@[simp]
theorem euclideanQuadrantFaceNormalEquiv_apply_zero_eq_faceParam (i : Fin (m + 1))
    (q : EuclideanSpace ℝ (Fin m)) :
    euclideanQuadrantFaceNormalEquiv i (q, 0) = euclideanQuadrantFaceParam i q := by
  ext j
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j <;> simp

/-- On the quadrant, `TauCeti.euclideanQuadrantFaceParam i` takes values in the quadrant. -/
theorem euclideanQuadrantFaceParam_nonneg (i : Fin (m + 1)) (q : EuclideanQuadrant m)
    (j : Fin (m + 1)) : 0 ≤ euclideanQuadrantFaceParam i q.val j := by
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
  · simp
  · simpa using q.property k

/-- The inclusion of the quadrant of dimension `m` onto the face `z i = 0` of the quadrant of
dimension `m + 1`: reinsert a zero coordinate in slot `i`. -/
def euclideanQuadrantFaceInclusion (i : Fin (m + 1)) (q : EuclideanQuadrant m) :
    EuclideanQuadrant (m + 1) :=
  ⟨euclideanQuadrantFaceParam i q.val, euclideanQuadrantFaceParam_nonneg i q⟩

@[simp]
theorem coe_euclideanQuadrantFaceInclusion (i : Fin (m + 1)) (q : EuclideanQuadrant m) :
    (euclideanQuadrantFaceInclusion i q).val = euclideanQuadrantFaceParam i q.val :=
  (rfl)

@[fun_prop]
theorem continuous_euclideanQuadrantFaceInclusion (i : Fin (m + 1)) :
    Continuous (euclideanQuadrantFaceInclusion (m := m) i) :=
  ((euclideanQuadrantFaceParam i).continuous.comp continuous_subtypeVal).subtype_mk _

/-- The retraction of the quadrant of dimension `m + 1` onto its face `z i = 0`, read in the
quadrant of dimension `m`: delete the coordinate `i`. On the face it inverts
`TauCeti.euclideanQuadrantFaceInclusion i`. -/
def euclideanQuadrantFaceRetract (i : Fin (m + 1)) (z : EuclideanQuadrant (m + 1)) :
    EuclideanQuadrant m :=
  ⟨euclideanQuadrantFaceProj i z.val, fun k ↦ by simpa using z.property (i.succAbove k)⟩

@[simp]
theorem coe_euclideanQuadrantFaceRetract (i : Fin (m + 1)) (z : EuclideanQuadrant (m + 1)) :
    (euclideanQuadrantFaceRetract i z).val = euclideanQuadrantFaceProj i z.val :=
  (rfl)

@[fun_prop]
theorem continuous_euclideanQuadrantFaceRetract (i : Fin (m + 1)) :
    Continuous (euclideanQuadrantFaceRetract (m := m) i) :=
  ((euclideanQuadrantFaceProj i).continuous.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem euclideanQuadrantFaceRetract_faceInclusion (i : Fin (m + 1)) (q : EuclideanQuadrant m) :
    euclideanQuadrantFaceRetract i (euclideanQuadrantFaceInclusion i q) = q :=
  Subtype.ext <| by simp

@[simp]
theorem euclideanQuadrantFaceInclusion_faceRetract {i : Fin (m + 1)}
    {z : EuclideanQuadrant (m + 1)} (hz : z.val i = 0) :
    euclideanQuadrantFaceInclusion i (euclideanQuadrantFaceRetract i z) = z :=
  Subtype.ext <| by simp [hz]

/-- Deleting the coordinate `i` commutes with the model embeddings. -/
theorem modelWithCornersEuclideanQuadrant_euclideanQuadrantFaceRetract (i : Fin (m + 1))
    (z : EuclideanQuadrant (m + 1)) :
    (𝓡c m) (euclideanQuadrantFaceRetract i z) = euclideanQuadrantFaceProj i ((𝓡c (m + 1)) z) := by
  simp

/-- Reinserting the zero coordinate commutes with the model embeddings. -/
@[simp]
theorem modelWithCornersEuclideanQuadrant_symm_euclideanQuadrantFaceParam (i : Fin (m + 1))
    (q : EuclideanQuadrant m) :
    (𝓡c (m + 1)).symm (euclideanQuadrantFaceParam i q.val) =
      euclideanQuadrantFaceInclusion i q := by
  rw [← coe_euclideanQuadrantFaceInclusion, ← modelWithCornersEuclideanQuadrant_apply,
    ModelWithCorners.left_inv]

/-- The insertion of a zero coordinate in slot `i` takes a vector into the range of the quadrant
model exactly when the vector lies in the range of the quadrant model one dimension down. -/
theorem euclideanQuadrantFaceParam_mem_range_iff (i : Fin (m + 1))
    {y : EuclideanSpace ℝ (Fin m)} :
    euclideanQuadrantFaceParam i y ∈ range (𝓡c (m + 1)) ↔ y ∈ range (𝓡c m) := by
  rw [range_modelWithCornersEuclideanQuadrant, range_modelWithCornersEuclideanQuadrant]
  refine ⟨fun hy k ↦ by simpa using hy (i.succAbove k), fun hy j ↦ ?_⟩
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
  · simp
  · simpa using hy k

/-- Every coordinate is nonnegative on the quadrant, so every coordinate gives faces. -/
theorem nonneg_of_mem_range_modelWithCornersEuclideanQuadrant (i : Fin m) :
    ∀ z ∈ range (𝓡c m), 0 ≤ z i := by
  rw [range_modelWithCornersEuclideanQuadrant]
  exact fun _ hz ↦ hz i

/-- The quadrant model sends a point to the frontier of its range exactly when the point has a
vanishing coordinate. -/
theorem modelWithCornersEuclideanQuadrant_mem_frontier_range_iff (z : EuclideanQuadrant m) :
    (𝓡c m) z ∈ frontier (range (𝓡c m)) ↔ ∃ i, z.val i = 0 := by
  rw [frontier_range_modelWithCornersEuclideanQuadrant, modelWithCornersEuclideanQuadrant_apply]
  simp only [mem_ofPred_eq, eq_comm (a := (0 : ℝ))]
  exact and_iff_right z.property

/-- The two coordinate parametrizations of a corner agree: inserting zero in two distinct
slots commutes after renumbering the second slot. The orientation cancellation uses these
same two orders and the same coordinates on their common domain. -/
theorem euclideanQuadrantFaceParam_comp_faceParam {n : ℕ}
    (i : Fin (n + 1 + 1)) (j : Fin (n + 1)) :
    (euclideanQuadrantFaceParam i).comp (euclideanQuadrantFaceParam j) =
      (euclideanQuadrantFaceParam (i.succAbove j)).comp
        (euclideanQuadrantFaceParam (j.predAbove i)) := by
  ext v k
  simp only [ContinuousLinearMap.comp_apply]
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) k
  · rw [euclideanQuadrantFaceParam_apply_self]
    have h := euclideanQuadrantFaceParam_apply_succAbove (i.succAbove j)
      (euclideanQuadrantFaceParam (j.predAbove i) v) (j.predAbove i)
    rw [Fin.succAbove_succAbove_predAbove, euclideanQuadrantFaceParam_apply_self] at h
    exact h.symm
  · refine Fin.succAboveCases j ?_ (fun k ↦ ?_) k
    · simp
    · rw [euclideanQuadrantFaceParam_apply_succAbove,
        euclideanQuadrantFaceParam_apply_succAbove,
        ← Fin.succAbove_succAbove_succAbove_predAbove i j k,
        euclideanQuadrantFaceParam_apply_succAbove, euclideanQuadrantFaceParam_apply_succAbove]

end TauCeti
