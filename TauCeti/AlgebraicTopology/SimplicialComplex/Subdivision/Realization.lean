/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

import TauCeti.Order.Chain

/-!
# The realization map of a barycentric subdivision

Every vertex of the barycentric subdivision of a simplicial complex `K` is a nonempty face of
`K`. Send that vertex to the barycenter of its face and extend affinely over every simplex. Since
the faces indexing a subdivision simplex form a chain, all their barycenters lie in the largest
face in that chain. The affine extension therefore lands in the realization of `K`.

This file constructs that canonical continuous map. It is the forward map in the homeomorphism
between the realizations of a complex and its barycentric subdivision. The inverse is constructed
and proved continuous in `Subdivision.Homeomorph`.

The construction follows Rourke--Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2,
"Derived Subdivisions".

## Main definitions

* `AbstractSimplicialComplex.barycentricSubdivisionFaceMap`: the map from the standard simplex on a
  family of faces of `σ` to the standard simplex of `σ`, sending each face to its barycenter.
* `AbstractSimplicialComplex.barycentricSubdivisionRealizationMap`: the canonical continuous map
  from the realization of the barycentric subdivision to the original realization.

## Main results

* `AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_vertex`: a subdivision vertex
  maps to the barycenter of the face it represents.
* `AbstractSimplicialComplex.barycentricSubdivisionLinearMap_apply`: the coordinates of a linear
  combination of face barycenters.
* `AbstractSimplicialComplex.support_barycentricSubdivisionRealizationMap_subset`: the realization
  map sends the closed simplex of a chain of faces of `σ` into the closed simplex of `σ`.
* `AbstractSimplicialComplex.barycentricSubdivisionFaceMap_apply`: the coordinates of the face map.
* `AbstractSimplicialComplex.continuous_barycentricSubdivisionFaceMap`: the face map is continuous.
* `AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_comp_faceInclusion`: on a
  subdivision simplex, the realization map factors through the face map.
-/

public section

noncomputable section

open Finset Set TauCeti TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*}

attribute [local instance] Classical.decEq

/-- The linear extension which sends every subdivision vertex to its face barycenter. The
restriction of this map to the subdivision realization lands in the original realization. -/
noncomputable def barycentricSubdivisionLinearMap (K : AbstractSimplicialComplex ι) :
    (Face K →₀ ℝ) →ₗ[ℝ] (ι →₀ ℝ) :=
  Finsupp.linearCombination ℝ (faceBarycenter K)

/-- The barycentric-subdivision linear map is the linear combination of face barycenters. -/
theorem barycentricSubdivisionLinearMap_eq_linearCombination (K : AbstractSimplicialComplex ι) :
    barycentricSubdivisionLinearMap K = Finsupp.linearCombination ℝ (faceBarycenter K) :=
  (rfl)

@[simp]
theorem barycentricSubdivisionLinearMap_single (K : AbstractSimplicialComplex ι)
    (σ : Face K) :
    barycentricSubdivisionLinearMap K (Finsupp.single σ 1) = faceBarycenter K σ := by
  simp [barycentricSubdivisionLinearMap]

/-- The coordinates of a linear combination of face barycenters. -/
theorem barycentricSubdivisionLinearMap_apply (K : AbstractSimplicialComplex ι)
    (a : Face K →₀ ℝ) (v : ι) :
    barycentricSubdivisionLinearMap K a v =
      ∑ σ ∈ a.support, a σ * if v ∈ σ.val then (σ.val.card : ℝ)⁻¹ else 0 := by
  rw [barycentricSubdivisionLinearMap, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply']
  simp only [Finsupp.smul_apply, smul_eq_mul, faceBarycenter_apply]

private theorem barycentricSubdivisionLinearMap_mem_closedSimplex
    (K : AbstractSimplicialComplex ι) {ρ : Finset (Face K)} (σ : Face K)
    (x : StandardSimplex ρ) (hρσ : ∀ τ ∈ ρ, τ ≤ σ) :
    barycentricSubdivisionLinearMap K x.val ∈
      convexHull ℝ (σ.val.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  rw [barycentricSubdivisionLinearMap, Finsupp.linearCombination_apply, Finsupp.sum]
  apply (convex_convexHull ℝ _).sum_mem
  · intro τ _
    exact StandardSimplex.nonneg x τ
  · exact StandardSimplex.sum_eq_one x
  · intro τ hτ
    apply convexHull_mono
    · intro y hy
      rw [Finset.mem_coe] at hy ⊢
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr
        ⟨v, hρσ τ (StandardSimplex.support_subset x hτ) hv, rfl⟩
    exact faceBarycenter_mem K τ

/-- The barycentric-subdivision linear map, restricted to the standard simplex on a family `ρ` of
faces of `σ`, as a map into the standard simplex of `σ`. It sends the vertex `τ` of `ρ` to the
barycenter of `τ`. -/
noncomputable def barycentricSubdivisionFaceMap (K : AbstractSimplicialComplex ι)
    {ρ : Finset (Face K)} (σ : Face K) (hρσ : ∀ τ ∈ ρ, τ ≤ σ) :
    StandardSimplex ρ → StandardSimplex σ.val :=
  fun x => ⟨barycentricSubdivisionLinearMap K x.val,
    barycentricSubdivisionLinearMap_mem_closedSimplex K σ x hρσ⟩

/-- The barycentric-subdivision face map is given by the barycentric-subdivision linear map. -/
@[simp]
theorem barycentricSubdivisionFaceMap_val (K : AbstractSimplicialComplex ι)
    {ρ : Finset (Face K)} (σ : Face K) (hρσ : ∀ τ ∈ ρ, τ ≤ σ) (x : StandardSimplex ρ) :
    (barycentricSubdivisionFaceMap K σ hρσ x : ι →₀ ℝ) = barycentricSubdivisionLinearMap K x.val :=
  (rfl)

/-- The coordinates of the barycentric-subdivision face map: the coordinate at `v` is the
weighted sum of the coordinates at `v` of the barycenters of the faces in `ρ`. -/
theorem barycentricSubdivisionFaceMap_apply (K : AbstractSimplicialComplex ι)
    {ρ : Finset (Face K)} (σ : Face K) (hρσ : ∀ τ ∈ ρ, τ ≤ σ) (x : StandardSimplex ρ) (v : ι) :
    (barycentricSubdivisionFaceMap K σ hρσ x : ι →₀ ℝ) v =
      ∑ τ ∈ ρ, x.val τ * faceBarycenter K τ v := by
  have hsupp : x.val ∈ Finsupp.supported ℝ ℝ (↑ρ : Set (Face K)) :=
    (Finsupp.mem_supported ℝ x.val).mpr (StandardSimplex.support_subset x)
  rw [barycentricSubdivisionFaceMap_val, barycentricSubdivisionLinearMap,
    Finsupp.linearCombination_apply_of_mem_supported ℝ hsupp]
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]

/-- The barycentric-subdivision face map is continuous. -/
theorem continuous_barycentricSubdivisionFaceMap (K : AbstractSimplicialComplex ι)
    {ρ : Finset (Face K)} (σ : Face K) (hρσ : ∀ τ ∈ ρ, τ ≤ σ) :
    Continuous (barycentricSubdivisionFaceMap K σ hρσ) := by
  refine continuous_induced_rng.mpr (continuous_pi fun v => ?_)
  simp only [Function.comp_apply, barycentricSubdivisionFaceMap_apply]
  apply continuous_finsetSum
  intro τ _
  have hcoe : Continuous (fun x : StandardSimplex ρ => (x.val : Face K → ℝ)) :=
    continuous_induced_dom
  exact ((continuous_apply τ).comp hcoe).mul continuous_const

private theorem barycentricSubdivisionLinearMap_mem (K : AbstractSimplicialComplex ι)
    (x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) :
    barycentricSubdivisionLinearMap K x.val ∈ (standardGeometricComplex K).space := by
  let ρ := carrier
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex) x
  have hρ : ρ.val ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex := ρ.property
  have hρ' := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ
  obtain ⟨σ, _, hσmax⟩ := hρ'.2.exists_isGreatest ρ.val.finite_toSet hρ'.1
  rw [mem_realization_iff]
  refine ⟨σ.val, σ.property, ?_⟩
  let x' : StandardSimplex ρ.val := ⟨x.val, mem_convexHull_carrier _ x⟩
  exact barycentricSubdivisionLinearMap_mem_closedSimplex K σ x' hσmax

/-- The canonical map from the realization of the barycentric subdivision of `K` to the
realization of `K`. It sends each face-vertex to that face's barycenter and is affine on each
subdivision simplex. -/
noncomputable def barycentricSubdivisionRealizationMap (K : AbstractSimplicialComplex ι) :
    Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex) → Realization K :=
  fun x => ⟨barycentricSubdivisionLinearMap K x.val,
    barycentricSubdivisionLinearMap_mem K x⟩

/-- The realization map has the expected underlying affine formula. -/
@[simp]
theorem barycentricSubdivisionRealizationMap_val (K : AbstractSimplicialComplex ι)
    (x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) :
    (barycentricSubdivisionRealizationMap K x : ι →₀ ℝ) =
      barycentricSubdivisionLinearMap K x.val :=
  (rfl)

/-- A vertex of the barycentric subdivision maps to the barycenter of the original face it
represents. -/
theorem barycentricSubdivisionRealizationMap_vertex (K : AbstractSimplicialComplex ι)
    (σ : Face K) :
    (barycentricSubdivisionRealizationMap K
      (vertex (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex) σ) : ι →₀ ℝ) = faceBarycenter K σ := by
  rw [barycentricSubdivisionRealizationMap_val, vertex_val,
    barycentricSubdivisionLinearMap_single]

/-- The coordinates of the image in `|K|` of a point of the closed simplex of `sd K` spanned by
`ρ`: the weighted sum of the coordinates of the barycenters of the faces in `ρ`. -/
theorem barycentricSubdivisionRealizationMap_apply_eq_sum (K : AbstractSimplicialComplex ι)
    {ρ : Finset (Face K)}
    {x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)} (hx : x.val.support ⊆ ρ) (v : ι) :
    (barycentricSubdivisionRealizationMap K x : ι →₀ ℝ) v =
      ∑ τ ∈ ρ, x.val τ * faceBarycenter K τ v := by
  rw [barycentricSubdivisionRealizationMap_val, barycentricSubdivisionLinearMap_apply]
  simp only [← faceBarycenter_apply]
  exact Finset.sum_subset hx fun τ _ hτ => by simp [Finsupp.notMem_support_iff.mp hτ]

/-- The image in `|K|` of the closed simplex of `sd K` spanned by `ρ` lies in the closed simplex of
every finite set `σ` containing all faces in `ρ`. -/
theorem support_barycentricSubdivisionRealizationMap_subset (K : AbstractSimplicialComplex ι)
    {ρ : Finset (Face K)} {σ : Finset ι} (hρσ : ∀ τ ∈ ρ, τ.val ⊆ σ)
    {x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)} (hx : x.val.support ⊆ ρ) :
    (barycentricSubdivisionRealizationMap K x : ι →₀ ℝ).support ⊆ σ := by
  intro v hv
  by_contra hvσ
  refine Finsupp.mem_support_iff.mp hv
    ((barycentricSubdivisionRealizationMap_apply_eq_sum K hx v).trans
      (Finset.sum_eq_zero fun τ hτ => ?_))
  have hvτ : v ∉ τ.val := fun h => hvσ (hρσ τ hτ h)
  simp [hvτ]

/-- A vertex `v` of `K` carries positive weight in the image in `|K|` of a point `x` of `|sd K|`
exactly when it lies in one of the faces of `K` carrying positive weight in `x`: the support of
the image is the union of the faces in the support of `x`. -/
theorem mem_support_barycentricSubdivisionRealizationMap (K : AbstractSimplicialComplex ι)
    (x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) {v : ι} :
    v ∈ (barycentricSubdivisionRealizationMap K x : ι →₀ ℝ).support ↔
      ∃ τ ∈ x.val.support, v ∈ τ.val := by
  constructor
  · intro hv
    by_contra! h
    exact Finsupp.mem_support_iff.mp hv
      ((barycentricSubdivisionRealizationMap_apply_eq_sum K subset_rfl v).trans
        (Finset.sum_eq_zero fun τ hτ => by simp [h τ hτ]))
  · rintro ⟨τ, hτ, hvτ⟩
    rw [Finsupp.mem_support_iff, barycentricSubdivisionRealizationMap_apply_eq_sum K subset_rfl]
    refine (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun σ _ =>
      mul_nonneg (Realization.nonneg _ x σ) ?_) hτ)).ne'
    · simp only [faceBarycenter_apply, hvτ, ↓reduceIte]
      exact mul_pos (Realization.pos_of_mem_support _ x hτ)
        (inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, hvτ⟩)))
    · rw [faceBarycenter_apply]
      split_ifs <;> positivity

/-- Restriction of the barycentric-subdivision realization map to a simplex `ρ` of the
subdivision, a family of faces of `σ`, is the barycentric-subdivision face map followed by the
face inclusion of `σ`. -/
theorem barycentricSubdivisionRealizationMap_comp_faceInclusion
    (K : AbstractSimplicialComplex ι)
    (ρ : Face (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) (σ : Face K) (hρσ : ∀ τ ∈ ρ.val, τ ≤ σ) :
    barycentricSubdivisionRealizationMap K ∘ faceInclusion _ ρ =
      faceInclusion K σ ∘ barycentricSubdivisionFaceMap K σ hρσ := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, barycentricSubdivisionRealizationMap_val, faceInclusion_val,
    barycentricSubdivisionFaceMap_val]

/-- The barycentric-subdivision realization map is continuous for the weak topologies on both
realizations. -/
theorem continuous_barycentricSubdivisionRealizationMap (K : AbstractSimplicialComplex ι) :
    Continuous (barycentricSubdivisionRealizationMap K) := by
  apply continuous_iff_faceInclusion.2
  intro ρ
  have hρ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp ρ.property
  obtain ⟨σ, _, hσmax⟩ := hρ.2.exists_isGreatest ρ.val.finite_toSet hρ.1
  rw [barycentricSubdivisionRealizationMap_comp_faceInclusion K ρ σ hσmax]
  exact (continuous_faceInclusion K σ).comp (continuous_barycentricSubdivisionFaceMap K σ hσmax)

end AbstractSimplicialComplex
