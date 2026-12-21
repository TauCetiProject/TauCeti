/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic

/-!
# Realizing precomplexes inside the full simplex

The set `TauCeti.facePoints L` is the union of the closed simplices of the faces of `L`.
It is closed and determines `L`. For a complex `K`,
`AbstractSimplicialComplex.realizationHomeomorphFacePoints` identifies this set with
the realization of `K` by preserving barycentric coordinates.
-/

public section

noncomputable section

open AbstractSimplicialComplex

namespace TauCeti

variable {ι : Type*} {L L' : PreAbstractSimplicialComplex ι}

/-- The points of the realization of the full simplex on `ι` lying in a face of `L`: those whose
barycentric coordinates are supported on a face of `L`. It is the realization of `L` inside that
of the full simplex. -/
def facePoints (L : PreAbstractSimplicialComplex ι) :
    Set (Realization (⊤ : AbstractSimplicialComplex ι)) :=
  {x | x.val.support ∈ L}

@[simp]
theorem mem_facePoints {x : Realization (⊤ : AbstractSimplicialComplex ι)} :
    x ∈ facePoints L ↔ x.val.support ∈ L :=
  Iff.rfl

/-- A point lies in `facePoints L` exactly when it lies in the closed simplex, the convex hull of
the vertices, of some face of `L`. -/
theorem mem_facePoints_iff_exists_convexHull
    {x : Realization (⊤ : AbstractSimplicialComplex ι)} :
    x ∈ facePoints L ↔
      ∃ σ ∈ L, x.val ∈ convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (σ : Set ι)) := by
  classical
  have hx := support_mem _ x
  obtain ⟨τ, -, hτ⟩ := mem_realization_iff.1 x.property
  rw [Finset.coe_image, mem_standardSimplex_iff] at hτ
  refine ⟨fun h ↦ ⟨_, h, mem_standardSimplex_iff.2 ⟨hτ.1, hτ.2.1, subset_rfl⟩⟩, ?_⟩
  rintro ⟨σ, hσ, h⟩
  exact L.isRelLowerSet_faces.mem_of_le hσ (mem_standardSimplex_iff.1 h).2.2
    ((⊤ : AbstractSimplicialComplex ι).isRelLowerSet_faces.prop_of_mem hx)

/-- The set of points of `L` determines `L`, and is monotone in it. -/
@[simp]
theorem facePoints_subset_facePoints_iff : facePoints L ⊆ facePoints L' ↔ L ≤ L' := by
  refine ⟨fun h σ hσ ↦ ?_, fun h x hx ↦ h hx⟩
  -- the barycenter of `σ` is supported on `σ`
  obtain ⟨x, hx⟩ := exists_support_eq (K := (⊤ : AbstractSimplicialComplex ι)) (σ := σ)
    (L.isRelLowerSet_faces.prop_of_mem hσ)
  have hxL : x ∈ facePoints L := mem_facePoints.2 (hx.symm ▸ hσ)
  exact hx ▸ mem_facePoints.1 (h hxL)

theorem facePoints_mono : Monotone (facePoints (ι := ι)) :=
  fun _ _ ↦ facePoints_subset_facePoints_iff.2

@[simp]
theorem facePoints_bot : facePoints (⊥ : PreAbstractSimplicialComplex ι) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ hx

theorem isClosed_facePoints (L : PreAbstractSimplicialComplex ι) : IsClosed (facePoints L) :=
  isClosed_setOf_support_mem L

end TauCeti

namespace AbstractSimplicialComplex

open TauCeti

variable {ι : Type*}

/-- The realization of a complex `K` on `ι` is homeomorphic to the set of points of `K` in the
realization of the full simplex, with the same barycentric coordinates. -/
def realizationHomeomorphFacePoints [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    Realization K ≃ₜ facePoints K.toPreAbstractSimplicialComplex :=
  K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph (Function.Embedding.refl ι)
    (by rw [Function.Embedding.coe_refl]; exact PreAbstractSimplicialComplex.map_id) rfl
    (PreAbstractSimplicialComplex.le_top _)

@[simp]
theorem realizationHomeomorphFacePoints_val [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (x : Realization K) : (realizationHomeomorphFacePoints K x).val.val = x.val := by
  rw [realizationHomeomorphFacePoints]
  exact (PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val ..).trans
    Finsupp.mapDomain_id

@[simp]
theorem realizationHomeomorphFacePoints_symm_val [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (y : facePoints K.toPreAbstractSimplicialComplex) :
    (K.realizationHomeomorphFacePoints.symm y).val = y.val.val := by
  rw [realizationHomeomorphFacePoints]
  refine (PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val ..).trans ?_
  ext
  rfl

end AbstractSimplicialComplex
