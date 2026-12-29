/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic

/-!
# Realizing precomplexes inside the full simplex

The set `L.facePoints` is the union of the closed simplices of the faces of `L`.
It is closed and determines `L` (`PreAbstractSimplicialComplex.facePoints_injective`).
It turns the lattice
operations `⊥`, `⊤`, `⊔`, `⊓` on precomplexes into `∅`, `Set.univ`, `∪`, `∩`. For a complex `K`,
`AbstractSimplicialComplex.realizationHomeomorphFacePoints` identifies this set with
the realization of `K` by preserving barycentric coordinates.
-/

public section

noncomputable section

open AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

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
    (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (L.isRelLowerSet_faces.prop_of_mem hσ))
  have hxL : x ∈ facePoints L := mem_facePoints.2 (hx.symm ▸ hσ)
  exact hx ▸ mem_facePoints.1 (h hxL)

theorem facePoints_mono : Monotone (facePoints (ι := ι)) :=
  fun _ _ ↦ facePoints_subset_facePoints_iff.2

/-- A precomplex is determined by its set of points. -/
theorem facePoints_injective : Function.Injective (facePoints (ι := ι)) := fun _ _ h ↦
  le_antisymm (facePoints_subset_facePoints_iff.1 h.le) (facePoints_subset_facePoints_iff.1 h.ge)

/-- Two precomplexes have the same points exactly when they are equal. -/
@[simp]
theorem facePoints_inj : facePoints L = facePoints L' ↔ L = L' :=
  facePoints_injective.eq_iff

@[simp]
theorem facePoints_bot : facePoints (⊥ : PreAbstractSimplicialComplex ι) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦
    PreAbstractSimplicialComplex.notMem_bot (mem_facePoints.mp hx)

/-- Every point of the realization of the full simplex lies in a face of `⊤`. -/
@[simp]
theorem facePoints_top : facePoints (⊤ : PreAbstractSimplicialComplex ι) = Set.univ := by
  rw [← _root_.AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex]
  exact Set.eq_univ_of_forall fun x ↦
    mem_facePoints.mpr (mem_toPreAbstractSimplicialComplex.mpr (support_mem _ x))

/-- The points of `L ⊔ L'` are those of `L` together with those of `L'`. -/
@[simp]
theorem facePoints_sup : facePoints (L ⊔ L') = facePoints L ∪ facePoints L' :=
  Set.ext fun x ↦ by
    rw [Set.mem_union, mem_facePoints, mem_facePoints, mem_facePoints]
    -- The faces of the supremum are defined as the union of the two face sets.
    exact Set.mem_union x.val.support L.faces L'.faces

/-- The points of `L ⊓ L'` are the points common to `L` and `L'`. -/
@[simp]
theorem facePoints_inf : facePoints (L ⊓ L') = facePoints L ∩ facePoints L' :=
  Set.ext fun _ ↦ by
    rw [Set.mem_inter_iff, mem_facePoints, PreAbstractSimplicialComplex.mem_inf,
      mem_facePoints, mem_facePoints]

theorem isClosed_facePoints (L : PreAbstractSimplicialComplex ι) : IsClosed (facePoints L) :=
  isClosed_setOf_support_mem L

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex

variable {ι : Type*}

open scoped Classical in
/-- The realization of a complex `K` on `ι` is homeomorphic to the set of points of `K` in the
realization of the full simplex, with the same barycentric coordinates. -/
def realizationHomeomorphFacePoints (K : AbstractSimplicialComplex ι) :
    Realization K ≃ₜ facePoints K.toPreAbstractSimplicialComplex :=
  K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph (Function.Embedding.refl ι)
    (by rw [Function.Embedding.coe_refl]; exact PreAbstractSimplicialComplex.map_id) rfl
    (PreAbstractSimplicialComplex.le_top _)

@[simp]
theorem realizationHomeomorphFacePoints_val (K : AbstractSimplicialComplex ι)
    (x : Realization K) : (realizationHomeomorphFacePoints K x).val.val = x.val := by
  classical
  rw [realizationHomeomorphFacePoints]
  exact (PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val ..).trans
    Finsupp.mapDomain_id

@[simp]
theorem realizationHomeomorphFacePoints_symm_val (K : AbstractSimplicialComplex ι)
    (y : facePoints K.toPreAbstractSimplicialComplex) :
    (K.realizationHomeomorphFacePoints.symm y).val = y.val.val := by
  classical
  rw [realizationHomeomorphFacePoints]
  refine (PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val ..).trans ?_
  ext
  simp only [Finsupp.comapDomain_apply, Function.Embedding.refl_apply]

/-- The face-points homeomorphism with the support condition written explicitly, as in
the polyhedron of a precomplex. -/
def realizationHomeomorphSetOfSupportMem (K : AbstractSimplicialComplex ι) :
    Realization K ≃ₜ {x : Realization (⊤ : AbstractSimplicialComplex ι) //
      x.val.support ∈ K.toPreAbstractSimplicialComplex} :=
  K.realizationHomeomorphFacePoints.trans
    (Homeomorph.setCongr (t := {x : Realization (⊤ : AbstractSimplicialComplex ι) |
      x.val.support ∈ K.toPreAbstractSimplicialComplex})
      (Set.ext fun _ ↦ mem_facePoints))

@[simp]
theorem realizationHomeomorphSetOfSupportMem_val (K : AbstractSimplicialComplex ι)
    (x : Realization K) : (K.realizationHomeomorphSetOfSupportMem x).val.val = x.val := by
  -- setCongr changes only the membership proof of the image.
  exact K.realizationHomeomorphFacePoints_val x

@[simp]
theorem realizationHomeomorphSetOfSupportMem_symm_val (K : AbstractSimplicialComplex ι)
    (y : {x : Realization (⊤ : AbstractSimplicialComplex ι) //
      x.val.support ∈ K.toPreAbstractSimplicialComplex}) :
    (K.realizationHomeomorphSetOfSupportMem.symm y).val = y.val.val := by
  -- The inverse setCongr keeps the same point with its facePoints membership proof.
  exact K.realizationHomeomorphFacePoints_symm_val ⟨y.val, mem_facePoints.mpr y.property⟩

end AbstractSimplicialComplex
