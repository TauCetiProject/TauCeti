/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic
public import TauCeti.Analysis.Convex.Polyhedron.SignCell.Face
public import TauCeti.Analysis.Convex.Polyhedron.SignCell.Rational
import TauCeti.Analysis.Convex.Polyhedron.SignCell.Interior
import TauCeti.Analysis.Normed.Affine.Generic
import TauCeti.Geometry.Convex.PolyhedralComplex.OfPolyhedron
import TauCeti.Geometry.Convex.PolyhedralComplex.Subcomplex
import TauCeti.Geometry.Convex.PolyhedralComplex.Subdivision
import TauCeti.LinearAlgebra.AffineSpace.Codimension

/-!
# Ambient subdivisions by affine arrangements

The closures of realized sign cells of a finite rational-normal affine
arrangement form a finite polyhedral complex covering the ambient space.
Applying this construction to all defining rows of a finite family of presented
polyhedra expresses every input carrier as a union of cells of one complex.
Every point of an input is covered by a cell with the same affine span as the input.
Redundant and constant rows, empty inputs, unbounded cells and lineality are allowed.
Restricting rows or input presentations coarsens this subdivision, including repeated rows,
and the zero locus of each defining row is itself a union of cells.
When the row is nonconstant, its zero locus is covered by the walls contained in it.
Linear arrangements have conical cells, including cells with lineality.

The construction uses the existing realized sign-cell closure family and its
closure under faces. It is therefore extensional in the actual closed cell
carriers rather than retaining duplicate sign assignments as cells.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/AmbientSubdivision.lean` at commit
`bf3986029ff4d3eb4025d4067489511b0724374e` of
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei) (Apache 2.0).
The conical and wall-covering statements follow the same file at
`b8e87a259d4a511370e5f8365cc9bc604614d979`, as do the relative-interior and
same-affine-span coverage statements.
-/

public section

open TauCeti (FinitePolyhedralComplex)

open TauCeti (RationalAffinePolyhedron)
open TauCeti.Convex (closure_signCell finite_realizedSignCellClosures
  isConvexPolyhedron_of_mem_realizedSignCellClosures
  isExtreme_inter_of_mem_realizedSignCellClosures
  isRationalNormalPolyhedron_of_mem_realizedSignCellClosures mem_realizedSignCellClosures
  mem_signCell_sign nonempty_of_mem_realizedSignCellClosures realizedSignCellClosures
  sUnion_realizedSignCellClosures signCell)

namespace TauCeti.FinitePolyhedralComplex

open Set

variable {N V ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} [Finite ι]

/-- The finite complex of closures of the realized sign cells of a rational-normal
affine arrangement. Its support is the entire ambient space. -/
noncomputable def ofArrangement (g : ι → (V →ᴬ[ℝ] ℝ))
    (hg : ∀ j, TauCeti.Toric.IsRationalFunctional h (g j).toAffineMap.linear) :
    FinitePolyhedralComplex h where
  cells := (finite_realizedSignCellClosures g).toFinset
  nonempty P hP := nonempty_of_mem_realizedSignCellClosures (by simpa using hP)
  rational P hP := isRationalNormalPolyhedron_of_mem_realizedSignCellClosures hg
    (by simpa using hP)
  face_closed P hP F hF := by
    have hPF := hF.isExposed.isExtreme.mem_realizedSignCellClosures (by simpa using hP)
      (hF.isExposed.convex (isConvexPolyhedron_of_mem_realizedSignCellClosures
        (by simpa using hP)).convex) hF.nonempty
    simpa using hPF
  inter_face P hP Q hQ _ := by
    have hP' : P ∈ realizedSignCellClosures g := by simpa using hP
    have hQ' : Q ∈ realizedSignCellClosures g := by simpa using hQ
    exact (isExtreme_inter_of_mem_realizedSignCellClosures hP' hQ').isExposed_of_isConvexPolyhedron
      (isConvexPolyhedron_of_mem_realizedSignCellClosures hP')
      ((isConvexPolyhedron_of_mem_realizedSignCellClosures hP').convex.inter
        (isConvexPolyhedron_of_mem_realizedSignCellClosures hQ').convex)

/-- The cells are exactly the actual closures of nonempty strict sign cells. -/
@[simp]
theorem mem_cells_ofArrangement {g : ι → (V →ᴬ[ℝ] ℝ)}
    {hg : ∀ j, TauCeti.Toric.IsRationalFunctional h (g j).toAffineMap.linear} {P : Set V} :
    P ∈ (ofArrangement g hg).cells ↔
      ∃ σ, (signCell g σ).Nonempty ∧ P = closure (signCell g σ) := by
  simp [ofArrangement]

/-- A finite affine arrangement subdivides all of the ambient space. -/
@[simp]
theorem support_ofArrangement (g : ι → (V →ᴬ[ℝ] ℝ))
    (hg : ∀ j, TauCeti.Toric.IsRationalFunctional h (g j).toAffineMap.linear) :
    (ofArrangement g hg).support = Set.univ := by
  ext x
  simp only [mem_support, mem_cells_ofArrangement]
  simpa only [Set.mem_sUnion, mem_realizedSignCellClosures]
    using Set.ext_iff.mp (sUnion_realizedSignCellClosures g) x

/-- The ambient subdivision obtained from every defining row of a finite family
of presented rational-normal polyhedra. The family may be empty. -/
noncomputable def ambientSubdivision (P : ι → RationalAffinePolyhedron h) :
    FinitePolyhedralComplex h :=
  ofArrangement (fun j : Σ a, Fin (P a).numConstraints => (P j.1).inequality j.2)
    (fun j => (P j.1).rational_linear j.2)

/-- Ambient subdivision cells are closures of realized sign cells of the combined
family of all the input inequalities. -/
@[simp]
theorem mem_cells_ambientSubdivision {P : ι → RationalAffinePolyhedron h} {Q : Set V} :
    Q ∈ (ambientSubdivision P).cells ↔
      ∃ σ, (signCell (fun j : Σ a, Fin (P a).numConstraints =>
        (P j.1).inequality j.2) σ).Nonempty ∧
        Q = closure (signCell (fun j : Σ a, Fin (P a).numConstraints =>
          (P j.1).inequality j.2) σ) := by
  exact mem_cells_ofArrangement

/-- The ambient subdivision covers the entire ambient space, even for empty or
inconsistent input presentations. -/
@[simp]
theorem support_ambientSubdivision (P : ι → RationalAffinePolyhedron h) :
    (ambientSubdivision P).support = Set.univ :=
  support_ofArrangement _ _

/-- Each point of an input polyhedron lies in a subdivision cell entirely
contained in that polyhedron. -/
theorem exists_mem_cells_ambientSubdivision_subset
    (P : ι → RationalAffinePolyhedron h) (a : ι) {x : V} (hx : x ∈ (P a).carrier) :
    ∃ Q ∈ (ambientSubdivision P).cells, x ∈ Q ∧ Q ⊆ (P a).carrier := by
  let g := fun j : Σ a, Fin (P a).numConstraints => (P j.1).inequality j.2
  let σ := fun j => SignType.sign (g j x)
  have hsign : x ∈ signCell g σ := mem_signCell_sign g x
  refine ⟨closure (signCell g σ),
    mem_cells_ambientSubdivision.mpr ⟨σ, ⟨x, hsign⟩, rfl⟩, subset_closure hsign, ?_⟩
  apply closure_minimal ?_ (P a).isClosed
  intro y hy
  apply RationalAffinePolyhedron.mem_carrier.mpr
  intro j
  apply sign_nonpos_iff.mp
  rw [TauCeti.Convex.mem_signCell.mp hy ⟨a, j⟩]
  exact sign_nonpos_iff.mpr (RationalAffinePolyhedron.mem_carrier.mp hx j)

/-- Every input carrier is exactly the union of subdivision cells contained in it. -/
theorem carrier_eq_iUnion_ambientSubdivision_cells
    (P : ι → RationalAffinePolyhedron h) (a : ι) :
    (P a).carrier = ⋃ (Q : Set V) (_ : Q ∈ (ambientSubdivision P).cells)
      (_ : Q ⊆ (P a).carrier), Q := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨Q, hQ, hxQ, hsub⟩ := exists_mem_cells_ambientSubdivision_subset P a hx
    exact ⟨Q, hQ, hsub, hxQ⟩
  · rintro ⟨Q, _, hsub, hxQ⟩
    exact hsub hxQ

/-- Every point of an input polyhedron belongs to a subdivision cell contained in it
with the same affine span, including on the relative boundary. -/
theorem exists_mem_cells_ambientSubdivision_subset_affineSpan_eq
    (P : ι → RationalAffinePolyhedron h) (a : ι) {x : V} (hx : x ∈ (P a).carrier) :
    ∃ Q ∈ (ambientSubdivision P).cells, x ∈ Q ∧ Q ⊆ (P a).carrier ∧
      affineSpan ℝ Q = affineSpan ℝ (P a).carrier := by
  let C := ambientSubdivision P
  let S : Set (Set V) := {Q | Q ⊆ (P a).carrier}
  have hP : IsRationalNormalPolyhedron h (P a).carrier :=
    isRationalNormalPolyhedron_iff.mpr ⟨P a, rfl⟩
  have hsup : (C.generatedSubcomplex S).support = (P a).carrier := by
    rw [support_generatedSubcomplex]
    exact (carrier_eq_iUnion_ambientSubdivision_cells P a).symm
  have hsub := (isSubdivision_ofPolyhedron hP (C.generatedSubcomplex S)).mpr hsup
  obtain ⟨Q, hQ, hQP, hxQ, hspan⟩ := hsub.exists_mem_cells_subset_affineSpan_eq
    (self_mem_cells_ofPolyhedron hP ⟨x, hx⟩) hx
  exact ⟨Q, (mem_cells_generatedSubcomplex.mp hQ).1, hxQ, hQP, hspan⟩

/-- If the relative interior of a subdivision cell meets an input polyhedron,
the whole cell lies in that input. -/
theorem subset_carrier_of_mem_intrinsicInterior_ambientSubdivision
    (P : ι → RationalAffinePolyhedron h) {Q : Set V}
    (hQ : Q ∈ (ambientSubdivision P).cells) (a : ι) {x : V}
    (hxQ : x ∈ intrinsicInterior ℝ Q) (hxP : x ∈ (P a).carrier) :
    Q ⊆ (P a).carrier := by
  obtain ⟨σ, _, rfl⟩ := mem_cells_ambientSubdivision.mp hQ
  rw [TauCeti.Convex.intrinsicInterior_closure_signCell] at hxQ
  apply closure_minimal ?_ (P a).isClosed
  intro y hy
  apply RationalAffinePolyhedron.mem_carrier.mpr
  intro j
  apply sign_nonpos_iff.mp
  rw [TauCeti.Convex.mem_signCell.mp hy ⟨a, j⟩,
    ← TauCeti.Convex.mem_signCell.mp hxQ ⟨a, j⟩]
  exact sign_nonpos_iff.mpr (RationalAffinePolyhedron.mem_carrier.mp hxP j)

/-- Restricting the rows of an arrangement coarsens its complex. The row map
need not be injective: repeated inequalities do not change the conclusion. -/
theorem ofArrangement_isSubdivision_comp {κ : Type*} [Finite κ]
    (g : ι → (V →ᴬ[ℝ] ℝ))
    (hg : ∀ j, TauCeti.Toric.IsRationalFunctional h (g j).toAffineMap.linear) (f : κ → ι) :
    (ofArrangement g hg).IsSubdivision
      (ofArrangement (g ∘ f) (fun j => hg (f j))) := by
  apply isSubdivision_iff.mpr
  refine ⟨?_, by simp⟩
  apply isWeakRefinement_iff.mpr
  intro P hP
  obtain ⟨σ, ⟨x, hx⟩, rfl⟩ := mem_cells_ofArrangement.mp hP
  have hsub : signCell g σ ⊆ signCell (g ∘ f) (σ ∘ f) :=
    fun y hy => TauCeti.Convex.mem_signCell.mpr (fun j => TauCeti.Convex.mem_signCell.mp hy (f j))
  exact ⟨closure (signCell (g ∘ f) (σ ∘ f)),
    mem_cells_ofArrangement.mpr ⟨σ ∘ f, ⟨x, hsub hx⟩, rfl⟩, closure_mono hsub⟩

/-- Restricting a finite input family coarsens its ambient subdivision. Repetitions
in the original or restricted family are allowed. -/
theorem ambientSubdivision_isSubdivision_comp {κ : Type*} [Finite κ]
    (P : ι → RationalAffinePolyhedron h) (f : κ → ι) :
    (ambientSubdivision P).IsSubdivision (ambientSubdivision (P ∘ f)) :=
  ofArrangement_isSubdivision_comp
    (fun j : Σ a, Fin (P a).numConstraints => (P j.1).inequality j.2)
    (fun j => (P j.1).rational_linear j.2)
    (fun j : Σ a, Fin (P (f a)).numConstraints => ⟨f j.1, j.2⟩)

/-- The zero locus of each row is a union of cells of the arrangement, including constant rows. -/
theorem zeroLocus_eq_iUnion_ofArrangement_cells (g : ι → (V →ᴬ[ℝ] ℝ))
    (hg : ∀ j, TauCeti.Toric.IsRationalFunctional h (g j).toAffineMap.linear) (j : ι) :
    {x | g j x = 0} = ⋃ (P : Set V) (_ : P ∈ (ofArrangement g hg).cells)
      (_ : P ⊆ {x | g j x = 0}), P := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hx
    let σ := fun a => SignType.sign (g a x)
    have hσ : x ∈ signCell g σ := mem_signCell_sign g x
    refine ⟨closure (signCell g σ),
      mem_cells_ofArrangement.mpr ⟨σ, ⟨x, hσ⟩, rfl⟩, ?_, subset_closure hσ⟩
    rw [closure_signCell ⟨x, hσ⟩]
    intro y hy
    exact (TauCeti.Convex.mem_weakSignCell.mp hy j).1 (by simp [σ, hx])
  · rintro ⟨P, _, hP, hxP⟩
    exact hP hxP

/-- Linear arrangements have conical cells, allowing lineality. -/
theorem isConical_ofArrangement (g : ι → (V →L[ℝ] ℝ))
    (hg : ∀ j, TauCeti.Toric.IsRationalFunctional h (g j).toLinearMap) :
    (ofArrangement (fun j => (g j).toContinuousAffineMap) hg).IsConical := by
  apply isConical_iff.mpr
  intro P hP
  obtain ⟨σ, hσ, rfl⟩ := mem_cells_ofArrangement.mp hP
  rw [closure_signCell hσ]
  exact ⟨TauCeti.Convex.weakSignCellCone g σ, TauCeti.Convex.coe_weakSignCellCone g σ⟩

/-- Every wall of an affine arrangement lies in the zero locus of a defining row.
Use nonconstant rows to ensure that the zero loci are hyperplanes. -/
theorem exists_subset_zeroLocus_of_mem_ofArrangement_walls (g : ι → (V →ᴬ[ℝ] ℝ))
    (hg : ∀ j, TauCeti.Toric.IsRationalFunctional h (g j).toAffineMap.linear)
    {P : Set V} (hP : P ∈ (ofArrangement g hg).walls) :
    ∃ j, P ⊆ {x | g j x = 0} := by
  obtain ⟨hP, hdim⟩ := mem_cellsOfCodimension.mp hP
  obtain ⟨σ, hσ, rfl⟩ := mem_cells_ofArrangement.mp hP
  obtain ⟨j, hj⟩ := TauCeti.Convex.exists_zero_sign_of_affineSpan_ne_top hσ
    (AffineSubspace.ne_top_of_finrank_direction_add_one_eq _ hdim)
  refine ⟨j, ?_⟩
  rw [closure_signCell hσ]
  exact fun _ hx => (TauCeti.Convex.mem_weakSignCell.mp hx j).1 hj

/-- Each point of a row hyperplane belongs to a wall contained in that hyperplane.
This includes points lying on several hyperplanes. -/
theorem exists_mem_ofArrangement_walls_subset_zeroLocus (g : ι → (V →ᴬ[ℝ] ℝ))
    (hg : ∀ j, TauCeti.Toric.IsRationalFunctional h (g j).toAffineMap.linear) {j : ι}
    (hj : (g j).toAffineMap.linear ≠ 0) {x : V} (hx : g j x = 0) :
    ∃ P ∈ (ofArrangement g hg).walls, x ∈ P ∧ P ⊆ {y | g j y = 0} := by
  let := h.finiteDimensional
  let C := ofArrangement g hg
  let A := AffineSubspace.mk' x (g j).toAffineMap.linear.ker
  have hA (y : V) : y ∈ A ↔ g j y = 0 := by
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, AffineMap.linear_apply_vsub]
    simp [hx]
  let wallsInA := {P : Set V | P ∈ C.walls ∧ P ⊆ (A : Set V)}
  let U := (⋃ P ∈ wallsInA, P)ᶜ
  have hfinite : wallsInA.Finite := C.walls.finite_toSet.subset fun _ hP => hP.1
  have hU : IsOpen U := (hfinite.isClosed_biUnion fun _ hP =>
    (C.isConvexPolyhedron (mem_cellsOfCodimension.mp hP.1).1).isClosed).isOpen_compl
  by_contra! hno
  have hxU : x ∈ U := by
    intro hx'
    obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.mp hx'
    exact hno P hP.1 hxP fun y hy => (hA y).mp (hP.2 hy)
  -- Cells cover the hyperplane. If only lower-dimensional cells met the neighborhood
  -- outside the walls, their affine spans could not cover a relative neighborhood.
  let J : Set (Set V) := {P | P ∈ C.cells ∧ P ⊆ (A : Set V) ∧ P ∉ C.walls}
  have hJ : J.Finite := C.cells.finite_toSet.subset fun _ hP => hP.1
  have : Finite J := hJ.to_subtype
  obtain ⟨P, hdir⟩ := AffineSubspace.exists_direction_le_of_forall_mem A
    (fun P : J => affineSpan ℝ P.val) ((hA x).mpr hx) (hU.mem_nhds hxU)
    (fun y hy hyU => by
      have hy' : y ∈ {z | g j z = 0} := (hA y).mp hy
      rw [zeroLocus_eq_iUnion_ofArrangement_cells g hg j] at hy'
      simp only [mem_iUnion] at hy'
      obtain ⟨Q, hQ, hQA, hyQ⟩ := hy'
      have hsub : Q ⊆ (A : Set V) := fun z hz => (hA z).mpr (hQA hz)
      have hnot : Q ∉ C.walls := fun hQw => hyU (mem_iUnion₂.mpr ⟨Q, ⟨hQw, hsub⟩, hyQ⟩)
      exact ⟨⟨Q, hQ, hsub, hnot⟩, subset_affineSpan ℝ Q hyQ⟩)
  have hspan : (affineSpan ℝ P.val).direction = A.direction :=
    le_antisymm (AffineSubspace.direction_le (affineSpan_le.mpr P.property.2.1)) hdir
  exact P.property.2.2 (mem_cellsOfCodimension.mpr ⟨P.property.1, by
    rw [hspan, AffineSubspace.direction_mk']
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hj⟩)

end TauCeti.FinitePolyhedralComplex
