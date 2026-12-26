/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Topology.FilledHull
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.SignCell.Interior
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Triangulating the filled hull of a finite polyhedral set

A bounded finite union of convex polyhedra has a finite geometric triangulation of its filled
hull. The union and each input polyhedron are carriers of subcomplexes of that triangulation
(`TauCeti.exists_finite_triangulation_filledHull_iUnion`). The triangulation may add vertices.

The defining affine inequalities partition the ambient space into strict sign cells. Membership
in each input polyhedron is constant on each cell. A cell disjoint from the union is convex and
lies in a single complementary component. Thus if a strict cell meets the filled hull, its
closure lies in the filled hull. The closed cells admit a common simplicial subdivision by
`Geometry.SimplicialComplex.exists_subdivision`. Each input polyhedron is covered by the closed
cells contained in it, and the subdivision triangulates each of these cells exactly.

Taking the polygon edges as the input polyhedra supplies the compatible triangulation for
TeichmullerGeometry §0.0a.
[Roadmap #9108](https://github.com/TauCetiProject/TauCetiRoadmap/issues/9108)

## References

* E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Springer (1977),
  Chapter 2, triangulation of polygonal disks by cutting along the lines through their edges.
-/

public section

open Set Geometry

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Triangulate a compact set containing every strict sign cell it meets, with exact
restrictions to the closures of those cells. -/
private theorem exists_finite_triangulation_of_signCells {κ : Type*} [Finite κ]
    (rows : κ → E →ᴬ[ℝ] ℝ) {H : Set E} (hH : IsCompact H)
    (hstrict : ∀ σ, (Convex.signCell rows σ ∩ H).Nonempty → Convex.signCell rows σ ⊆ H) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = H ∧
      ∀ σ, (Convex.signCell rows σ ∩ H).Nonempty →
        (K.restrictConvexHull (closure (Convex.signCell rows σ))).space =
          closure (Convex.signCell rows σ) := by
  classical
  let J := {σ : κ → SignType // (Convex.signCell rows σ ∩ H).Nonempty}
  let P (j : J) := closure (Convex.signCell rows j.val)
  have hPsub (j : J) : P j ⊆ H := hH.isClosed.closure_subset_iff.mpr (hstrict j.val j.property)
  have hPc (j : J) : IsCompact (P j) :=
    hH.of_isClosed_subset isClosed_closure (hPsub j)
  have hPv (j : J) : _root_.Convex ℝ (P j) := (Convex.convex_signCell rows j.val).closure
  have hri (j : J) : intrinsicInterior ℝ (P j) = Convex.signCell rows j.val :=
    Convex.intrinsicInterior_closure_signCell
  have hdis : Pairwise fun j k : J =>
      Disjoint (intrinsicInterior ℝ (P j)) (intrinsicInterior ℝ (P k)) := by
    intro j k hjk
    rw [hri, hri]
    exact Convex.signCell_disjoint (fun h => hjk (Subtype.ext h))
  have hfrontier (j : J) :
      intrinsicFrontier ℝ (P j) ⊆ ⋃ (k : J) (_ : k ≠ j ∧ P k ⊆ P j), P k := by
    apply intrinsicFrontier_subset_iUnion_of_exists_mem_intrinsicInterior j (hPc j).isClosed
    intro x hx
    have hclosure : P j = ⋃ τ : {τ // SignSpecializes τ j.val}, Convex.signCell rows τ.val :=
      Convex.closure_signCell_eq_iUnion (j.property.mono inter_subset_left)
    obtain ⟨τ, hxτ⟩ := mem_iUnion.mp (hclosure ▸ hx)
    let k : J := ⟨τ.val, x, hxτ, hPsub j hx⟩
    refine ⟨k, (hri k).symm ▸ hxτ, closure_minimal ?_ isClosed_closure⟩
    rw [hclosure]
    exact subset_iUnion
      (fun σ : {σ // SignSpecializes σ j.val} => Convex.signCell rows σ.val) τ
  obtain ⟨K, hKs, hKP, -, hKlf⟩ := SimplicialComplex.exists_subdivision P hPc hPv
    (fun j => j.property.choose)
    (fun j => (hri j).symm ▸ j.property.choose_spec.1)
    (locallyFinite_of_finite P) hdis hfrontier
  have hcover : (⋃ j : J, P j) = H := by
    refine (iUnion_subset hPsub).antisymm ?_
    intro x hx
    have hxσ := Convex.mem_signCell_sign rows x
    let j : J := ⟨_, x, hxσ, hx⟩
    exact mem_iUnion.mpr ⟨j, subset_closure hxσ⟩
  have hKspace : K.space = H := hKs.trans hcover
  refine ⟨K, SimplicialComplex.finite_faces_of_isCompact_space hKlf (hKspace.symm ▸ hH),
    hKspace, ?_⟩
  intro σ hσ
  let j : J := ⟨σ, hσ⟩
  change (K.restrictConvexHull (P j)).space = P j
  rw [SimplicialComplex.restrictConvexHull_eq_restrict (hPv j), (hKP j).1]

variable {ι : Type*} [Finite ι]

/-- The filled hull of a bounded finite union of convex polyhedra has a finite geometric
triangulation. Its restrictions to each input polyhedron and to their union have exactly those
underlying spaces. The triangulation may introduce additional vertices. -/
theorem exists_finite_triangulation_filledHull_iUnion {C : ι → Set E}
    (hC : ∀ i, IsConvexPolyhedron (C i)) (hCb : Bornology.IsBounded (⋃ i, C i)) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = filledHull (⋃ i, C i) ∧
      (K.restrictConvexHull (⋃ i, C i)).space = ⋃ i, C i ∧
      ∀ i, (K.restrictConvexHull (C i)).space = C i := by
  classical
  let S := ⋃ i, C i
  let H := filledHull S
  have hCclosed (i : ι) : IsClosed (C i) := (hC i).isClosed
  have hH : IsCompact H := Metric.isCompact_of_isClosed_isBounded
    (isClosed_iUnion_of_finite hCclosed).isClosed_filledHull (isBounded_filledHull.mpr hCb)
  choose n g hg using fun i => isConvexPolyhedron_iff.mp (hC i)
  let rows : (Σ i, Fin (n i)) → E →ᴬ[ℝ] ℝ := fun p => g p.1 p.2
  have hsame {σ : (Σ i, Fin (n i)) → SignType} {x y : E}
      (hx : x ∈ Convex.signCell rows σ) (hy : y ∈ Convex.signCell rows σ) (i : ι) :
      x ∈ C i ↔ y ∈ C i := by
    rw [hg i]
    apply forall_congr'
    intro j
    have hsign : SignType.sign (g i j x) = SignType.sign (g i j y) :=
      (Convex.mem_signCell.mp hx ⟨i, j⟩).trans (Convex.mem_signCell.mp hy ⟨i, j⟩).symm
    calc
      g i j x ≤ 0 ↔ SignType.sign (g i j x) ≤ 0 := sign_nonpos_iff.symm
      _ ↔ SignType.sign (g i j y) ≤ 0 := by rw [hsign]
      _ ↔ g i j y ≤ 0 := sign_nonpos_iff
  have hstrict (σ : (Σ i, Fin (n i)) → SignType) (hσ : (Convex.signCell rows σ ∩ H).Nonempty) :
      Convex.signCell rows σ ⊆ H := by
    rcases disjoint_or_nonempty_inter (Convex.signCell rows σ) S with hd | ⟨x, hx, hxS⟩
    · exact (Convex.convex_signCell rows σ).isPreconnected.subset_filledHull hd hσ
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxS
      exact fun y hy => subset_filledHull (mem_iUnion.mpr ⟨i, (hsame hx hy i).mp hxi⟩)
  obtain ⟨K, hKfin, hKspace, hKP⟩ := exists_finite_triangulation_of_signCells rows hH hstrict
  have hKC (i : ι) : (K.restrictConvexHull (C i)).space = C i := by
    refine (SimplicialComplex.space_restrictConvexHull_subset.trans inter_subset_right).antisymm ?_
    intro x hx
    have hxH : x ∈ H := subset_filledHull (mem_iUnion.mpr ⟨i, hx⟩)
    let σ : (Σ i, Fin (n i)) → SignType := fun j => SignType.sign (rows j x)
    have hxσ : x ∈ Convex.signCell rows σ := Convex.mem_signCell_sign rows x
    let P := closure (Convex.signCell rows σ)
    have hPC : P ⊆ C i := (hCclosed i).closure_subset_iff.mpr fun y hy =>
      (hsame hxσ hy i).mp hx
    have hxP : x ∈ (K.restrictConvexHull P).space :=
      (hKP σ ⟨x, hxσ, hxH⟩).symm ▸ subset_closure hxσ
    exact SimplicialComplex.space_mono (SimplicialComplex.restrictConvexHull_mono hPC) hxP
  refine ⟨K, hKfin, hKspace,
    (SimplicialComplex.space_restrictConvexHull_subset.trans inter_subset_right).antisymm ?_, hKC⟩
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  exact SimplicialComplex.space_mono (SimplicialComplex.restrictConvexHull_mono (subset_iUnion C i))
    ((hKC i).symm ▸ hxi)

end TauCeti
