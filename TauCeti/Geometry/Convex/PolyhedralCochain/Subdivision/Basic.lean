/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Basic
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic
import TauCeti.Geometry.Convex.PolyhedralComplex.AmbientSubdivision
import TauCeti.Geometry.Convex.PolyhedralComplex.Subdivision
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Oriented subdivisions on finite polyhedral complexes

An oriented cell covered by cells of a finite complex can be subdivided into cells of the
same codimension, with the inherited orientation. A finite family admits a common such
complex. Refining the pieces of an oriented subdivision there counts each refined cell once.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/{Complex,CommonRefinement,Refinement}.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set Module

noncomputable section

open TauCeti (FinitePolyhedralComplex)
open TauCeti.FinitePolyhedralComplex (mem_cellsOfCodimension)

namespace TauCeti.OrientedCell

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}

private def subdivisionCell (σ : OrientedCell h k) (C : FinitePolyhedralComplex h)
    (P : {P : Set V // P ∈ C.cellsOfCodimension k ∧ P ⊆ σ.carrier}) :
    OrientedCell h k := by
  have := h.finiteDimensional
  have hm := mem_cellsOfCodimension.mp P.property.1
  have hd : (affineSpan ℝ P.val).direction = (affineSpan ℝ σ.carrier).direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le (affineSpan_mono ℝ P.property.2))
      (by
        have := σ.finrank_direction_add
        omega)
  exact
    { carrier := P.val
      rational := C.rational P hm.1
      nonempty := C.nonempty P hm.1
      finrank_direction_add := hm.2
      orientation := σ.orientation
      isConormal := hd ▸ σ.isConormal }

/-- The cells of a finite complex contained in an oriented cell and having the
same codimension, equipped with its orientation. -/
def subdivisionPieces (σ : OrientedCell h k) (C : FinitePolyhedralComplex h) :
    Finset (OrientedCell h k) := by
  classical
  let S := (C.cellsOfCodimension k).filter fun P => P ⊆ σ.carrier
  exact S.attach.image fun P => subdivisionCell σ C
    ⟨P.val, (Finset.mem_filter.mp P.property)⟩

/-- A subdivision piece is characterized by its geometric cell, containment and
inherited orientation. -/
@[simp]
theorem mem_subdivisionPieces (σ : OrientedCell h k) (C : FinitePolyhedralComplex h)
    (τ : OrientedCell h k) :
    τ ∈ σ.subdivisionPieces C ↔ τ.carrier ∈ C.cells ∧
      τ.carrier ⊆ σ.carrier ∧ τ.orientation = σ.orientation := by
  classical
  constructor
  · intro ht
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp ht
    have hm := Finset.mem_filter.mp P.property
    exact ⟨(mem_cellsOfCodimension.mp hm.1).1, hm.2, rfl⟩
  · rintro ⟨ht, hsub, ho⟩
    have hm : τ.carrier ∈ (C.cellsOfCodimension k).filter fun P => P ⊆ σ.carrier :=
      Finset.mem_filter.mpr ⟨mem_cellsOfCodimension.mpr
        ⟨ht, τ.finrank_direction_add⟩, hsub⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨τ.carrier, hm⟩, Finset.mem_attach _ _, ?_⟩
    exact OrientedCell.ext rfl ho.symm

/-- A complex covering an oriented cell by contained cells gives an oriented
subdivision by its cells of the same codimension. -/
theorem isOrientedSubdivision_subdivisionPieces_of_cover (σ : OrientedCell h k)
    (C : FinitePolyhedralComplex h)
    (hcover : ∀ x ∈ σ.carrier, ∃ P ∈ C.cells, P ⊆ σ.carrier ∧ x ∈ P) :
    IsOrientedSubdivision σ (σ.subdivisionPieces C) := by
  classical
  refine ⟨?_, ?_, fun τ ht => ((σ.mem_subdivisionPieces C τ).mp ht).2.2⟩
  · apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨τ, ht, hx⟩ := Set.mem_iUnion₂.mp hx
      exact ((σ.mem_subdivisionPieces C τ).mp ht).2.1 hx
    · intro x hx
      obtain ⟨P, hP, hsub, hxP, hspan⟩ :=
        C.exists_mem_cells_subset_affineSpan_eq_of_cover σ.rational.convex hcover hx
      have hdim := hspan.symm ▸ σ.finrank_direction_add
      let τ := subdivisionCell σ C
        ⟨P, mem_cellsOfCodimension.mpr ⟨hP, hdim⟩, hsub⟩
      exact Set.mem_iUnion₂.mpr ⟨τ,
        (σ.mem_subdivisionPieces C τ).mpr ⟨hP, hsub, rfl⟩, hxP⟩
  · intro τ ht υ hu hne
    obtain ⟨htC, _, hto⟩ := (σ.mem_subdivisionPieces C τ).mp ht
    obtain ⟨huC, _, huo⟩ := (σ.mem_subdivisionPieces C υ).mp hu
    exact C.disjoint_intrinsicInterior htC huC
      (fun he => hne (OrientedCell.ext he (hto.trans huo.symm)))

/-- Any finite family of oriented cells can be subdivided simultaneously using
the cells of one finite complex. Each piece inherits its parent's orientation. -/
theorem exists_common_subdivision {ι : Type*} [Finite ι] (σ : ι → OrientedCell h k) :
    ∃ C : FinitePolyhedralComplex h, ∀ a,
      IsOrientedSubdivision (σ a) ((σ a).subdivisionPieces C) := by
  classical
  choose P hP using fun a => isRationalNormalPolyhedron_iff.mp (σ a).rational
  refine ⟨FinitePolyhedralComplex.ambientSubdivision P, fun a => ?_⟩
  apply (σ a).isOrientedSubdivision_subdivisionPieces_of_cover
  intro x hx
  obtain ⟨Q, hQ, hxQ, hsub⟩ :=
    FinitePolyhedralComplex.exists_mem_cells_ambientSubdivision_subset P a (hP a ▸ hx)
  exact ⟨Q, hQ, (hP a).symm ▸ hsub, hxQ⟩

end TauCeti.OrientedCell

namespace TauCeti.OrientedCell.IsOrientedSubdivision

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {k : ℕ}
  {σ : OrientedCell h k} {Q : Finset (OrientedCell h k)}

/-- The cells of a fixed complex of the same codimension as the parent, equipped
with the parent's inherited orientation and contained in distinct pieces of an
oriented subdivision, form disjoint finite families of oriented cells. -/
theorem pairwiseDisjoint_subdivisionPieces (hQ : IsOrientedSubdivision σ Q)
    (C : FinitePolyhedralComplex h) :
    (Q : Set (OrientedCell h k)).PairwiseDisjoint fun τ => τ.subdivisionPieces C := by
  have := h.finiteDimensional
  intro τ hτ υ hυ hne
  apply Finset.disjoint_left.mpr
  intro η hητ hηυ
  obtain ⟨_, hητ, _⟩ := (τ.mem_subdivisionPieces C η).mp hητ
  obtain ⟨_, hηυ, _⟩ := (υ.mem_subdivisionPieces C η).mp hηυ
  obtain ⟨x, hx⟩ := η.nonempty.intrinsicInterior η.rational.convex
  have hspanτ : affineSpan ℝ η.carrier = affineSpan ℝ τ.carrier := by
    obtain ⟨y, hy⟩ := η.nonempty
    exact AffineSubspace.ext_of_direction_eq (η.direction_eq_of_subset τ hητ)
      ⟨y, subset_affineSpan ℝ _ hy, subset_affineSpan ℝ _ (hητ hy)⟩
  have hspanυ : affineSpan ℝ η.carrier = affineSpan ℝ υ.carrier :=
    hspanτ.trans ((hQ.affineSpan_eq hτ).trans (hQ.affineSpan_eq hυ).symm)
  exact Set.disjoint_left.mp (hQ.pairwiseDisjoint hτ hυ hne)
    (TauCeti.intrinsicInterior_mono_of_affineSpan_eq hητ hspanτ hx)
    (TauCeti.intrinsicInterior_mono_of_affineSpan_eq hηυ hspanυ hx)

open Classical in
/-- If one complex subdivides all the pieces of an oriented subdivision, its
cells of the same codimension as the parent, equipped with the parent's inherited
orientation and contained in the parent, are precisely the union of those contained
in the pieces, including when those pieces only meet along parts of faces. The union is
disjoint by `pairwiseDisjoint_subdivisionPieces`. -/
theorem subdivisionPieces_eq_biUnion (hQ : IsOrientedSubdivision σ Q)
    (C : FinitePolyhedralComplex h)
    (hC : ∀ τ ∈ Q, IsOrientedSubdivision τ (τ.subdivisionPieces C)) :
    σ.subdivisionPieces C = Q.biUnion (fun τ => τ.subdivisionPieces C) := by
  have := h.finiteDimensional
  classical
  ext η
  simp only [Finset.mem_biUnion]
  constructor
  · intro hη
    obtain ⟨hηC, hησ, hηo⟩ := (σ.mem_subdivisionPieces C η).mp hη
    obtain ⟨x, hx⟩ := η.nonempty.intrinsicInterior η.rational.convex
    obtain ⟨τ, hτ, hxτ⟩ := Set.mem_iUnion₂.mp
      (hQ.biUnion_carrier ▸ hησ (intrinsicInterior_subset hx))
    obtain ⟨υ, hυ, hxυ⟩ := Set.mem_iUnion₂.mp ((hC τ hτ).biUnion_carrier ▸ hxτ)
    obtain ⟨hυC, hυτ, _⟩ := (τ.mem_subdivisionPieces C υ).mp hυ
    have hηυ : η.carrier ⊆ υ.carrier :=
      C.subset_of_mem_intrinsicInterior hηC hυC hx hxυ
    have he : η.carrier = υ.carrier := by
      apply C.eq_of_subset_of_finrank_direction_le hηC hυC hηυ
      have := η.finrank_direction_add
      have := υ.finrank_direction_add
      omega
    exact ⟨τ, hτ, (τ.mem_subdivisionPieces C η).mpr
      ⟨hηC, he ▸ hυτ, hηo.trans (hQ.orientation_eq τ hτ).symm⟩⟩
  · rintro ⟨τ, hτ, hητ⟩
    obtain ⟨hηC, hητ, hηo⟩ := (τ.mem_subdivisionPieces C η).mp hητ
    exact (σ.mem_subdivisionPieces C η).mpr
      ⟨hηC, hητ.trans (hQ.carrier_subset hτ), hηo.trans (hQ.orientation_eq τ hτ)⟩

end TauCeti.OrientedCell.IsOrientedSubdivision
