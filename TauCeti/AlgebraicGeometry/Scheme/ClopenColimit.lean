/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Disjointed
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Scheme.LocallyDirected

/-!
# Directed unions of open and closed subschemes

Let `F : J ⥤ Scheme` be a locally directed diagram of open immersions indexed by a directed
preorder, so that `colimit F` is the increasing union of the open subschemes `F j`. A morphism from
a quasi-compact scheme to this union factors through one of the pieces
(`AlgebraicGeometry.Scheme.IsLocallyDirected.exists_comp_ι_eq`).

If the transition maps are also closed immersions, then every piece is open and closed in the union.
If `J` is a meet-semilattice in which every element has finitely many predecessors, the union
is then the disjoint union of the strata: the stratum of `j` is the part of `F j` that lies in no
smaller piece, so it is open and closed, and it is affine when `F j` is.

The union is quasi-compact only if it is equal to one of the pieces
(`AlgebraicGeometry.Scheme.IsLocallyDirected.compactSpace_colimit_iff`).

## Main definitions

* `AlgebraicGeometry.Scheme.IsLocallyDirected.stratum`: the open and closed subset of the points of
  the piece `F j` that lie in no smaller piece.

## Main results

* `AlgebraicGeometry.Scheme.IsLocallyDirected.isClosedImmersion_ι`: the pieces are open and closed.
* `AlgebraicGeometry.Scheme.IsLocallyDirected.exists_comp_ι_eq`: factorization of morphisms from
  quasi-compact schemes.
* `AlgebraicGeometry.Scheme.IsLocallyDirected.iUnion_stratum` and
  `AlgebraicGeometry.Scheme.IsLocallyDirected.pairwise_disjoint_stratum`: the strata form a
  partition.
* `AlgebraicGeometry.Scheme.IsLocallyDirected.isAffineOpen_stratum`: the strata are affine if the
  pieces are.
* `AlgebraicGeometry.Scheme.IsLocallyDirected.nonempty_isColimit_cofan_stratum`: the union is the
  coproduct of the strata.

## References

* The Stacks Project, Section 26.14, *Gluing schemes* (Tag 01JA).
-/

public section

open CategoryTheory Limits TopologicalSpace

open scoped Function

namespace AlgebraicGeometry.Scheme.IsLocallyDirected

universe u

section Directed

variable {J : Type*} [Preorder J] [IsDirectedOrder J] [Small.{u} J] (F : J ⥤ Scheme.{u})
  [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)] [(F ⋙ Scheme.forget).IsLocallyDirected]

omit [IsDirectedOrder J] in
/-- In a union of open subschemes, a point of the piece `F j` lies in a smaller piece `F i` when it
comes from `F i` through the transition map. -/
theorem ι_mem_range_ι_iff {i j : J} (f : i ⟶ j) (x : F.obj j) :
    colimit.ι F j x ∈ Set.range (colimit.ι F i) ↔ x ∈ Set.range (F.map f) := by
  rw [← colimit.w F f, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  exact (colimit.ι F j).isOpenEmbedding.injective.mem_set_image

/-- **A morphism from a quasi-compact scheme to a directed union of open subschemes factors through
one of them.** The factorization is unique, since the inclusions are monomorphisms. -/
theorem exists_comp_ι_eq [Nonempty J] {T : Scheme.{u}} [CompactSpace T] (f : T ⟶ colimit F) :
    ∃ (j : J) (g : T ⟶ F.obj j), g ≫ colimit.ι F j = f := by
  obtain ⟨j, hj⟩ := isCompact_univ.elim_directed_cover
    (fun j ↦ ((f ⁻¹ᵁ (colimit.ι F j).opensRange : T.Opens) : Set T)) (fun j ↦ Opens.isOpen _)
    (fun t _ ↦ by
      obtain ⟨j, x, hx⟩ := ι_jointly_surjective F (f t)
      exact Set.mem_iUnion.2 ⟨j, x, hx⟩)
    (directed_of_isDirected_le fun i j hij t ⟨x, hx⟩ ↦ ⟨F.map (homOfLE hij) x, by
      rw [← Scheme.Hom.comp_apply, colimit.w, hx]⟩)
  exact ⟨j, IsOpenImmersion.lift (colimit.ι F j) f
    (Set.range_subset_iff.2 fun t ↦ hj (Set.mem_univ t)), IsOpenImmersion.lift_fac _ _ _⟩

/-- A directed union of quasi-compact open subschemes is quasi-compact exactly when it is equal to
one of them. -/
theorem compactSpace_colimit_iff [Nonempty J] [∀ j, CompactSpace (F.obj j)] :
    CompactSpace ↥(colimit F) ↔ ∃ j, IsIso (colimit.ι F j) := by
  refine ⟨fun _ ↦ ?_, fun ⟨j, _⟩ ↦ (colimit.ι F j).homeomorph.compactSpace⟩
  obtain ⟨j, g, hg⟩ := exists_comp_ι_eq F (𝟙 (colimit F))
  exact ⟨j, g, by rw [← cancel_mono (colimit.ι F j), Category.assoc, hg, Category.comp_id,
    Category.id_comp], hg⟩

/-- In a directed union of open and closed subschemes, every piece is a closed subscheme. -/
instance isClosedImmersion_ι [∀ {i j} (f : i ⟶ j), IsClosedImmersion (F.map f)] (j : J) :
    IsClosedImmersion (colimit.ι F j) := by
  refine .of_isPreimmersion _ (isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_))
  obtain ⟨k, y, rfl⟩ := ι_jointly_surjective F x
  obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j k
  -- On the piece `F k`, the complement of `F j` is the preimage of its complement in `F l`.
  have h (z : F.obj k) : colimit.ι F k z ∈ Set.range (colimit.ι F j) ↔
      F.map (homOfLE hkl) z ∈ Set.range (F.map (homOfLE hjl)) := by
    rw [← ι_mem_range_ι_iff, ← Scheme.Hom.comp_apply, colimit.w]
  refine ⟨colimit.ι F k '' (F.map (homOfLE hkl) ⁻¹' (Set.range (F.map (homOfLE hjl)))ᶜ), ?_,
    (colimit.ι F k).isOpenEmbedding.isOpenMap _
      ((F.map (homOfLE hjl)).isClosedEmbedding.isClosed_range.isOpen_compl.preimage
        (F.map (homOfLE hkl)).continuous), ⟨y, fun hy ↦ hx ((h y).2 hy), rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩ hzj
  exact hz ((h z).1 hzj)

end Directed

section Strata

variable {J : Type*} [Preorder J] [IsDirectedOrder J] [LocallyFiniteOrderBot J] [Small.{u} J]
  (F : J ⥤ Scheme.{u})
  [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)] [(F ⋙ Scheme.forget).IsLocallyDirected]
  [∀ {i j} (f : i ⟶ j), IsClosedImmersion (F.map f)]

/-- The **stratum** of `j` in a directed union of open and closed subschemes: the open and closed
set of the points of the piece `F j` that lie in no smaller piece, see
`AlgebraicGeometry.Scheme.IsLocallyDirected.mem_stratum_iff`. -/
noncomputable def stratum (j : J) : Clopens ↥(colimit F) :=
  disjointed (fun i ↦ (colimit.ι F i).clopensRange) j

variable {F} in
/-- A point lies in the stratum of `j` when it lies in the piece `F j` and in no smaller piece. -/
theorem mem_stratum_iff {j : J} {x : ↥(colimit F)} :
    x ∈ stratum F j ↔
      x ∈ Set.range (colimit.ι F j) ∧ ∀ i < j, x ∉ Set.range (colimit.ι F i) := by
  rw [stratum, disjointed_apply, ← SetLike.mem_coe, Clopens.coe_sdiff, Clopens.coe_finset_sup]
  simp

/-- The stratum of `j` lies in the piece `F j`. -/
theorem stratum_le (j : J) : stratum F j ≤ (colimit.ι F j).clopensRange :=
  disjointed_le _ j

/-- The strata cover the union. -/
theorem iUnion_stratum : ⋃ j, (stratum F j : Set ↥(colimit F)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨j, hj⟩ := ι_jointly_surjective F x
  obtain ⟨i, -, hi⟩ := exists_minimal_le_of_wellFoundedLT
    (fun j ↦ x ∈ Set.range (colimit.ι F j)) j hj
  exact Set.mem_iUnion.2 ⟨i, mem_stratum_iff.2 ⟨hi.prop, fun k hk ↦ hi.not_prop_of_lt hk⟩⟩

/-- The stratum of an affine piece is affine, since it is closed in the piece. -/
theorem isAffineOpen_stratum (j : J) [IsAffine (F.obj j)] :
    IsAffineOpen (stratum F j).toOpens := by
  have : IsClosedImmersion (Scheme.Opens.ι (stratum F j).toOpens) :=
    .of_isPreimmersion _ (by simpa using (stratum F j).isClosed)
  have h : Set.range (Scheme.Opens.ι (stratum F j).toOpens) ⊆ Set.range (colimit.ι F j) := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx ↦ (mem_stratum_iff.1 hx).1
  have : IsClosedImmersion (IsOpenImmersion.lift (colimit.ι F j) _ h ≫ colimit.ι F j) := by
    rwa [IsOpenImmersion.lift_fac]
  have := IsClosedImmersion.of_comp_isClosedImmersion (IsOpenImmersion.lift (colimit.ι F j) _ h)
    (colimit.ι F j)
  exact isAffine_of_isAffineHom (IsOpenImmersion.lift (colimit.ι F j) _ h)

end Strata

section StrataInf

variable {J : Type*} [SemilatticeInf J] [IsDirectedOrder J] [LocallyFiniteOrderBot J] [Small.{u} J]
  (F : J ⥤ Scheme.{u})
  [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)] [(F ⋙ Scheme.forget).IsLocallyDirected]
  [∀ {i j} (f : i ⟶ j), IsClosedImmersion (F.map f)]

/-- Different strata are disjoint. -/
theorem pairwise_disjoint_stratum : Pairwise (Disjoint on stratum F) := by
  intro i j hij
  rw [Function.onFun, ← Clopens.coe_disjoint, Set.disjoint_left]
  intro x hi hj
  obtain ⟨⟨xi, hxi⟩, hi⟩ := mem_stratum_iff.1 hi
  obtain ⟨⟨xj, hxj⟩, hj⟩ := mem_stratum_iff.1 hj
  obtain ⟨y, hy, -⟩ := (ι_eq_ι_iff_inf F).1 (hxi.trans hxj.symm)
  have hx : x ∈ Set.range (colimit.ι F (i ⊓ j)) :=
    ⟨y, by rw [← hxi, ← hy, ← Scheme.Hom.comp_apply, colimit.w]⟩
  have h₁ : i ⊓ j = i := inf_le_left.eq_of_not_lt fun h ↦ hi _ h hx
  have h₂ : i ⊓ j = j := inf_le_right.eq_of_not_lt fun h ↦ hj _ h hx
  exact hij (h₁.symm.trans h₂)

/-- **A directed union of open and closed subschemes is the coproduct of its strata.** -/
theorem nonempty_isColimit_cofan_stratum :
    Nonempty (IsColimit (Cofan.mk (colimit F) fun j ↦ Scheme.Opens.ι (stratum F j).toOpens)) := by
  refine nonempty_isColimit_cofanMk_of _ ?_ ?_
  · refine Opens.ext ?_
    simpa using iUnion_stratum F
  · intro i j hij
    simpa [Function.onFun, ← Opens.coe_disjoint] using
      Clopens.coe_disjoint.2 (pairwise_disjoint_stratum F hij)

end StrataInf

end AlgebraicGeometry.Scheme.IsLocallyDirected
