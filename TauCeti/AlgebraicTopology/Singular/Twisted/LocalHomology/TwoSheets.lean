/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.LocalHomeomorph
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.MayerVietoris

/-!
# Local homology along a fibre of two points of a local homeomorphism

Let `π : M ⟶ N` be a local homeomorphism between `T₁` spaces, such as a double covering, and let
`L` be a local coefficient system on `N`. If the fibre of `π` over `b = π x` is a pair of points
`{x, x'}`, then `π` maps the pair `(M, M ∖ {x, x'})` to `(N, N ∖ {b})`, and so induces a map

`π_* : Hₖ(M, M ∖ {x, x'}; π*L) → Hₖ(N, N ∖ {b}; L)`.

This file splits it into the contributions of the two sheets
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_eq_add_of_preimage_subset_pair`): `π_*` is
the sum, over `y ∈ {x, x'}`, of the restriction to the local homology `Hₖ(M, M ∖ {y}; π*L)` at `y`
followed by the identification of that group with `Hₖ(N, N ∖ {b}; L)` given by the sheet through `y`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph`).

By the Mayer–Vietoris sequence of local homology, the local homology along `{x, x'}` is determined
by its restrictions to the two points
(`TauCeti.LocalCoefficientSystem.twistedLocalHomology_hom_ext_of_union`). A class supported on a
neighbourhood `U` of `x` that misses `x'` restricts to zero at `x'`, and on such a neighbourhood on
which `π` is an open embedding, `π_*` is the identification of the sheet through `x`.

For the orientation double cover of a manifold this separates the readings of the two sheets of a
class living over the fundamental class
(`TauCeti.Manifold.OrientationCover.sheetReading_pullbackCoverFundamentalClass`).

## Main results

* `TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_eq_add_of_preimage_subset_pair`: along a
  fibre `{x, x'}` of a local homeomorphism, the map of local homology induced by `π` is the sum of
  the readings of the two sheets.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local homology, Lemma 3.27) and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {M N : TopCat.{v}} [T1Space M] [T1Space N] {π : M ⟶ N}
  (L : LocalCoefficientSystem.{u, v, max v w} R N)

/-- The inclusion of a subset `S` of `M`, as a morphism of `TopCat`. -/
private abbrev incl (S : Set M) : TopCat.of S ⟶ M :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

omit [T1Space N] in
/-- A local homeomorphism is an open embedding on an open neighbourhood of `y` that misses a given
point `y' ≠ y`. -/
private lemma exists_isOpen_isOpenEmbedding_incl_comp (hπ : IsLocalHomeomorph π) {y y' : M}
    (hyy' : y ≠ y') :
    ∃ U : Set M, IsOpen U ∧ y ∈ U ∧ y' ∉ U ∧ IsOpenEmbedding (incl U ≫ π) := by
  obtain ⟨e, hye, he⟩ := hπ y
  let e' := e.restrOpen {y'}ᶜ isOpen_compl_singleton
  have hsource : e'.source = e.source ∩ {y'}ᶜ := e.restrOpen_source _ _
  refine ⟨e'.source, e'.open_source, hsource ▸ ⟨hye, hyy'⟩, fun h ↦ (hsource ▸ h).2 rfl, ?_⟩
  have : ⇑(incl e'.source ≫ π) = e'.source.domRestrict e' := funext fun z ↦ congrFun he z.val
  rw [this]
  exact e'.isOpenEmbedding_restrict

variable {L} in
/-- **The contribution of one sheet.** Let `U` be an open neighbourhood of `y` that misses `y'`, on
which `π` is an open embedding. The local homology of `U` at `y` maps into the local homology of
`M` along `{y, y'}`; restricted to `y` this is excision, restricted to `y'` it vanishes, and
followed by `π_*` it is excision followed by the identification of the sheet through `y`. -/
private lemma sheet_spec (hπ : IsLocalHomeomorph π) {y y' : M} {S : Set M} (hS : S = {y, y'})
    {T : Set N} (hfib : π ⁻¹' T ⊆ S) (hT : T ⊆ {π y}) {U : Set M} (hU : IsOpen U) (hyU : y ∈ U)
    (hy'U : y' ∉ U) (hπU : IsOpenEmbedding (incl U ≫ π)) (k : ℕ) :
    ∃ J : ((pullback (incl U).hom).obj ((pullback π.hom).obj L)).twistedLocalHomology
        {(⟨y, hyU⟩ : U)} k ⟶ ((pullback π.hom).obj L).twistedLocalHomology S k,
      J ≫ ((pullback π.hom).obj L).twistedHomologyComplRestriction
          (hS ▸ singleton_subset_iff.2 (mem_insert y {y'}) : {y} ⊆ S) k =
        (((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
          (j := incl U) hU.isOpenEmbedding_subtypeVal ⟨y, hyU⟩ k).hom ∧
      J ≫ ((pullback π.hom).obj L).twistedHomologyComplRestriction
          (hS ▸ subset_insert y {y'} : {y'} ⊆ S) k = 0 ∧
      J ≫ L.twistedLocalHomologyMap π hfib k =
        (((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
          (j := incl U) hU.isOpenEmbedding_subtypeVal ⟨y, hyU⟩ k).hom ≫
          (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ y k).hom ≫
            L.twistedHomologyComplRestriction hT k := by
  subst hS
  have h :=
    twistedLocalHomologyIsoOfIsOpenEmbedding_hom_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom
      L hπ hU.isOpenEmbedding_subtypeVal hπU ⟨y, hyU⟩ k
  have hJ : incl U ⁻¹' {y, y'} ⊆ {(⟨y, hyU⟩ : U)} := by
    rintro ⟨z, hz⟩ (rfl | rfl)
    · rfl
    · exact absurd hz hy'U
  refine ⟨((pullback π.hom).obj L).twistedLocalHomologyMap (incl U) hJ k, ?_, ?_, ?_⟩
  · rw [twistedLocalHomologyIsoOfIsOpenEmbedding_hom]
    exact twistedLocalHomologyMap_comp_twistedHomologyComplRestriction ((pullback π.hom).obj L)
      (incl U) _ _ k
  · -- Restricted to `y'`, the map factors through the local homology of `U` along `∅`, which is
    -- zero.
    have hempty : incl U ⁻¹' {y'} ⊆ (∅ : Set U) := fun z hz ↦ hy'U (hz ▸ z.property)
    rw [twistedLocalHomologyMap_comp_twistedHomologyComplRestriction,
      ← twistedHomologyComplRestriction_comp_twistedLocalHomologyMap _ _ (empty_subset _) hempty]
    exact ((isZero_twistedHomology_ofSubset_compl_empty _ k).eq_of_tgt _ 0 =≫ _).trans
      zero_comp
  · -- Followed by `π_*`, the map is the map induced by `U ⟶ N`, which is also excision into `U`
    -- followed by the isomorphism of the sheet through `y`, restricted to `T`.
    rw [twistedLocalHomologyMap_comp, ← Category.assoc]
    -- The target of `h` is the local homology at `incl U ⟨y, hyU⟩`, which is `y` only up to
    -- unfolding, so `h` is rewritten with `erw`.
    erw [h]
    rw [Category.assoc, twistedLocalHomologyIsoOfIsOpenEmbedding_hom,
      twistedLocalHomologyMap_comp_twistedHomologyComplRestriction]

/-- **The map of local homology along a fibre of two points is the sum over the sheets.** Let
`π : M ⟶ N` be a local homeomorphism between `T₁` spaces whose fibre over `π x` is contained in
`{x, x'}`, with `x ≠ x'` and `π x' = π x`. Then the map
`Hₖ(M, M ∖ {x, x'}; π*L) → Hₖ(N, N ∖ {π x}; L)` induced by `π` is the sum of the restrictions to the
local homology at `x` and at `x'`, each followed by the identification of the sheet through that
point with the local homology of `N` at `π x`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph`). -/
theorem twistedLocalHomologyMap_eq_add_of_preimage_subset_pair (hπ : IsLocalHomeomorph π)
    {x x' : M} (hxx' : x ≠ x') (hx' : π x' = π x) (hfib : π ⁻¹' {π x} ⊆ {x, x'}) (k : ℕ) :
    L.twistedLocalHomologyMap π hfib k =
      ((pullback π.hom).obj L).twistedHomologyComplRestriction
            (singleton_subset_iff.2 (mem_insert x {x'})) k ≫
          (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x k).hom +
        ((pullback π.hom).obj L).twistedHomologyComplRestriction (subset_insert x {x'}) k ≫
          (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x' k).hom ≫
            L.twistedHomologyComplRestriction
              (singleton_subset_singleton.2 hx'.symm : ({π x} : Set N) ⊆ {π x'}) k := by
  obtain ⟨U, hU, hxU, hx'U, hπU⟩ := exists_isOpen_isOpenEmbedding_incl_comp hπ hxx'
  obtain ⟨U', hU', hx'U', hxU', hπU'⟩ := exists_isOpen_isOpenEmbedding_incl_comp hπ hxx'.symm
  obtain ⟨J, hJx, hJx', hJπ⟩ := sheet_spec (L := L) hπ rfl hfib subset_rfl hU hxU hx'U hπU k
  obtain ⟨J', hJ'x', hJ'x, hJ'π⟩ := sheet_spec (L := L) (y := x') (y' := x) hπ (pair_comm x x') hfib
    (singleton_subset_singleton.2 hx'.symm) hU' hx'U' hxU' hπU' k
  set ε := ((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
    (j := incl U) hU.isOpenEmbedding_subtypeVal ⟨x, hxU⟩ k
  set ε' := ((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
    (j := incl U') hU'.isOpenEmbedding_subtypeVal ⟨x', hx'U'⟩ k
  set r := ((pullback π.hom).obj L).twistedHomologyComplRestriction
    (singleton_subset_iff.2 (mem_insert x {x'}) : ({x} : Set M) ⊆ {x, x'}) k
  set r' := ((pullback π.hom).obj L).twistedHomologyComplRestriction
    (subset_insert x {x'} : ({x'} : Set M) ⊆ {x, x'}) k
  -- Every class along `{x, x'}` is the sum of a class supported near `x` and one supported near
  -- `x'`, by the Mayer–Vietoris sequence of the two points.
  have hsplit : 𝟙 _ = r ≫ ε.inv ≫ J + r' ≫ ε'.inv ≫ J' := by
    have hzero : IsZero ((TopPair.ofSubset (({x} : Set M) ∩ {x'})ᶜ).twistedHomology
        ((pullback π.hom).obj L) (k + 1)) :=
      (singleton_inter_eq_empty.2 fun h : x ∈ ({x'} : Set M) ↦ hxx' h).symm ▸
        isZero_twistedHomology_ofSubset_compl_empty _ _
    refine twistedLocalHomology_hom_ext_of_union _ isClosed_singleton isClosed_singleton hzero
      ?_ ?_
    -- The extensionality lemma is stated along `{x} ∪ {x'}`, which is `{x, x'}` only up to
    -- unfolding, so the rewrites are `erw`; what is left is `r` (respectively `r'`) by definition.
    · erw [Category.id_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, hJx, hJ'x, Iso.inv_hom_id, comp_zero, add_zero,
        Category.comp_id]
      rfl
    · erw [Category.id_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, hJx', hJ'x', Iso.inv_hom_id, comp_zero, zero_add,
        Category.comp_id]
      rfl
  refine ((Category.id_comp _).symm.trans (hsplit =≫ _)).trans ?_
  -- As above, the composites are formed along `{x, x'}` and along `{x} ∪ {x'}`, so `erw`.
  erw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hJπ,
    hJ'π, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, twistedHomologyComplRestriction_refl,
    Category.comp_id]

end TauCeti.LocalCoefficientSystem
