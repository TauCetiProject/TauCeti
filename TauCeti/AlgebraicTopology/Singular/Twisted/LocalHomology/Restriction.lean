/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Naturality
public import TauCeti.AlgebraicTopology.Singular.Twisted.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.LivesOver
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple

/-!
# Restriction maps of local homology with local coefficients

Let `L` be a local coefficient system of modules on a topological space `X`. For a subset `S` of
`X`, the local homology of `X` along `S` with coefficients in `L` is the relative twisted homology
`Hₖ(X, X ∖ S; L)` (`TauCeti.LocalCoefficientSystem.twistedLocalHomology`). For `S ⊆ T` the
identity of `X` induces the restriction `Hₖ(X, X ∖ T; L) ⟶ Hₖ(X, X ∖ S; L)`
(`TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction`), which is the quotient map of
the triple `(X, X ∖ S, X ∖ T)`
(`twistedHomologyComplRestriction_eq_twistedHomologyTotalToOuter`). These form a presheaf on the
subsets of `X` (`TauCeti.LocalCoefficientSystem.twistedLocalHomologyFunctor`).

The restrictions are compatible with the two comparisons that reduce twisted local homology to
local homology with constant coefficients:

* with the identification `Hₖ(X, X ∖ K; L) ≅ Hₖ(X, X ∖ K; L')` given by an identification of `L`
  and `L'` near the closure of `K` (`TopPair.twistedHomologyComplIsoOfRestrictIso`),
  for all `K` whose closure lies in one open set
  (`twistedHomologyComplRestriction_comp_twistedHomologyComplIsoOfRestrictIso_hom`);
* with the identification of twisted homology with constant coefficients and ordinary singular
  homology (`TopPair.twistedHomologyConstantIso`), under which the restriction becomes the map of
  relative singular homology induced by the identity of `X`
  (`twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom`).

So a statement about restriction maps of local homology which holds for constant coefficients
transfers to coefficients that are only constant near the sets involved, such as an arbitrary
local system near a compact set in a chart ball; this is how
`TauCeti.LocalCoefficientSystem.twistedLocalHomologySystem` is constructed.

For an open set `U` containing the closure of `K`, excision identifies the local homology of `U`
along the trace of `K`, with coefficients in the restriction of `L`, with `Hₖ(X, X ∖ K; L)`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyExcisionIso`), compatibly with the
restriction maps.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (local homology and Lemma 3.27) and Section 3.H
  (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Opposite Set

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- The local homology `Hₖ(X, X ∖ S; L)` of `X` along a subset `S` with coefficients in the local
system `L`. For `S = {x}` it is the local homology of `X` at `x` with coefficients in `L`. -/
abbrev twistedLocalHomology (S : Set X) (k : ℕ) : ModuleCat.{max v w} R :=
  (TopPair.ofSubset (Sᶜ : Set X)).twistedHomology L k

/-- The restriction `Hₖ(X, X ∖ T; L) ⟶ Hₖ(X, X ∖ S; L)` along `S ⊆ T`
(`TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction`) is the quotient map of the
triple `(X, X ∖ S, X ∖ T)`. -/
lemma twistedHomologyComplRestriction_eq_twistedHomologyTotalToOuter {S T : Set X} (h : S ⊆ T)
    (k : ℕ) :
    L.twistedHomologyComplRestriction h k =
      (TopTriple.ofSubset (compl_subset_compl.2 h)).twistedHomologyTotalToOuter L k := by
  rw [twistedHomologyComplRestriction_def]
  refine (HomologicalComplex.homologyMap_comp _ _ k).symm.trans
    (congrArg (HomologicalComplex.homologyMap · k) ?_)
  refine (TopPair.ofSubset Tᶜ).twistedChainComplex_hom_ext L ?_
  -- Both chain maps are induced by the identity of `C(X; L)`. The pairs of the triple agree with
  -- `TopPair.ofSubset` only up to unfolding, so the rewrites are `erw`.
  erw [TopPair.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap_assoc,
    TopPair.twistedChainComplexπ_comp_twistedChainComplexMap,
    (TopTriple.ofSubset (compl_subset_compl.2 h)).twistedChainComplexπ_comp_totalToOuter L,
    twistedChainComplexMap_id, ← twistedChainComplexCoefficientMap_comp_assoc,
    Iso.inv_hom_id_app, twistedChainComplexCoefficientMap_id, Category.id_comp]
  rfl

/-- The local homology groups `Hₖ(X, X ∖ S; L)` of the subsets `S` of `X` with coefficients in
`L`, with the restriction maps, as a presheaf on the subsets of `X`. -/
@[expose, simps]
def twistedLocalHomologyFunctor (k : ℕ) : (Set X)ᵒᵖ ⥤ ModuleCat.{max v w} R where
  obj S := L.twistedLocalHomology S.unop k
  map f := L.twistedHomologyComplRestriction (leOfHom f.unop) k
  map_id S := L.twistedHomologyComplRestriction_refl S.unop k
  map_comp f g := (L.twistedHomologyComplRestriction_comp (leOfHom g.unop) (leOfHom f.unop) k).symm

/-- **Restriction commutes with excision.** For `S ⊆ T` and a subset `U` of `X`, restricting from
`T` to `S` after the excision inclusion `(U, U ∖ T) ⟶ (X, X ∖ T)` is the excision inclusion
`(U, U ∖ S) ⟶ (X, X ∖ S)` after restricting from `U ∩ T` to `U ∩ S` in `U`, with coefficients in
the restriction of `L` to `U`. -/
lemma twistedHomologyMap_excisionMap_comp_twistedHomologyComplRestriction (U : Set X)
    {S T : Set X} (h : S ⊆ T) (k : ℕ) :
    TopPair.twistedHomologyMap (TopPair.excisionMap U Tᶜ) L k ≫
        L.twistedHomologyComplRestriction h k =
      (TopTriple.ofSubset (X := TopCat.of U)
          (preimage_mono (f := Subtype.val) (compl_subset_compl.2 h))).twistedHomologyTotalToOuter
          ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L)
          k ≫
        TopPair.twistedHomologyMap (TopPair.excisionMap U Sᶜ) L k := by
  have := TopTriple.twistedHomologyTotalToOuter_naturality_of_fst_eq
    (TopTriple.ofSubset (X := TopCat.of U)
      (preimage_mono (f := Subtype.val) (compl_subset_compl.2 h)))
    ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L)
    (T' := TopTriple.ofSubset (compl_subset_compl.2 h)) (S := L)
    (TopPair.excisionMap U Sᶜ) (TopPair.excisionMap U Tᶜ) rfl (𝟙 _) (𝟙 _)
    (by exact (Category.id_comp _).trans (eqToHom_refl _ _)) k
  -- The coefficient maps of the identity are identities; the pairs of the triple in `U` agree
  -- with the pairs of the excision maps only up to unfolding, so `erw` is needed.
  erw [TopPair.twistedHomologyCoefficientMap_id, TopPair.twistedHomologyCoefficientMap_id,
    Category.id_comp, Category.id_comp] at this
  rw [twistedHomologyComplRestriction_eq_twistedHomologyTotalToOuter]
  exact this.symm

variable {L} {L' : LocalCoefficientSystem.{u, v, max v w} R X}

/-- **Restriction commutes with changing the coefficients near the sets.** Let `U` be open, let
`S ⊆ T` with the closure of `T` inside `U`, and let `e` identify the restrictions of `L` and `L'`
to `U`. Then the identifications `Hₖ(X, X ∖ T; L) ≅ Hₖ(X, X ∖ T; L')` and
`Hₖ(X, X ∖ S; L) ≅ Hₖ(X, X ∖ S; L')` given by `e`
(`TopPair.twistedHomologyComplIsoOfRestrictIso`) commute with the restrictions from `T` to `S`. -/
@[reassoc]
lemma twistedHomologyComplRestriction_comp_twistedHomologyComplIsoOfRestrictIso_hom {U S T : Set X}
    (hU : IsOpen U) (hT : closure T ⊆ U) (h : S ⊆ T)
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L')
    (k : ℕ) :
    L.twistedHomologyComplRestriction h k ≫
        (TopPair.twistedHomologyComplIsoOfRestrictIso hU ((closure_mono h).trans hT) e k).hom =
      (TopPair.twistedHomologyComplIsoOfRestrictIso hU hT e k).hom ≫
        L'.twistedHomologyComplRestriction h k := by
  have := TopPair.isIso_twistedHomologyMap_excisionMap_of_closure_subset L hU hT k
  have h₁ := twistedHomologyMap_excisionMap_comp_twistedHomologyComplRestriction L U h k
  have h₂ := TopPair.twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom
    hU ((closure_mono h).trans hT) e k
  have h₃ := TopPair.twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom
    hU hT e k
  have h₄ := twistedHomologyMap_excisionMap_comp_twistedHomologyComplRestriction L' U h k
  have hc := TopTriple.twistedHomologyTotalToOuter_naturality_coefficient
    (TopTriple.ofSubset (X := TopCat.of U)
      (preimage_mono (f := Subtype.val) (compl_subset_compl.2 h)))
    ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L)
    e.hom k
  -- After the excision inclusion of `(U, U ∖ T)`, which is invertible, both sides are the
  -- restriction in `U` followed by the change of coefficients along `e` and excision. The pairs in
  -- `U` agree with those of the excision maps only up to unfolding, which `rw` cannot see through,
  -- so the chain of equalities is assembled as a term.
  rw [← cancel_epi (TopPair.twistedHomologyMap (TopPair.excisionMap U Tᶜ) L k)]
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₁).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₂).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hc).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₄.symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₃.symm).trans <|
    (Category.assoc _ _ _)

variable (N : ModuleCat.{max v w} R)

/-- **Restriction with constant coefficients is ordinary restriction.** Under the identification
of twisted homology with constant coefficients `N` and ordinary singular homology
(`TopPair.twistedHomologyConstantIso`), the restriction `Hₖ(X, X ∖ T; N) ⟶ Hₖ(X, X ∖ S; N)` is the
map of relative singular homology induced by the identity of `X`. -/
@[reassoc]
lemma twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom {S T : Set X} (h : S ⊆ T)
    (k : ℕ) :
    ((constantFunctor X).obj N).twistedHomologyComplRestriction h k ≫
        ((TopPair.ofSubset (Sᶜ : Set X)).twistedHomologyConstantIso N k).hom =
      ((TopPair.ofSubset (Tᶜ : Set X)).twistedHomologyConstantIso N k).hom ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.2 h)) N k := by
  -- The restriction is defined through the map of pairs `(X, X ∖ T) ⟶ (X, X ∖ S)` written out,
  -- whose ambient component is `𝟙 X` by definition.
  have hf : (TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨MapsTo.restrict (𝟙 X : X ⟶ X) Tᶜ Sᶜ
        (compl_subset_compl.2 h), (𝟙 X : X ⟶ X).hom.continuous.restrict (compl_subset_compl.2 h)⟩) :
        TopPair.ofSubset Tᶜ ⟶ TopPair.ofSubset Sᶜ) =
      TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.2 h) :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm
  have h₁ := TopPair.twistedHomologyConstantIso_hom_pair_naturality N
    (TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.2 h)) k
  rw [← hf] at h₁
  -- The identification of `N` with its pullback along `𝟙 X` cancels the comparison of the
  -- pullback of a constant system with the constant system.
  have h₂ : (pullbackIdIso X).inv.app ((constantFunctor X).obj N) ≫
      (pullbackConstantIso (𝟙 X : X ⟶ X).hom N).hom = 𝟙 _ := by
    rw [pullbackIdIso_inv_app_eq_eqToHom]
    ext x : 2
    simp only [NatTrans.comp_app, eqToHom_app, pullbackConstantIso_hom_app, NatTrans.id_app]
    rfl
  have h₃ : (TopPair.ofSubset (Tᶜ : Set X)).twistedHomologyCoefficientMap
        ((pullbackIdIso X).inv.app ((constantFunctor X).obj N)) k ≫
      (TopPair.ofSubset (Tᶜ : Set X)).twistedHomologyCoefficientMap
        (pullbackConstantIso (𝟙 X : X ⟶ X).hom N).hom k = 𝟙 _ :=
    (TopPair.twistedHomologyCoefficientMap_comp _ _ _ _ k).symm.trans
      ((congrArg (fun f ↦ TopPair.twistedHomologyCoefficientMap _ f k) h₂).trans
        (TopPair.twistedHomologyCoefficientMap_id _ _ k))
  -- The ambient space `(TopPair.ofSubset _).fst` is `X` only up to unfolding, so the equalities
  -- are composed as terms.
  rw [twistedHomologyComplRestriction_def, ← hf]
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₁).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₃).trans (Category.id_comp _)

section Generic

variable (L) {L₁ L₂ : LocalCoefficientSystem.{u, v, max v w} R X}

/-- **Restriction commutes with changing the coefficients.** For a morphism `η : L₁ ⟶ L₂` of local
coefficient systems and `S ⊆ T`, the restrictions `Hₖ(X, X ∖ T) ⟶ Hₖ(X, X ∖ S)` with coefficients in
`L₁` and `L₂` commute with the maps induced by `η`. -/
@[reassoc]
lemma twistedHomologyComplRestriction_naturality_coefficient (η : L₁ ⟶ L₂) {S T : Set X}
    (h : S ⊆ T) (k : ℕ) :
    L₁.twistedHomologyComplRestriction h k ≫
        (TopPair.ofSubset (Sᶜ : Set X)).twistedHomologyCoefficientMap η k =
      (TopPair.ofSubset (Tᶜ : Set X)).twistedHomologyCoefficientMap η k ≫
        L₂.twistedHomologyComplRestriction h k := by
  rw [twistedHomologyComplRestriction_eq_twistedHomologyTotalToOuter,
    twistedHomologyComplRestriction_eq_twistedHomologyTotalToOuter]
  exact
    (TopTriple.ofSubset (compl_subset_compl.2 h)).twistedHomologyTotalToOuter_naturality_coefficient
      L₁ η k

/-- The restriction along an inclusion `S ⊆ T` of equal sets is an isomorphism. -/
lemma isIso_twistedHomologyComplRestriction_of_eq {S T : Set X} (h : S ⊆ T) (h' : S = T)
    (k : ℕ) : IsIso (L.twistedHomologyComplRestriction h k) := by
  obtain rfl := h'
  rw [twistedHomologyComplRestriction_refl]
  infer_instance

/-- **Restriction commutes with excision, in the subset.** For `S ⊆ T` and a subset `U` of `X`,
restricting from `T` to `S` after the excision inclusion `(U, U ∖ T) ⟶ (X, X ∖ T)` is the
excision inclusion `(U, U ∖ S) ⟶ (X, X ∖ S)` after restricting, in `U` and with coefficients in
the restriction of `L` to `U`, from the trace of `T` on `U` to that of `S`. -/
@[reassoc]
lemma twistedHomologyComplRestriction_preimage_comp_twistedHomologyMap_excisionMap (U : Set X)
    {S T : Set X} (h : S ⊆ T) (k : ℕ) :
    ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj
          L).twistedHomologyComplRestriction (preimage_mono (f := Subtype.val) h) k ≫
        TopPair.twistedHomologyMap (TopPair.excisionMap U Sᶜ) L k =
      TopPair.twistedHomologyMap (TopPair.excisionMap U Tᶜ) L k ≫
        L.twistedHomologyComplRestriction h k := by
  rw [twistedHomologyMap_excisionMap_comp_twistedHomologyComplRestriction,
    twistedHomologyComplRestriction_eq_twistedHomologyTotalToOuter]
  -- The two triples in `U` differ only in the proof of the inclusion of their subspaces.
  rfl

/-- **Excision onto an open neighbourhood of the closure, for local homology.** For an open set
`U` containing the closure of `K`, the isomorphism `Hₖ(U, U ∖ K; L|U) ≅ Hₖ(X, X ∖ K; L)` from the
local homology of `U` along the trace of `K`, with coefficients in the restriction of `L` to `U`, to
the local homology of `X` along `K`: the map induced by the inclusion of pairs
`(U, U ∖ K) ⟶ (X, X ∖ K)` (`TauCeti.LocalCoefficientSystem.twistedLocalHomologyExcisionIso_hom`). -/
def twistedLocalHomologyExcisionIso {U K : Set X} (hU : IsOpen U) (hK : closure K ⊆ U) (k : ℕ) :
    ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj
        L).twistedLocalHomology (Subtype.val ⁻¹' K) k ≅
      L.twistedLocalHomology K k :=
  -- The universe of the fibres is pinned by passing the instance explicitly.
  @asIso _ _ _ _ _ (TopPair.isIso_twistedHomologyMap_excisionMap_of_closure_subset L hU hK k)

/-- The excision isomorphism onto an open neighbourhood of the closure is the map induced by the
inclusion of pairs `(U, U ∖ K) ⟶ (X, X ∖ K)`. -/
lemma twistedLocalHomologyExcisionIso_hom {U K : Set X} (hU : IsOpen U) (hK : closure K ⊆ U)
    (k : ℕ) :
    (L.twistedLocalHomologyExcisionIso hU hK k).hom =
      TopPair.twistedHomologyMap (TopPair.excisionMap U Kᶜ) L k := by
  rw [twistedLocalHomologyExcisionIso]
  rfl

/-- The excision isomorphisms onto an open neighbourhood commute with the restriction maps. -/
lemma twistedHomologyComplRestriction_twistedLocalHomologyExcisionIso_hom_apply {U S T : Set X}
    (hU : IsOpen U) (hT : closure T ⊆ U) (h : S ⊆ T) (k : ℕ)
    (a : ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj
      L).twistedLocalHomology (Subtype.val ⁻¹' T) k) :
    L.twistedHomologyComplRestriction h k ((L.twistedLocalHomologyExcisionIso hU hT k).hom a) =
      (L.twistedLocalHomologyExcisionIso hU ((closure_mono h).trans hT) k).hom
        (((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj
          L).twistedHomologyComplRestriction (preimage_mono (f := Subtype.val) h) k a) := by
  rw [twistedLocalHomologyExcisionIso_hom, twistedLocalHomologyExcisionIso_hom]
  exact (ConcreteCategory.congr_hom
    (twistedHomologyComplRestriction_preimage_comp_twistedHomologyMap_excisionMap L U h k) a).symm

/-- The inverse excision isomorphisms onto an open neighbourhood commute with the restriction
maps. -/
lemma twistedHomologyComplRestriction_twistedLocalHomologyExcisionIso_inv_apply {U S T : Set X}
    (hU : IsOpen U) (hT : closure T ⊆ U) (h : S ⊆ T) (k : ℕ) (a : L.twistedLocalHomology T k) :
    ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj
        L).twistedHomologyComplRestriction (preimage_mono (f := Subtype.val) h) k
        ((L.twistedLocalHomologyExcisionIso hU hT k).inv a) =
      (L.twistedLocalHomologyExcisionIso hU ((closure_mono h).trans hT) k).inv
        (L.twistedHomologyComplRestriction h k a) := by
  conv_rhs => rw [← (L.twistedLocalHomologyExcisionIso hU hT k).inv_hom_id_apply a,
    twistedHomologyComplRestriction_twistedLocalHomologyExcisionIso_hom_apply, Iso.hom_inv_id_apply]

end Generic

end TauCeti.LocalCoefficientSystem
