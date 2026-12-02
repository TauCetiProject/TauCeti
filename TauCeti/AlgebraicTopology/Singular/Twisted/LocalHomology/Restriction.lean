/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import TauCeti.AlgebraicTopology.Singular.Twisted.ConstantNaturality
public import TauCeti.AlgebraicTopology.Singular.Twisted.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple

/-!
# Restriction maps of local homology with local coefficients

Let `L` be a local coefficient system of modules on a topological space `X`. For a subset `S` of
`X`, the local homology of `X` along `S` with coefficients in `L` is the relative twisted homology
`Hₖ(X, X ∖ S; L)` (`TauCeti.LocalCoefficientSystem.twistedLocalHomology`). For `S ⊆ T` the
identity of `X` induces the restriction `Hₖ(X, X ∖ T; L) ⟶ Hₖ(X, X ∖ S; L)`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyRestriction`), the quotient map of the triple
`(X, X ∖ S, X ∖ T)`. These form a presheaf on the subsets of `X`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyFunctor`).

The restrictions are compatible with the two comparisons that reduce twisted local homology to
local homology with constant coefficients:

* with the identification `Hₖ(X, X ∖ K; L) ≅ Hₖ(X, X ∖ K; L')` given by an identification of `L`
  and `L'` near the closure of `K` (`TopPair.twistedHomologyComplIsoOfRestrictIso`),
  for all `K` whose closure lies in one open set
  (`twistedLocalHomologyRestriction_comp_twistedHomologyComplIsoOfRestrictIso_hom`);
* with the identification of twisted homology with constant coefficients and ordinary singular
  homology (`TopPair.twistedHomologyConstantIso`), under which the restriction becomes the map of
  relative singular homology induced by the identity of `X`
  (`twistedLocalHomologyRestriction_comp_twistedHomologyConstantIso_hom`).

So a statement about restriction maps of local homology which holds for constant coefficients
transfers to coefficients that are only constant near the sets involved, such as an arbitrary
local system near a compact set in a chart ball; this is how
`TauCeti.LocalCoefficientSystem.twistedLocalHomologySystem` is constructed.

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

/-- For `S ⊆ T`, the restriction `Hₖ(X, X ∖ T; L) ⟶ Hₖ(X, X ∖ S; L)` induced by the identity of
`X`: the quotient map of the triple `(X, X ∖ S, X ∖ T)`. -/
def twistedLocalHomologyRestriction {S T : Set X} (h : S ⊆ T) (k : ℕ) :
    L.twistedLocalHomology T k ⟶ L.twistedLocalHomology S k :=
  (TopTriple.ofSubset (compl_subset_compl.2 h)).twistedHomologyTotalToOuter L k

lemma twistedLocalHomologyRestriction_def {S T : Set X} (h : S ⊆ T) (k : ℕ) :
    L.twistedLocalHomologyRestriction h k =
      (TopTriple.ofSubset (compl_subset_compl.2 h)).twistedHomologyTotalToOuter L k :=
  (rfl)

@[simp]
lemma twistedLocalHomologyRestriction_refl (S : Set X) (k : ℕ) :
    L.twistedLocalHomologyRestriction (subset_refl S) k = 𝟙 _ := by
  let T := TopTriple.ofSubset (compl_subset_compl.2 (subset_refl S))
  -- The total and outer pairs of `T` are both `(X, X ∖ S)`, and the quotient map between them is
  -- induced by the identity of the ambient chains.
  have : T.twistedChainComplexTotalToOuter L = 𝟙 _ :=
    (@cancel_epi _ _ _ _ _ _
      (TopPair.epi_twistedChainComplexπ (P := TopTriple.totalPair.obj T) L)).1
      ((T.twistedChainComplexπ_comp_totalToOuter L).trans (Category.comp_id _).symm)
  exact (congrArg (HomologicalComplex.homologyMap · k) this).trans
    (HomologicalComplex.homologyMap_id _ _)

@[reassoc (attr := simp)]
lemma twistedLocalHomologyRestriction_comp {S T W : Set X} (h₁ : S ⊆ T) (h₂ : T ⊆ W) (k : ℕ) :
    L.twistedLocalHomologyRestriction h₂ k ≫ L.twistedLocalHomologyRestriction h₁ k =
      L.twistedLocalHomologyRestriction (h₁.trans h₂) k :=
  TopTriple.twistedHomologyTotalToOuter_ofSubset_comp _ _ L k

/-- The local homology groups `Hₖ(X, X ∖ S; L)` of the subsets `S` of `X` with coefficients in
`L`, with the restriction maps, as a presheaf on the subsets of `X`. -/
@[expose, simps]
def twistedLocalHomologyFunctor (k : ℕ) : (Set X)ᵒᵖ ⥤ ModuleCat.{max v w} R where
  obj S := L.twistedLocalHomology S.unop k
  map f := L.twistedLocalHomologyRestriction (leOfHom f.unop) k
  map_id S := L.twistedLocalHomologyRestriction_refl S.unop k
  map_comp f g := (L.twistedLocalHomologyRestriction_comp (leOfHom g.unop) (leOfHom f.unop) k).symm

/-- **Restriction commutes with excision.** For `S ⊆ T` and a subset `U` of `X`, restricting from
`T` to `S` after the excision inclusion `(U, U ∖ T) ⟶ (X, X ∖ T)` is the excision inclusion
`(U, U ∖ S) ⟶ (X, X ∖ S)` after restricting from `U ∩ T` to `U ∩ S` in `U`, with coefficients in
the restriction of `L` to `U`. -/
lemma twistedHomologyMap_excisionMap_comp_twistedLocalHomologyRestriction (U : Set X)
    {S T : Set X} (h : S ⊆ T) (k : ℕ) :
    TopPair.twistedHomologyMap (TopPair.excisionMap U Tᶜ) L k ≫
        L.twistedLocalHomologyRestriction h k =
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
  exact this.symm

variable {L} {L' : LocalCoefficientSystem.{u, v, max v w} R X}

/-- **Restriction commutes with changing the coefficients near the sets.** Let `U` be open, let
`S ⊆ T` with the closure of `T` inside `U`, and let `e` identify the restrictions of `L` and `L'`
to `U`. Then the identifications `Hₖ(X, X ∖ T; L) ≅ Hₖ(X, X ∖ T; L')` and
`Hₖ(X, X ∖ S; L) ≅ Hₖ(X, X ∖ S; L')` given by `e`
(`TopPair.twistedHomologyComplIsoOfRestrictIso`) commute with the restrictions from `T` to `S`. -/
@[reassoc]
lemma twistedLocalHomologyRestriction_comp_twistedHomologyComplIsoOfRestrictIso_hom {U S T : Set X}
    (hU : IsOpen U) (hT : closure T ⊆ U) (h : S ⊆ T)
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L')
    (k : ℕ) :
    L.twistedLocalHomologyRestriction h k ≫
        (TopPair.twistedHomologyComplIsoOfRestrictIso hU ((closure_mono h).trans hT) e k).hom =
      (TopPair.twistedHomologyComplIsoOfRestrictIso hU hT e k).hom ≫
        L'.twistedLocalHomologyRestriction h k := by
  have := TopPair.isIso_twistedHomologyMap_excisionMap_of_closure_subset L hU hT k
  have h₁ := twistedHomologyMap_excisionMap_comp_twistedLocalHomologyRestriction L U h k
  have h₂ := TopPair.twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom
    hU ((closure_mono h).trans hT) e k
  have h₃ := TopPair.twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom
    hU hT e k
  have h₄ := twistedHomologyMap_excisionMap_comp_twistedLocalHomologyRestriction L' U h k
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

/-- The chain-level form of
`twistedLocalHomologyRestriction_comp_twistedHomologyConstantIso_hom`. -/
private lemma twistedChainComplexTotalToOuter_comp_twistedChainComplexConstantIso_hom {S T : Set X}
    (h : S ⊆ T) :
    (TopTriple.ofSubset (compl_subset_compl.2 h)).twistedChainComplexTotalToOuter
        ((constantFunctor X).obj N) ≫
        ((TopPair.ofSubset (Sᶜ : Set X)).twistedChainComplexConstantIso N).hom =
      ((TopPair.ofSubset (Tᶜ : Set X)).twistedChainComplexConstantIso N).hom ≫
        TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.2 h)) N := by
  let T' := TopTriple.ofSubset (compl_subset_compl.2 h)
  refine (@cancel_epi _ _ _ _ _ _ (TopPair.epi_twistedChainComplexπ
    (P := TopTriple.totalPair.obj T') ((constantFunctor X).obj N))).1 ?_
  have h₁ := T'.twistedChainComplexπ_comp_totalToOuter_assoc ((constantFunctor X).obj N)
    ((TopPair.ofSubset (Sᶜ : Set X)).twistedChainComplexConstantIso N).hom
  have h₂ :=
    (TopPair.ofSubset (Sᶜ : Set X)).twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom N
  have h₃ := TopPair.twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom_assoc
    (TopPair.ofSubset (Tᶜ : Set X)) N
    (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.2 h)) N)
  have h₄ := TopPair.singularChainComplexπ_pair_naturality
    (TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.2 h)) N
  have h₅ : SSet.chainComplexMap (TopCat.toSSet.map
      (TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.2 h)))) N = 𝟙 _ :=
    (congrArg (fun f ↦ SSet.chainComplexMap (TopCat.toSSet.map f) N)
      (TopPair.ofSubsetMap_fst _ _)).trans <|
    (congrArg (SSet.chainComplexMap · N) (TopCat.toSSet.map_id X)).trans
      (SSet.chainComplexMap_id _ N)
  -- Both sides are the absolute comparison followed by the quotient map to `(X, X ∖ S)`; the
  -- pairs of the triple agree with `TopPair.ofSubset` only up to unfolding, so the equalities are
  -- composed as terms.
  have h₆ := (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h₅.symm).trans h₄)
  exact h₁.trans (h₂.trans ((congrArg (_ ≫ ·) h₆).trans
    ((Category.assoc _ _ _).symm.trans h₃.symm)))

/-- **Restriction with constant coefficients is ordinary restriction.** Under the identification
of twisted homology with constant coefficients `N` and ordinary singular homology
(`TopPair.twistedHomologyConstantIso`), the restriction `Hₖ(X, X ∖ T; N) ⟶ Hₖ(X, X ∖ S; N)` is the
map of relative singular homology induced by the identity of `X`. -/
@[reassoc]
lemma twistedLocalHomologyRestriction_comp_twistedHomologyConstantIso_hom {S T : Set X} (h : S ⊆ T)
    (k : ℕ) :
    ((constantFunctor X).obj N).twistedLocalHomologyRestriction h k ≫
        ((TopPair.ofSubset (Sᶜ : Set X)).twistedHomologyConstantIso N k).hom =
      ((TopPair.ofSubset (Tᶜ : Set X)).twistedHomologyConstantIso N k).hom ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.2 h)) N k := by
  have := congrArg (HomologicalComplex.homologyMap · k)
    (twistedChainComplexTotalToOuter_comp_twistedChainComplexConstantIso_hom N h)
  rw [TopPair.twistedHomologyConstantIso_hom, TopPair.twistedHomologyConstantIso_hom]
  exact (HomologicalComplex.homologyMap_comp _ _ k).symm.trans
    (this.trans (HomologicalComplex.homologyMap_comp _ _ k))

end TauCeti.LocalCoefficientSystem
