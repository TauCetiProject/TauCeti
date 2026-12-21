/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

/-!
# Restricting a relative cup product to a smaller pair

For subsets `U` and `V` of `X` forming an excisive couple, the relative cup product
`Hᵖ(X, U) × H^q(X, V) ⟶ Hⁿ(X, U ∪ V)` (`TopCat.singularRelativeCup`) refines the cup product of
absolute and relative classes `Hᵖ(X) × H^q(X, Z) ⟶ Hⁿ(X, Z)` (`TopPair.singularCup`) for every
`Z ⊆ V`: restricted to `(X, Z)`, the relative cup product of `a` and `b` is the cup product of the
image of `a` in `Hᵖ(X)` with the restriction of `b` to `(X, Z)`
(`TopCat.singularCohomologyMap_ofSubsetMap_singularRelativeCup`). For classes pulled back along
two maps this reads `(f₁^* a ⌣ f₂^* b)|_(X, Z) = f₁^* a ⌣ f₂^* b|_(X, Z)`
(`TopCat.singularCohomologyMap_singularRelativeCupPullback_eq_singularCup`).

So a cup product `g^* a ⌣ u` of an absolute class `g^* a` with a relative class `u ∈ Hⁿ(X, Z)`,
such as the Thom map `a ↦ π^* a ⌣ u` of a vector bundle (`TauCeti.thomMap`), is the restriction of
a class relative to the larger subset `g⁻¹(A) ∪ Z` as soon as `a` comes from `Hᵖ(Y, A)` for an open
`A`: a class of the base supported near a point gives a class of the total space supported near a
point of the zero section.

The proof is at the level of chains. The relative chains of `(X, Z)` map to the chains of `X`
relative to the singular simplices lying in `U` or in `V`, since `Z ⊆ V`, and through this map the
relative Alexander–Whitney diagonal of `U` and `V` is the right relative Alexander–Whitney diagonal
of `(X, Z)` followed by the quotient maps to `C(X, U)` and `C(X, V)`.

## Main results

* `TopCat.singularCohomologyMap_ofSubsetMap_singularRelativeCup`: the restriction to `(X, Z)`,
  `Z ⊆ V`, of the relative cup product of `a ∈ Hᵖ(X, U)` and `b ∈ H^q(X, V)` is the cup product of
  the image of `a` in `Hᵖ(X)` with the restriction of `b`.
* `TopCat.singularCohomologyMap_singularRelativeCupPullback_eq_singularCup`: the same for the
  relative cup product of pulled-back classes.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, the relative cup products `Hᵏ(X) × Hˡ(X, A) ⟶ Hᵏ⁺ˡ(X, A)` and
  `Hᵏ(X, A) × Hˡ(X, B) ⟶ Hᵏ⁺ˡ(X, A ∪ B)`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C}

namespace TopCat

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C] {X : TopCat.{w}}

/-- The map of singular pairs `(X, Z) ⟶ (X, C(U) + C(V))` for `Z ⊆ V`, the identity on the
singular simplicial set of `X`. -/
private abbrev toSmallPairOfSubset {U V Z : Set X} (hZ : Z ⊆ V) :
    TopPair.toSSetPair.obj (TopPair.ofSubset Z) ⟶ (X.smallSingularSubcomplex ![U, V]).pair :=
  SSetPair.homMk (toSmallSingularSubcomplex ![U, V] (i := 1)
      (hZ.trans ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset)) (𝟙 _)
    ((toSmallSingularSubcomplex_ι _ _).trans (Category.comp_id _).symm)

private lemma toSmallPairOfSubset_comp_smallSingularSubcomplexPairToUnion {U V Z : Set X}
    (hZ : Z ⊆ V) (hZUV : Z ⊆ U ∪ V) :
    toSmallPairOfSubset (U := U) hZ ≫ smallSingularSubcomplexPairToUnion U V =
      TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hZUV) := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · have hsnd : TopPair.Hom.snd (TopPair.ofSubsetMap (𝟙 X) hZUV) =
        ofHom (ContinuousMap.inclusion hZUV) := by
      ext x
      exact Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ x)
    have : Mono (toSSet.map (ofHom (ContinuousMap.subtypeVal (U ∪ V)))) := Functor.map_mono _ _
    have key : toSmallSingularSubcomplex ![U, V] (i := 1)
        (hZ.trans ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset) ≫
          smallSingularSubcomplexToUnion U V =
        toSSet.map (ofHom (ContinuousMap.inclusion hZUV)) := by
      rw [← cancel_mono (toSSet.map (ofHom (ContinuousMap.subtypeVal (U ∪ V)))), Category.assoc,
        smallSingularSubcomplexToUnion_comp, toSmallSingularSubcomplex_ι, ← Functor.map_comp]
      rfl
    rw [MorphismProperty.Comma.comp_left, TopPair.toSSetPair_map_left, hsnd,
      smallSingularSubcomplexPairToUnion_left]
    exact key
  · rw [MorphismProperty.Comma.comp_right, smallSingularSubcomplexPairToUnion_right,
      TopPair.toSSetPair_map_right]
    exact (Category.comp_id _).trans
      ((congrArg toSSet.map (TopPair.ofSubsetMap_fst (𝟙 X) hZUV)).trans (toSSet.map_id X)).symm

/-- **A relative cup product restricted to a smaller pair.** For an excisive couple `U`, `V` of
subsets of `X` and `Z ⊆ V`, the restriction to `(X, Z)` of the relative cup product
`a ⌣ b ∈ Hⁿ(X, U ∪ V)` of `a ∈ Hᵖ(X, U)` and `b ∈ H^q(X, V)` is the cup product of the image of
`a` in `Hᵖ(X)` with the restriction of `b` to `(X, Z)`. -/
lemma singularCohomologyMap_ofSubsetMap_singularRelativeCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    {U V Z : Set X} (hUV : QuasiIso (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
      (smallSingularSubcomplexPairToUnion U V))) (hZ : Z ⊆ V) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (hZ.trans Set.subset_union_right)) n
        (singularRelativeCup k u μ U V hUV p q n h a b) =
      (TopPair.ofSubset Z).singularCup k u μ p q n h
        ((TopPair.ofSubset U).singularCohomologyπ R k M p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) hZ) q b) := by
  set ι := toSmallPairOfSubset (U := U) hZ
  set g := SSetPair.chainComplexMap (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hZ)) S
  -- The quotient maps to the relative chains of `(X, Z)` and of `(X, V)` and to the chains
  -- relative to the small simplices are compatible with `ι` and with `(X, Z) ⟶ (X, V)`.
  have hι : (TopPair.ofSubset Z).singularChainComplexπ T ≫ SSetPair.chainComplexMap ι T =
      (X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ T := by
    rw [← SSetPair.chainComplexπ_naturality T ι]
    -- `ι` is the identity on the singular simplicial set of `X`, read through `TopPair.fst`.
    erw [SSet.chainComplexMap_id]
    exact Category.id_comp ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ T)
  have hg : (TopPair.ofSubset Z).singularChainComplexπ S ≫ g =
      (TopPair.ofSubset V).singularChainComplexπ S := by
    have h1 : toSSet.map (TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 X) hZ)) = 𝟙 _ :=
      (congrArg toSSet.map (TopPair.ofSubsetMap_fst (𝟙 X) hZ)).trans (toSSet.map_id X)
    rw [← SSetPair.chainComplexπ_naturality S, TopPair.toSSetPair_map_right]
    -- The ambient space of `TopPair.ofSubset Z` is `X` only up to unfolding `TopPair.fst`.
    erw [h1, SSet.chainComplexMap_id]
    exact Category.id_comp _
  -- Through `ι`, the relative Alexander–Whitney diagonal of `U` and `V` is the right relative
  -- diagonal of `(X, Z)` followed by the quotient maps on both factors.
  have hD : SSetPair.chainComplexMap ι T ≫ relativeAlexanderWhitneyDiagonal U V u =
      (TopPair.ofSubset Z).rightAlexanderWhitneyDiagonal u ≫
        ((TopPair.ofSubset U).singularChainComplexπ R ⊗ₘ g) := by
    rw [← cancel_epi ((TopPair.ofSubset Z).singularChainComplexπ T), reassoc_of% hι]
    -- The small-chain pair is that of `X`, which `rw` does not see through `TopPair.fst`.
    erw [chainComplexπ_relativeAlexanderWhitneyDiagonal]
    rw [TopPair.singularChainComplexπ_rightAlexanderWhitneyDiagonal_assoc, ← hg]
    -- Left whiskering is the tensor product with the identity.
    have hw := HomologicalComplex.tensorHom_comp_tensorHom (𝟙 _)
      ((TopPair.ofSubset U).singularChainComplexπ R) ((TopPair.ofSubset Z).singularChainComplexπ S)
      g
    rw [Category.id_comp] at hw
    exact (congrArg (X.alexanderWhitneyDiagonal u ≫ ·) hw.symm).trans (Category.assoc _ _ _).symm
  rw [TopPair.singularCohomologyMap_eq,
    ← toSmallPairOfSubset_comp_smallSingularSubcomplexPairToUnion hZ
      (hZ.trans Set.subset_union_right), SSetPair.cochainComplexMap_comp,
    HomologicalComplex.homologyMap_comp,
    ConcreteCategory.comp_apply, homologyMap_cochainComplexMap_singularRelativeCup,
    TopPair.singularCup_def, TopPair.singularCohomologyMap_eq]
  exact (TauCeti.ChainComplex.cup_naturality _ μ _ _ _ _ hD p q n h a b).symm

variable {Y₁ Y₂ : TopCat.{w}}

/-- **A relative cup product of pulled-back classes restricted to a smaller pair.** For maps
`f₁ : X ⟶ Y₁` and `f₂ : X ⟶ Y₂`, open `A₁ ⊆ Y₁` and `A₂ ⊆ Y₂`, and `Z' ⊆ Z` with
`Z ⊆ f₁⁻¹(A₁) ∪ f₂⁻¹(A₂)` and `Z' ⊆ f₂⁻¹(A₂)`, the restriction to `(X, Z')` of the relative cup
product `f₁^* a ⌣ f₂^* b ∈ Hⁿ(X, Z)` of `a ∈ Hᵖ(Y₁, A₁)` and `b ∈ H^q(Y₂, A₂)` is the cup product
of the absolute class `f₁^* a ∈ Hᵖ(X)` with the class `f₂^* b ∈ H^q(X, Z')`. -/
lemma singularCohomologyMap_singularRelativeCupPullback_eq_singularCup (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁)
    (hA₂ : IsOpen A₂) {Z Z' : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (hZ' : Z' ⊆ f₂ ⁻¹' A₂)
    (hZ'Z : Z' ⊆ Z) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) hZ'Z) n
        (singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h a b) =
      (TopPair.ofSubset Z').singularCup k u μ p q n h
        (TopCat.singularCohomologyMap f₁ p ((TopPair.ofSubset A₁).singularCohomologyπ R k M p a))
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f₂ hZ') q b) := by
  have hf₂ : TopPair.ofSubsetMap (𝟙 X) hZ' ≫
      TopPair.ofSubsetMap f₂ (Set.mapsTo_preimage f₂ A₂) = TopPair.ofSubsetMap f₂ hZ' :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)
  have hres : TopPair.ofSubsetMap (𝟙 X) hZ'Z ≫
      TopPair.ofSubsetMap (𝟙 X)
        (Set.mapsTo_iff_subset_preimage.2 hZ : Set.MapsTo (𝟙 X) Z (f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂)) =
        TopPair.ofSubsetMap (𝟙 X) (hZ'Z.trans hZ) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)
  rw [singularRelativeCupPullback_apply, ← TopPair.singularCohomologyMap_comp_apply, hres,
    singularCohomologyMap_ofSubsetMap_singularRelativeCup k u μ _ hZ',
    TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap,
    ← TopPair.singularCohomologyMap_comp_apply, hf₂]

end TopCat
