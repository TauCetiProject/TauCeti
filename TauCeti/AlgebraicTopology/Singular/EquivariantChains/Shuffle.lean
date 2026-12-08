/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.EquivariantChains
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Pair
public import TauCeti.Topology.Category.TopPair.Action

/-!
# The shuffle product of invariant relative chains

Let monoids `G₁` and `G₂` act continuously on spaces `X₁` and `X₂`, preserving subsets `S₁` and
`S₂`, and on coefficient objects `L₁` and `L₂` of an abelian monoidal category `C`. Then `Gᵢ` acts
diagonally on the relative singular chains `C(Xᵢ, Sᵢ; Lᵢ)` (`TopPair.diagonalChainAction`), and
the `Gᵢ`-invariant chains `C(Xᵢ, Sᵢ; Lᵢ)^(Gᵢ)` are the limit of that action. The shuffle map of the
product of the pairs (`TopCat.shufflePair`)

`C(X₁, S₁; L₁) ⊗ C(X₂, S₂; L₂) ⟶ C(X₁ × X₂, S₁ × X₂ ∪ X₁ × S₂; L₁ ⊗ L₂)`

is natural in maps of both pairs and in both coefficient objects, so it intertwines the actions of
`g₁` and `g₂` on the two factors with the action of `(g₁, g₂)` on the product.

This file turns it into a chain map of invariant chains. Let a third monoid `G` act on a pair `P`
and on a coefficient object `L`, and let `φ₁ : G →* G₁` and `φ₂ : G →* G₂`. For a coefficient map
`c : L₁ ⊗ L₂ ⟶ L` and a map of pairs `m : (X₁ × X₂, S₁ × X₂ ∪ X₁ × S₂) ⟶ P`, write
`TopPair.shufflePairMap S₁ S₂ c m` for the composite

`C(X₁, S₁; L₁) ⊗ C(X₂, S₂; L₂) ⟶ C(X₁ × X₂, S₁ × X₂ ∪ X₁ × S₂; L₁ ⊗ L₂) ⟶ C(P; L)`

of the shuffle map, the coefficient map of `c` and the chain map of `m`. If `c` and `m` are
equivariant for `g ↦ (φ₁ g, φ₂ g)`, so is this composite
(`TopPair.shufflePairMap_diagonalChainAction_map`). An invariant chain is invariant under the image
of `G` (`TopPair.limit_π_comp_eqToHom_comp_diagonalChainAction`), so the composite induces the
**shuffle product of invariant chains** (`TopPair.invariantShufflePair`)

`C(X₁, S₁; L₁)^(G₁) ⊗ C(X₂, S₂; L₂)^(G₂) ⟶ C(P; L)^G`,

characterized by its composite with the inclusion of the invariant chains
(`TopPair.invariantShufflePair_π`). Only the existence of the three limits is assumed: the limit
functor need not be lax monoidal, and the tensor product of chain complexes need not be part of a
monoidal category.

For the deformation spaces of a product of implicit atlases, `G` is the isotropy group of a finite
set of charts of the product, `φ₁` and `φ₂` are its projections to the isotropy groups of the two
parts, and `m` identifies the deformation pair of the product with the product of the deformation
pairs of the factors (`TauCeti.Topology.ImplicitAtlas.PartialComplex.Prod`).

## Main definitions

* `TopPair.shufflePairMap`: the shuffle map of a product of pairs followed by a coefficient map and
  a map of pairs.
* `TopPair.invariantShufflePair`: the induced chain map of invariant chains.

## Main results

* `TopPair.shufflePairMap_diagonalChainAction_map`: equivariance of `TopPair.shufflePairMap`.
* `TopPair.invariantShufflePair_π`: the characterization of the shuffle product of invariant
  chains.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 6.3.2 (the product of
  the virtual cochain complexes of implicit atlases, by the relative shuffle map on invariant
  chains).
* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {G₁ G₂ G : Type*} [Monoid G₁] [Monoid G₂] [Monoid G]
  {X₁ X₂ : TopCat.{w}} [MulAction G₁ X₁] [ContinuousConstSMul G₁ X₁] [MulAction G₂ X₂]
  [ContinuousConstSMul G₂ X₂] {S₁ : Set X₁} {S₂ : Set X₂}
  (hS₁ : ∀ g : G₁, Set.MapsTo (g • ·) S₁ S₁) (hS₂ : ∀ g : G₂, Set.MapsTo (g • ·) S₂ S₂)

include hS₁ hS₂ in
/-- The product of the actions `g₁ • ·` and `g₂ • ·` carries `S₁ × X₂ ∪ X₁ × S₂` into itself. -/
private lemma mapsTo_smul_tensorHom_smul_preimage_union (g₁ : G₁) (g₂ : G₂) :
    Set.MapsTo (TopCat.ofHom ⟨(g₁ • · : X₁ → X₁), continuous_const_smul g₁⟩ ⊗ₘ
        TopCat.ofHom ⟨(g₂ • · : X₂ → X₂), continuous_const_smul g₂⟩)
      (CartesianMonoidalCategory.fst X₁ X₂ ⁻¹' S₁ ∪ CartesianMonoidalCategory.snd X₁ X₂ ⁻¹' S₂)
      (CartesianMonoidalCategory.fst X₁ X₂ ⁻¹' S₁ ∪ CartesianMonoidalCategory.snd X₁ X₂ ⁻¹' S₂) :=
  TopCat.mapsTo_tensorHom_preimage_union _ _ (hS₁ g₁) (hS₂ g₂)

variable (L₁ : SingleObj G₁ ⥤ C) (L₂ : SingleObj G₂ ⥤ C)

/-- **The shuffle map is equivariant.** The shuffle map of the product of the pairs `(X₁, S₁)` and
`(X₂, S₂)` intertwines the actions of `g₁` and `g₂` on the relative chains with coefficients in
`L₁` and `L₂`, each its action on coefficients followed by the map of pairs `gᵢ • ·`, with the
action of `(g₁, g₂)` on the relative chains of the product with coefficients in `L₁ ⊗ L₂`. -/
private theorem shufflePair_diagonalChainAction_map (g₁ : G₁) (g₂ : G₂) :
    ((((SSetPair.chainComplexFunctor C).map
          (L₁.map (X := SingleObj.star G₁) (Y := SingleObj.star G₁) g₁)).app
          (toSSetPair.obj (ofSubset S₁)) ≫
        singularChainComplexMap ((ofSubsetActionFunctor X₁ G₁ S₁ hS₁).map
          (X := SingleObj.star G₁) (Y := SingleObj.star G₁) g₁) (L₁.obj (SingleObj.star G₁))) ⊗ₘ
      (((SSetPair.chainComplexFunctor C).map
          (L₂.map (X := SingleObj.star G₂) (Y := SingleObj.star G₂) g₂)).app
          (toSSetPair.obj (ofSubset S₂)) ≫
        singularChainComplexMap ((ofSubsetActionFunctor X₂ G₂ S₂ hS₂).map
          (X := SingleObj.star G₂) (Y := SingleObj.star G₂) g₂) (L₂.obj (SingleObj.star G₂)))) ≫
      TopCat.shufflePair X₁ X₂ S₁ S₂ (L₁.obj (SingleObj.star G₁)) (L₂.obj (SingleObj.star G₂)) =
    TopCat.shufflePair X₁ X₂ S₁ S₂ (L₁.obj (SingleObj.star G₁)) (L₂.obj (SingleObj.star G₂)) ≫
      ((SSetPair.chainComplexFunctor C).map
        (L₁.map (X := SingleObj.star G₁) (Y := SingleObj.star G₁) g₁ ⊗ₘ
          L₂.map (X := SingleObj.star G₂) (Y := SingleObj.star G₂) g₂)).app
        (toSSetPair.obj (ofSubset (CartesianMonoidalCategory.fst X₁ X₂ ⁻¹' S₁ ∪
          CartesianMonoidalCategory.snd X₁ X₂ ⁻¹' S₂))) ≫
      singularChainComplexMap (ofSubsetMap _
        (mapsTo_smul_tensorHom_smul_preimage_union hS₁ hS₂ g₁ g₂))
        (L₁.obj (SingleObj.star G₁) ⊗ L₂.obj (SingleObj.star G₂)) := by
  -- The tensor product of chain maps is `mapBifunctorMap`, which splits the two composites into
  -- the coefficient maps followed by the maps of pairs. The maps of pairs pass through the shuffle
  -- map by its naturality in pairs, and then the coefficient maps by its naturality in
  -- coefficients.
  refine (congrArg (· ≫ _) (HomologicalComplex.mapBifunctorMap_comp _ _ _ _ _ _)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (TopCat.shufflePair_naturality X₁ X₂ S₁ S₂ _ _
    (TopCat.ofHom ⟨(g₁ • · : X₁ → X₁), continuous_const_smul g₁⟩) (hS₁ g₁)
    (TopCat.ofHom ⟨(g₂ • · : X₂ → X₂), continuous_const_smul g₂⟩) (hS₂ g₂))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (TopCat.shufflePair_coefficient_naturality X₁ X₂ S₁ S₂ _ _ _ _)).trans (Category.assoc _ _ _))

section Map

variable {R₁ R₂ R : C} {P : TopPair.{w}}

variable (S₁ S₂) in
/-- **The shuffle map of a product of pairs, followed by a coefficient map and a map of pairs**:
for `c : R₁ ⊗ R₂ ⟶ R` and a map of pairs `m : (X₁ × X₂, S₁ × X₂ ∪ X₁ × S₂) ⟶ P`, the composite
`C(X₁, S₁; R₁) ⊗ C(X₂, S₂; R₂) ⟶ C(X₁ × X₂, S₁ × X₂ ∪ X₁ × S₂; R₁ ⊗ R₂) ⟶ C(P; R)` of the shuffle
map (`TopCat.shufflePair`), the coefficient map of `c` and the chain map of `m`. -/
def shufflePairMap (c : R₁ ⊗ R₂ ⟶ R)
    (m : ofSubset (CartesianMonoidalCategory.fst X₁ X₂ ⁻¹' S₁ ∪
      CartesianMonoidalCategory.snd X₁ X₂ ⁻¹' S₂) ⟶ P) :
    (ofSubset S₁).singularChainComplex R₁ ⊗ (ofSubset S₂).singularChainComplex R₂ ⟶
      P.singularChainComplex R :=
  TopCat.shufflePair X₁ X₂ S₁ S₂ R₁ R₂ ≫
    ((SSetPair.chainComplexFunctor C).map c).app
      (toSSetPair.obj (ofSubset (CartesianMonoidalCategory.fst X₁ X₂ ⁻¹' S₁ ∪
        CartesianMonoidalCategory.snd X₁ X₂ ⁻¹' S₂))) ≫
    singularChainComplexMap m R

variable (S₁ S₂) in
theorem shufflePairMap_def (c : R₁ ⊗ R₂ ⟶ R)
    (m : ofSubset (CartesianMonoidalCategory.fst X₁ X₂ ⁻¹' S₁ ∪
      CartesianMonoidalCategory.snd X₁ X₂ ⁻¹' S₂) ⟶ P) :
    shufflePairMap S₁ S₂ c m = TopCat.shufflePair X₁ X₂ S₁ S₂ R₁ R₂ ≫
      ((SSetPair.chainComplexFunctor C).map c).app
        (toSSetPair.obj (ofSubset (CartesianMonoidalCategory.fst X₁ X₂ ⁻¹' S₁ ∪
          CartesianMonoidalCategory.snd X₁ X₂ ⁻¹' S₂))) ≫
      singularChainComplexMap m R :=
  (rfl)

end Map

section Equivariance

variable {L₁ L₂} (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ TopPair.{w}) (φ₁ : G →* G₁)
  (φ₂ : G →* G₂)

/-- **The shuffle map followed by equivariant maps is equivariant.** Let `G` act on a pair `P` and
on a coefficient object `L`, and let `φ₁ : G →* G₁` and `φ₂ : G →* G₂`. If the coefficient map
`c : L₁ ⊗ L₂ ⟶ L` and the map of pairs `m : (X₁ × X₂, S₁ × X₂ ∪ X₁ × S₂) ⟶ P` intertwine the
actions of `(φ₁ g, φ₂ g)` with that of `g`, then so does `TopPair.shufflePairMap S₁ S₂ c m`, for
the actions on relative chains by the coefficient map of the action on coefficients followed by
the chain map of the action on the pair. -/
@[reassoc]
theorem shufflePairMap_diagonalChainAction_map
    (c : L₁.obj (SingleObj.star G₁) ⊗ L₂.obj (SingleObj.star G₂) ⟶ L.obj (SingleObj.star G))
    (hc : ∀ g : G, (L₁.map (X := SingleObj.star G₁) (Y := SingleObj.star G₁) (φ₁ g) ⊗ₘ
        L₂.map (X := SingleObj.star G₂) (Y := SingleObj.star G₂) (φ₂ g)) ≫ c =
      c ≫ L.map (X := SingleObj.star G) (Y := SingleObj.star G) g)
    (m : ofSubset (CartesianMonoidalCategory.fst X₁ X₂ ⁻¹' S₁ ∪
      CartesianMonoidalCategory.snd X₁ X₂ ⁻¹' S₂) ⟶ P.obj (SingleObj.star G))
    (hm : ∀ (g : G) (x : X₁) (y : X₂), Hom.fst m (φ₁ g • x, φ₂ g • y) =
      Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g) (Hom.fst m (x, y)))
    (g : G) :
    ((((SSetPair.chainComplexFunctor C).map
          (L₁.map (X := SingleObj.star G₁) (Y := SingleObj.star G₁) (φ₁ g))).app
          (toSSetPair.obj (ofSubset S₁)) ≫
        singularChainComplexMap ((ofSubsetActionFunctor X₁ G₁ S₁ hS₁).map
          (X := SingleObj.star G₁) (Y := SingleObj.star G₁) (φ₁ g))
          (L₁.obj (SingleObj.star G₁))) ⊗ₘ
      (((SSetPair.chainComplexFunctor C).map
          (L₂.map (X := SingleObj.star G₂) (Y := SingleObj.star G₂) (φ₂ g))).app
          (toSSetPair.obj (ofSubset S₂)) ≫
        singularChainComplexMap ((ofSubsetActionFunctor X₂ G₂ S₂ hS₂).map
          (X := SingleObj.star G₂) (Y := SingleObj.star G₂) (φ₂ g))
          (L₂.obj (SingleObj.star G₂)))) ≫ shufflePairMap S₁ S₂ c m =
    shufflePairMap S₁ S₂ c m ≫
      ((SSetPair.chainComplexFunctor C).map
          (L.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).app
        (toSSetPair.obj (P.obj (SingleObj.star G))) ≫
      singularChainComplexMap (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)
        (L.obj (SingleObj.star G)) := by
  rw [shufflePairMap_def]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (shufflePair_diagonalChainAction_map hS₁ hS₂ L₁ L₂ (φ₁ g) (φ₂ g)))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  -- The remaining square is the interchange law of the relative chain bifunctor, together with
  -- the equivariance of `c` and of `m`. The chain complexes of the pairs appear both as values of
  -- the bifunctor and as relative chain complexes, which agree only up to unfolding, so the
  -- composites are reassociated by hand.
  have hc' := congrArg (fun f ↦ ((SSetPair.chainComplexFunctor C).map f).app
    (toSSetPair.obj (ofSubset (CartesianMonoidalCategory.fst X₁ X₂ ⁻¹' S₁ ∪
      CartesianMonoidalCategory.snd X₁ X₂ ⁻¹' S₂)))) (hc g)
  simp only [Functor.map_comp, NatTrans.comp_app] at hc'
  have hmg : ofSubsetMap _
      (mapsTo_smul_tensorHom_smul_preimage_union hS₁ hS₂ (φ₁ g) (φ₂ g)) ≫ m =
      m ≫ P.map (X := SingleObj.star G) (Y := SingleObj.star G) g :=
    hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun p ↦ by
      rw [Hom.fst_comp, Hom.fst_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        ofSubsetMap_fst_apply]
      -- The product of the two actions sends `p` to `(φ₁ g • p.1, φ₂ g • p.2)`: this is
      -- `TopCat.tensor_apply`, applied by `congrArg` since `p` is a point of the pair, whose
      -- underlying space is `X₁ ⊗ X₂` only up to unfolding.
      exact (congrArg (ConcreteCategory.hom (Hom.fst m)) (TopCat.tensor_apply _ _ p)).trans
        (hm g p.1 p.2))
  have hm' := (singularChainComplexMap_comp _ _ _).symm.trans
    ((congrArg (fun f ↦ singularChainComplexMap f (L.obj (SingleObj.star G))) hmg).trans
      (singularChainComplexMap_comp _ _ _))
  have hnat₁ := ((SSetPair.chainComplexFunctor C).map c).naturality (toSSetPair.map (ofSubsetMap _
    (mapsTo_smul_tensorHom_smul_preimage_union hS₁ hS₂ (φ₁ g) (φ₂ g))))
  have hnat₂ := ((SSetPair.chainComplexFunctor C).map
    (L.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).naturality (toSSetPair.map m)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).trans <| (whisker_eq _ ((Category.assoc _ _ _).symm.trans
    ((eq_whisker hnat₁ _).trans (Category.assoc _ _ _)))).trans <|
    (Category.assoc _ _ _).symm.trans <| (eq_whisker hc' _).trans <|
    (Category.assoc _ _ _).trans <| whisker_eq _ <| (whisker_eq _ hm').trans <|
    (Category.assoc _ _ _).symm.trans <| (eq_whisker hnat₂.symm _).trans (Category.assoc _ _ _)

end Equivariance

section Invariants

variable {L₁ L₂} (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ TopPair.{w}) {φ₁ : G →* G₁}
  {φ₂ : G →* G₂}
  {c : L₁.obj (SingleObj.star G₁) ⊗ L₂.obj (SingleObj.star G₂) ⟶ L.obj (SingleObj.star G)}
  (hc : ∀ g : G, (L₁.map (X := SingleObj.star G₁) (Y := SingleObj.star G₁) (φ₁ g) ⊗ₘ
      L₂.map (X := SingleObj.star G₂) (Y := SingleObj.star G₂) (φ₂ g)) ≫ c =
    c ≫ L.map (X := SingleObj.star G) (Y := SingleObj.star G) g)
  {m : ofSubset (CartesianMonoidalCategory.fst X₁ X₂ ⁻¹' S₁ ∪
    CartesianMonoidalCategory.snd X₁ X₂ ⁻¹' S₂) ⟶ P.obj (SingleObj.star G)}
  (hm : ∀ (g : G) (x : X₁) (y : X₂), Hom.fst m (φ₁ g • x, φ₂ g • y) =
    Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g) (Hom.fst m (x, y)))
  [HasLimit (diagonalChainAction L₁ (ofSubsetActionFunctor X₁ G₁ S₁ hS₁))]
  [HasLimit (diagonalChainAction L₂ (ofSubsetActionFunctor X₂ G₂ S₂ hS₂))]
  [HasLimit (diagonalChainAction L P)]

include hc hm in
/-- **The shuffle product of invariant chains**,
`C(X₁, S₁; L₁)^(G₁) ⊗ C(X₂, S₂; L₂)^(G₂) ⟶ C(P; L)^G`: the composite of the inclusions of the
invariant chains with `TopPair.shufflePairMap S₁ S₂ c m`, which lands in the `G`-invariant chains
because `c` and `m` are equivariant for `g ↦ (φ₁ g, φ₂ g)`
(`TopPair.shufflePairMap_diagonalChainAction_map`). -/
def invariantShufflePair :
    limit (diagonalChainAction L₁ (ofSubsetActionFunctor X₁ G₁ S₁ hS₁)) ⊗
        limit (diagonalChainAction L₂ (ofSubsetActionFunctor X₂ G₂ S₂ hS₂)) ⟶
      limit (diagonalChainAction L P) :=
  limit.lift _
    { pt := _
      π :=
        { app _ := ((limit.π _ (SingleObj.star G₁) ≫ eqToHom (diagonalChainAction_obj_eq L₁
              (P := ofSubsetActionFunctor X₁ G₁ S₁ hS₁) (SingleObj.star G₁))) ⊗ₘ
            (limit.π _ (SingleObj.star G₂) ≫ eqToHom (diagonalChainAction_obj_eq L₂
              (P := ofSubsetActionFunctor X₂ G₂ S₂ hS₂) (SingleObj.star G₂)))) ≫
            shufflePairMap S₁ S₂ c m ≫
            eqToHom (diagonalChainAction_obj_eq L (P := P) (SingleObj.star G)).symm
          naturality _ _ g := by
            -- The inclusions of the invariant chains absorb the actions of `φ₁ g` and `φ₂ g`, which
            -- pass through `shufflePairMap S₁ S₂ c m` to the action of `g`.
            have hT := (HomologicalComplex.mapBifunctorMap_comp _ _
              (limit.π _ (SingleObj.star G₁) ≫ eqToHom (diagonalChainAction_obj_eq L₁
                (P := ofSubsetActionFunctor X₁ G₁ S₁ hS₁) (SingleObj.star G₁))) _
              (limit.π _ (SingleObj.star G₂) ≫ eqToHom (diagonalChainAction_obj_eq L₂
                (P := ofSubsetActionFunctor X₂ G₂ S₂ hS₂) (SingleObj.star G₂))) _).symm.trans
              (congrArg₂ (· ⊗ₘ ·)
                ((Category.assoc _ _ _).trans (limit_π_comp_eqToHom_comp_diagonalChainAction L₁
                  (P := ofSubsetActionFunctor X₁ G₁ S₁ hS₁) (φ₁ g)))
                ((Category.assoc _ _ _).trans (limit_π_comp_eqToHom_comp_diagonalChainAction L₂
                  (P := ofSubsetActionFunctor X₂ G₂ S₂ hS₂) (φ₂ g))))
            have hD : eqToHom (diagonalChainAction_obj_eq L (P := P) (SingleObj.star G)).symm ≫
                (diagonalChainAction L P).map (X := SingleObj.star G) (Y := SingleObj.star G) g =
                (((SSetPair.chainComplexFunctor C).map
                    (L.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).app
                  (toSSetPair.obj (P.obj (SingleObj.star G))) ≫
                  singularChainComplexMap (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)
                    (L.obj (SingleObj.star G))) ≫
                eqToHom (diagonalChainAction_obj_eq L (P := P) (SingleObj.star G)).symm := by
              rw [(comp_eqToHom_iff _ _ _).1 (diagonalChainAction_map_comp_eqToHom L (P := P) g)]
              simp
            refine (Category.id_comp _).trans (Eq.symm ?_)
            exact (Category.assoc _ _ _).trans <| (whisker_eq _ <| (Category.assoc _ _ _).trans <|
              (whisker_eq _ hD).trans <| (Category.assoc _ _ _).symm.trans <|
              (eq_whisker (shufflePairMap_diagonalChainAction_map hS₁ hS₂ L P φ₁ φ₂ c hc m hm
                g).symm _).trans (Category.assoc _ _ _)).trans <|
              (Category.assoc _ _ _).symm.trans (eq_whisker hT _) } }

/-- **The shuffle product of invariant chains is the shuffle map on the invariant chains**: read
in the relative chain complexes, the inclusion of the `G`-invariant chains after
`TopPair.invariantShufflePair` is the tensor product of the inclusions of the `G₁`- and
`G₂`-invariant chains followed by `TopPair.shufflePairMap S₁ S₂ c m`. -/
@[reassoc]
theorem invariantShufflePair_π :
    invariantShufflePair hS₁ hS₂ L P hc hm ≫ limit.π (diagonalChainAction L P) (SingleObj.star G) ≫
        eqToHom (diagonalChainAction_obj_eq L (P := P) (SingleObj.star G)) =
      ((limit.π _ (SingleObj.star G₁) ≫ eqToHom (diagonalChainAction_obj_eq L₁
          (P := ofSubsetActionFunctor X₁ G₁ S₁ hS₁) (SingleObj.star G₁))) ⊗ₘ
        (limit.π _ (SingleObj.star G₂) ≫ eqToHom (diagonalChainAction_obj_eq L₂
          (P := ofSubsetActionFunctor X₂ G₂ S₂ hS₂) (SingleObj.star G₂)))) ≫
        shufflePairMap S₁ S₂ c m := by
  rw [invariantShufflePair, limit.lift_π_assoc]
  -- The `eqToHom` back to the limit diagram and the `eqToHom` out of it cancel.
  exact (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    ((whisker_eq _ ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))))

end Invariants

end TopPair
