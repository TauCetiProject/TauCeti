/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.CrossProduct.Basic
public import TauCeti.AlgebraicTopology.Singular.Shuffle.Relative
public import TauCeti.AlgebraicTopology.Singular.Triple

/-!
# The relative cross products in singular homology

Let `X` and `Y` be topological spaces with subsets `A ⊆ X` and `B ⊆ Y`, and let `R` and `S` be
coefficient objects in an abelian monoidal preadditive category `C` with `w`-indexed coproducts
whose tensor functors `tensorLeft` and `tensorRight` preserve `w`-indexed discrete colimits. This
file defines both relative homology cross products:

* `TopCat.singularHomologyCrossRel`: the **one-relative-factor cross product**
  `Hₚ(X, B; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y, fst⁻¹(B); R ⊗ S)` (`p + q = n`), obtained by composing
  `HomologicalComplex.homologyCross` with `TopCat.shuffleRel`, together with its naturality in
  pairs and spaces (`TopCat.singularHomologyCrossRel_naturality`) and in coefficients
  (`TopCat.singularHomologyCrossRel_coefficient_naturality`), compatibility with the absolute cross
  product (`TopCat.singularHomologyCross_comp_singularHomologyπ`), connecting morphism formula
  (`TopCat.singularHomologyCrossRel_comp_singularHomologyδ`), and the nested-subspace version
  `TopCat.singularHomologyCrossRelOfInclusion`.
* `TopCat.singularHomologyCrossPair`: the **relative homology cross product of two pairs**
  `Hₚ(X, A; R) ⊗ H_q(Y, B; S) ⟶ Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)` (`p + q = n`), obtained by
  composing `HomologicalComplex.homologyCross` with `TopCat.shufflePair`, with cycle evaluation
  (`TopCat.homologyπ_tensorHom_singularHomologyCrossPair`), compatibility with the absolute cross
  product (`TopCat.singularHomologyπ_tensorHom_singularHomologyCrossPair`), restriction from
  `TopCat.singularHomologyCrossRel` (`TopCat.singularHomologyCrossRel_comp_singularHomologyMap`),
  naturality in pairs (`TopCat.singularHomologyCrossPair_naturality`) and coefficients
  (`TopCat.singularHomologyCrossPair_coefficient_naturality`), and graded commutativity in a
  braided coefficient category (`TopCat.homologyCross_comp_homologyMap_shufflePair_comp_braiding`).

`TopCat.singularHomologyCrossPair` feeds the Kronecker duality formulas for relative cohomology
cross products and pulled-back cup products in
`TauCeti.AlgebraicTopology.Cohomology.CrossProduct.Relative` and the local homology cross product
in `TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Basic`. Those Kronecker multiplicativity
formulas need only `WalkingParallelPair` and `w`-indexed discrete colimit preservation (plus open
`A`, `B` and `v ≫ u = φ ⊗ₘ ψ` for relative cohomology cross products and cup-pullbacks), without
flatness or Künneth hypotheses; by contrast, generator preservation and reflection for local
cohomology cross products —
`span_singleton_complSingletonPairCross_eq_top_iff_of_linearEquiv_of_openPartialHomeomorph_of_isIso`
in `TauCeti.AlgebraicTopology.Cohomology.Local.Cross` — assume `T₁` ambient spaces and local
`OpenPartialHomeomorph` charts into finite-dimensional real normed spaces `Eᵢ` (with
`Module.finrank ℝ Eᵢ`, `Rᵢ, Mᵢ ≃ₗ[k] k`, and isomorphism pairings `u, μ`), whereas the Thom product
criterion `TauCeti.isThomClass_thomPairCup_iff_of_linearEquiv_of_isIso` in
`TauCeti.Topology.VectorBundle.Thom.Prod` applies to real vector bundles with rank-one coefficient
equivalences `Rᵢ, Mᵢ ≃ₗ[K] K` and isomorphism pairings `u, μ`.

Each cross-product declaration assumes `WalkingParallelPair` colimit preservation for `tensorLeft`
of the left homology group and `tensorRight` of the right cycles and `(prev q)`-chains (together
with the corresponding instances on ambient chains, target spaces/pairs, or target coefficients for
compatibility and naturality).

## Main definitions and results

* `TopCat.singularHomologyCrossRel`: the one-relative-factor cross product, with
  `TopCat.singularHomologyCrossRel_naturality`,
  `TopCat.singularHomologyCrossRel_coefficient_naturality`,
  `TopCat.singularHomologyCross_comp_singularHomologyπ`, and
  `TopCat.singularHomologyCrossRel_comp_singularHomologyδ`.
* `TopCat.singularHomologyCrossRelOfInclusion`: the one-relative-factor cross product for nested
  subspaces, with
  `TopCat.whiskerRight_singularHomologyπ_comp_singularHomologyCrossRelOfInclusion`,
  `TopCat.singularHomologyCrossRelOfInclusion_comp_singularHomologyδ`, and
  `TopCat.whiskerRight_singularHomologyδ_comp_singularHomologyCrossRelOfInclusion`.
* `TopCat.singularHomologyCrossPair`: the relative homology cross product of two pairs, with
  `TopCat.homologyπ_tensorHom_singularHomologyCrossPair`,
  `TopCat.singularHomologyπ_tensorHom_singularHomologyCrossPair`,
  `TopCat.singularHomologyCrossRel_comp_singularHomologyMap`,
  `TopCat.singularHomologyCrossPair_naturality`,
  `TopCat.singularHomologyCrossPair_coefficient_naturality`, and
  `TopCat.homologyCross_comp_homologyMap_shufflePair_comp_braiding`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.B.
* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology
  HomologicalComplex

universe w v u

namespace TopCat

section General

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

section CrossRel

variable (X Y : TopCat.{w}) (B : Set X) (R S : C) (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((TopPair.ofSubset B).singularChainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- **The relative cross product** `Hₚ(X, B; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y, fst⁻¹(B); R ⊗ S)` for
`p + q = n`: the cross product of the chain complexes `C(X, B; R)` and `C(Y; S)` followed by the
map induced by the relative shuffle map. -/
def singularHomologyCrossRel :
    (TopPair.ofSubset B).singularHomology R p ⊗ ((singularHomologyFunctor _ q).obj S).obj Y ⟶
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomology (R ⊗ S) n :=
  homologyCross ((TopPair.ofSubset B).singularChainComplex R) ((toSSet.obj Y).chainComplex S)
    p q n h ≫ homologyMap (shuffleRel X Y B R S) n

/-- The relative cross product is the cross product of the chain complexes followed by the map
induced by the relative shuffle map. -/
theorem singularHomologyCrossRel_def :
    singularHomologyCrossRel X Y B R S p q n h =
      homologyCross ((TopPair.ofSubset B).singularChainComplex R) ((toSSet.obj Y).chainComplex S)
        p q n h ≫ homologyMap (shuffleRel X Y B R S) n :=
  (rfl)

/-- **Naturality of the relative cross product** in maps of pairs `(X, B) ⟶ (X', B')` and in maps
`Y ⟶ Y'`: `f_* a × g_* b = (f × g)_* (a × b)`. -/
@[reassoc]
theorem singularHomologyCrossRel_naturality {X' Y' : TopCat.{w}} {B' : Set X'} (f : X ⟶ X')
    (hf : Set.MapsTo f B B') (g : Y ⟶ Y')
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B').singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y').chainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y').chainComplex S).X ((ComplexShape.down ℕ).prev q)))] :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) R p ⊗ₘ
        ((singularHomologyFunctor _ q).obj S).map g) ≫
          singularHomologyCrossRel X' Y' B' R S p q n h =
      singularHomologyCrossRel X Y B R S p q n h ≫ TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_fst f g hf)) (R ⊗ S) n :=
  -- The relative and absolute singular homology maps are by definition the maps induced on the
  -- homology of the singular chain complexes, so the algebraic naturality applies; as above, the
  -- composites are reassociated by hand.
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ homologyMap (shuffleRel X' Y' B' R S) n)
      (homologyCross_naturality (TopPair.singularChainComplexMap (TopPair.ofSubsetMap f hf) R)
        (SSet.chainComplexMap (toSSet.map g) S) p q n h)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((homologyMap_comp _ _ n).symm.trans
      ((congrArg (homologyMap · n) (shuffleRel_naturality X Y B R S f hf g)).trans
        (homologyMap_comp _ _ n)))).trans (Category.assoc _ _ _).symm

/-- **The relative cross product of an absolute class.** Mapping the cross product `a × b` of
`a ∈ Hₚ(X; R)` and `b ∈ H_q(Y; S)` to the relative homology of `(X × Y, fst⁻¹(B))` gives the
relative cross product of the image of `a` in `Hₚ(X, B; R)` with `b`. -/
@[reassoc]
theorem singularHomologyCross_comp_singularHomologyπ
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj X).chainComplex R).homology p))] :
    singularHomologyCross X Y R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomologyπ (R ⊗ S) n =
      ((TopPair.ofSubset B).singularHomologyπ R p ▷ ((singularHomologyFunctor _ q).obj S).obj Y) ≫
        singularHomologyCrossRel X Y B R S p q n h := by
  -- Naturality of the algebraic cross product along `π ⊗ 𝟙`, and the defining property of the
  -- relative shuffle map; the singular homology maps are by definition maps on homology.
  have hn := homologyCross_naturality (K := (toSSet.obj X).chainComplex R)
    ((TopPair.ofSubset B).singularChainComplexπ R) (𝟙 ((toSSet.obj Y).chainComplex S)) p q n h
  rw [homologyMap_id, tensorHom_id] at hn
  refine (congrArg (· ≫ _) (singularHomologyCross_def X Y R S p q n h)).trans ?_
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (homologyMap_comp _ _ n).symm).trans <|
    (congrArg (fun φ ↦ _ ≫ homologyMap φ n)
      (singularChainComplexπ_tensorHom_id_shuffleRel X Y B R S).symm).trans <|
    (congrArg (_ ≫ ·) (homologyMap_comp _ _ n)).trans <| (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ homologyMap (shuffleRel X Y B R S) n) hn.symm).trans (Category.assoc _ _ _)

/-- **The connecting morphism on a relative cross product.** The connecting morphism
`Hₙ(X × Y, fst⁻¹(B)) ⟶ Hₙ₋₁(fst⁻¹(B))` of the pair `(X, B) × Y` sends the relative cross product
`a × b` of `a ∈ Hₚ(X, B; R)` and `b ∈ H_q(Y; S)` to `δ a × b`, where `δ a ∈ Hₚ₋₁(B; R)` is the
connecting morphism of `(X, B)` and `δ a × b ∈ Hₙ₋₁(B × Y; R ⊗ S)` is carried to `fst⁻¹(B)` by
`B × Y ≅ fst⁻¹(B)`. There is no sign, since the pair is the first factor. -/
@[reassoc]
theorem singularHomologyCrossRel_comp_singularHomologyδ {p' n' : ℕ} (hp : p' + 1 = p)
    (h' : p' + q = n')
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj (TopPair.ofSubset B).snd).chainComplex R).homology p'))] :
    singularHomologyCrossRel X Y B R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomologyδ (R ⊗ S) n n' (by omega) =
      ((TopPair.ofSubset B).singularHomologyδ R p p' hp ▷
          ((singularHomologyFunctor _ q).obj S).obj Y) ≫
        singularHomologyCross (TopPair.ofSubset B).snd Y R S p' q n' h' ≫
          ((singularHomologyFunctor C n').obj (R ⊗ S)).map (prodPreimageFstIso X Y B).hom := by
  have hS := (TopPair.ofSubset B).shortExact_singularChainComplexShortComplex R
  have hSK := shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y B R S
  have hrel : (ComplexShape.down ℕ).Rel p p' := by simp [hp]
  -- the shuffle maps form a morphism of short exact sequences, so they commute with the
  -- connecting morphisms; on the tensored sequence the connecting morphism is computed by
  -- `HomologicalComplex.homologyCross_comp_δ_right`
  have hδ := HomologySequence.δ_naturality (shuffleShortComplexMap X Y B R S) hSK
    ((TopPair.ofSubset (fst X Y ⁻¹' B)).shortExact_singularChainComplexShortComplex (R ⊗ S)) n n'
    (by simp; omega)
  rw [shuffleShortComplexMap_τ₃, shuffleShortComplexMap_τ₁] at hδ
  -- the instances on the terms of the short exact sequence, which instance search does not
  -- identify with those on the singular chain complexes
  have : PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B).singularChainComplexShortComplex R).X₃.homology p)) :=
    ‹PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B).singularChainComplex R).homology p))›
  have : PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B).singularChainComplexShortComplex R).X₁.homology p')) :=
    ‹PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj (TopPair.ofSubset B).snd).chainComplex R).homology p'))›
  have hc := homologyCross_comp_δ_right ((toSSet.obj Y).chainComplex S) hS hSK hrel h h'
  have key : homologyMap (shuffleRel X Y B R S) n ≫
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomologyδ (R ⊗ S) n n' (by omega) =
        hSK.δ n n' (by simp; omega) ≫ homologyMap (shuffle (TopPair.ofSubset B).snd Y R S ≫
          SSet.chainComplexMap (toSSet.map (prodPreimageFstIso X Y B).hom) (R ⊗ S)) n' :=
    hδ.symm
  rw [singularHomologyCrossRel_def, singularHomologyCross_def]
  refine (Category.assoc _ _ _).trans ?_
  rw [key]
  -- the objects here are the singular complexes, which agree with the terms of the short exact
  -- sequences only up to unfolding, so `hc` and `homologyMap_comp` are applied as terms
  exact ((reassoc_of% hc) _).trans <| congrArg (_ ≫ ·) <|
    (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ n')).trans
      (Category.assoc _ _ _).symm

end CrossRel

/-- **Naturality of `singularHomologyCrossRel`** in both coefficient objects. -/
@[reassoc]
theorem singularHomologyCrossRel_coefficient_naturality (X Y : TopCat.{w}) (B : Set X)
    {R S R' S' : C} (φ : R ⟶ R') (ψ : S ⟶ S') (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B).singularChainComplex R').homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S').cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S').X ((ComplexShape.down ℕ).prev q)))] :
    ((TopPair.ofSubset B).singularHomologyCoefficientMap φ p ⊗ₘ
        ((singularHomologyFunctor _ q).map ψ).app Y) ≫
        singularHomologyCrossRel X Y B R' S' p q n h =
      singularHomologyCrossRel X Y B R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomologyCoefficientMap (φ ⊗ₘ ψ) n := by
  rw [singularHomologyCrossRel_def, singularHomologyCrossRel_def]
  exact (homologyCross_comp_homologyMap_naturality
    ((TopPair.ofSubset B).singularChainComplexCoefficientMap φ)
    (((SSet.chainComplexFunctor C).map ψ).app (toSSet.obj Y)) p q n h
    (shuffleRel X Y B R' S') (shuffleRel X Y B R S)
    ((TopPair.ofSubset (fst X Y ⁻¹' B)).singularChainComplexCoefficientMap (φ ⊗ₘ ψ))
    (shuffleRel_coefficient_naturality X Y B φ ψ)).trans (Category.assoc _ _ _).symm

section CrossPair

variable (X Y : TopCat.{w}) (R S : C) (A : Set X) (B : Set Y) (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((TopPair.ofSubset A).singularChainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- **The relative homology cross product of two pairs**
`Hₚ(X, A; R) ⊗ H_q(Y, B; S) ⟶ Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)` (`p + q = n`). -/
def singularHomologyCrossPair :
    (TopPair.ofSubset A).singularHomology R p ⊗ (TopPair.ofSubset B).singularHomology S q ⟶
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomology (R ⊗ S) n :=
  homologyCross ((TopPair.ofSubset A).singularChainComplex R)
      ((TopPair.ofSubset B).singularChainComplex S) p q n h ≫
    homologyMap (shufflePair X Y A B R S) n

/-- Definitional unfolding of `TopCat.singularHomologyCrossPair`. -/
lemma singularHomologyCrossPair_def :
    singularHomologyCrossPair X Y R S A B p q n h =
      homologyCross ((TopPair.ofSubset A).singularChainComplex R)
          ((TopPair.ofSubset B).singularChainComplex S) p q n h ≫
        homologyMap (shufflePair X Y A B R S) n :=
  (rfl)

/-- Cycle evaluation of `TopCat.singularHomologyCrossPair` in `(X × Y, A × Y ∪ X × B)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_tensorHom_singularHomologyCrossPair :
    (((TopPair.ofSubset A).singularChainComplex R).homologyπ p ⊗ₘ
        ((TopPair.ofSubset B).singularChainComplex S).homologyπ q) ≫
        singularHomologyCrossPair X Y R S A B p q n h =
      cyclesCross ((TopPair.ofSubset A).singularChainComplex R)
          ((TopPair.ofSubset B).singularChainComplex S) p q n h ≫
        cyclesMap (shufflePair X Y A B R S) n ≫
          ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularChainComplex
            (R ⊗ S)).homologyπ n :=
  (homologyπ_tensorHom_homologyCross_assoc _ _ p q n h _).trans
    (cyclesCross _ _ p q n h ≫= homologyπ_naturality (shufflePair X Y A B R S) n)

/-- **Compatibility with the absolute homology cross product** along `singularHomologyπ`. -/
@[reassoc (attr := simp)]
lemma singularHomologyπ_tensorHom_singularHomologyCrossPair
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((toSSet.obj X).chainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((toSSet.obj Y).chainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))] :
    ((TopPair.ofSubset A).singularHomologyπ R p ⊗ₘ (TopPair.ofSubset B).singularHomologyπ S q) ≫
        singularHomologyCrossPair X Y R S A B p q n h =
      singularHomologyCross X Y R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyπ (R ⊗ S) n := by
  rw [singularHomologyCrossPair_def]
  exact (homologyCross_comp_homologyMap_naturality
    (K := (toSSet.obj X).chainComplex R) (L := (toSSet.obj Y).chainComplex S)
    ((TopPair.ofSubset A).singularChainComplexπ R) ((TopPair.ofSubset B).singularChainComplexπ S)
    p q n h (shufflePair X Y A B R S) (shuffle X Y R S)
    ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularChainComplexπ (R ⊗ S))
    (singularChainComplexπ_tensorHom_singularChainComplexπ_shufflePair X Y A B R S)).trans
    ((Category.assoc _ _ _).symm.trans
      (eq_whisker (singularHomologyCross_def X Y R S p q n h).symm _))

end CrossPair

/-- **Naturality of `singularHomologyCrossPair`** in pair maps `(f, g)`. -/
@[reassoc]
lemma singularHomologyCrossPair_naturality
    {X Y X' Y' : TopCat.{w}} {A : Set X} {B : Set Y} {A' : Set X'} {B' : Set Y'}
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : Set.MapsTo f A A') (hg : Set.MapsTo g B B')
    (R S : C) (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset A).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset A').singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B').singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B').singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))] :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) R p ⊗ₘ
        TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) S q) ≫
        singularHomologyCrossPair X' Y' R S A' B' p q n h =
      singularHomologyCrossPair X Y R S A B p q n h ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_union f g hf hg)) (R ⊗ S) n := by
  rw [singularHomologyCrossPair_def, singularHomologyCrossPair_def]
  exact (homologyCross_comp_homologyMap_naturality
    (TopPair.singularChainComplexMap (TopPair.ofSubsetMap f hf) R)
    (TopPair.singularChainComplexMap (TopPair.ofSubsetMap g hg) S) p q n h
    (shufflePair X' Y' A' B' R S) (shufflePair X Y A B R S)
    (TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_union f g hf hg)) (R ⊗ S))
    (shufflePair_naturality X Y A B R S f hf g hg)).trans (Category.assoc _ _ _).symm

/-- **Naturality of `singularHomologyCrossPair`** in both coefficient objects. -/
@[reassoc]
lemma singularHomologyCrossPair_coefficient_naturality
    (X Y : TopCat.{w}) (A : Set X) (B : Set Y) {R S R' S' : C} (φ : R ⟶ R') (ψ : S ⟶ S')
    (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset A).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset A).singularChainComplex R').homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S').cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S').X ((ComplexShape.down ℕ).prev q)))] :
    ((TopPair.ofSubset A).singularHomologyCoefficientMap φ p ⊗ₘ
        (TopPair.ofSubset B).singularHomologyCoefficientMap ψ q) ≫
        singularHomologyCrossPair X Y R' S' A B p q n h =
      singularHomologyCrossPair X Y R S A B p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap
          (φ ⊗ₘ ψ) n := by
  rw [singularHomologyCrossPair_def, singularHomologyCrossPair_def]
  exact (homologyCross_comp_homologyMap_naturality
    ((TopPair.ofSubset A).singularChainComplexCoefficientMap φ)
    ((TopPair.ofSubset B).singularChainComplexCoefficientMap ψ)
    p q n h (shufflePair X Y A B R' S') (shufflePair X Y A B R S)
      ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularChainComplexCoefficientMap
        (φ ⊗ₘ ψ))
      (shufflePair_coefficient_naturality X Y A B φ ψ)).trans (Category.assoc _ _ _).symm

/-- **The relative cross product restricts to the product of pairs.** The image of
`a × b ∈ Hₙ(X × Y, A × Y; R ⊗ S)` in `Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)` is the cross product of `a`
with the image of `b` in `H_q(Y, B; S)`, through the shuffle map of the product of pairs. -/
theorem singularHomologyCrossRel_comp_singularHomologyMap
    (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (R S : C) (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset A).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset B).singularChainComplex S).X
        ((ComplexShape.down ℕ).prev q)))] :
    singularHomologyCrossRel X Y A R S p q n h ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) fun _ hz ↦ Or.inl hz :
        TopPair.ofSubset (fst X Y ⁻¹' A) ⟶ TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B))
        (R ⊗ S) n =
      (𝟙 _ ⊗ₘ (TopPair.ofSubset B).singularHomologyπ S q) ≫
        singularHomologyCrossPair X Y R S A B p q n h := by
  have hcross : (𝟙 _ ⊗ₘ (TopPair.ofSubset B).singularHomologyπ S q) ≫
      homologyCross ((TopPair.ofSubset A).singularChainComplex R)
        ((TopPair.ofSubset B).singularChainComplex S) p q n h =
      homologyCross ((TopPair.ofSubset A).singularChainComplex R) ((toSSet.obj Y).chainComplex S)
        p q n h ≫
        homologyMap (𝟙 _ ⊗ₘ (TopPair.ofSubset B).singularChainComplexπ S) n := by
    have hn := homologyCross_naturality (L := (toSSet.obj Y).chainComplex S)
      (𝟙 ((TopPair.ofSubset A).singularChainComplex R))
      ((TopPair.ofSubset B).singularChainComplexπ S) p q n h
    rw [homologyMap_id] at hn
    -- `singularHomologyπ` is the map induced by `singularChainComplexπ`, and
    -- `HomologicalComplex.tensorHom` is the tensor product `⊗ₘ` of chain maps.
    exact hn
  rw [singularHomologyCrossRel_def, singularHomologyCrossPair_def]
  -- Relative singular homology and its maps are by definition the homology of the singular
  -- chain complexes and the maps induced by chain maps.
  change (homologyCross _ _ p q n h ≫ homologyMap (shuffleRel X Y A R S) n) ≫
      homologyMap (TopPair.singularChainComplexMap _ _) n = _
  rw [Category.assoc, ← homologyMap_comp, ← id_tensorHom_singularChainComplexπ_shufflePair,
    reassoc_of% hcross]
  -- The two sides differ only in the bracketing of `homologyMap ((𝟙 ⊗ π) ≫ shufflePair)`, which
  -- `rw` cannot reach in the target produced by `change`.
  exact (_ ≫= homologyMap_comp _ _ n).trans (Category.assoc _ _ _).symm

/-- **Graded commutativity of the cross product of pairs**: the maps induced by the coefficient
braiding `R ⊗ S ⟶ S ⊗ R` and the swap `X × Y ⟶ Y × X` send the cross product `a × b` of
`a ∈ Hₚ(X, A; R)` and `b ∈ H_q(Y, B; S)`, taken through the shuffle map of the product of pairs, to
`(-1)^(p * q) b × a`. -/
@[reassoc]
theorem homologyCross_comp_homologyMap_shufflePair_comp_braiding [BraidedCategory C]
    (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (R S : C) (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset A).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset B).singularChainComplex S).X
        ((ComplexShape.down ℕ).prev q)))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B).singularChainComplex S).homology q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset A).singularChainComplex R).cycles p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset A).singularChainComplex R).X
        ((ComplexShape.down ℕ).prev p)))] :
    singularHomologyCrossPair X Y R S A B p q n h ≫
      homologyMap (((SSetPair.chainComplexFunctor C).map (β_ R S).hom).app
          (TopPair.toSSetPair.obj (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)))) n ≫
      TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (β_ X Y).hom (mapsTo_braiding_hom_preimage_union X Y A B))
          (S ⊗ R) n =
      ((-1 : ℤ) ^ (p * q)) • ((β_ _ _).hom ≫
        singularHomologyCrossPair Y X S R B A q p n (by omega)) := by
  rw [singularHomologyCrossPair_def, singularHomologyCrossPair_def, Category.assoc]
  have key := (homologyCross _ _ p q n h ≫=
      congrArg (homologyMap · n) (tensorBraiding_hom_comp_shufflePair X Y A B R S)).symm.trans <|
    (homologyCross _ _ p q n h ≫= homologyMap_comp _ _ n).trans <|
      ChainComplex.homologyCross_comp_homologyMap_tensorBraiding_hom_assoc _ _ p q n h _
  simp only [homologyMap_comp, Preadditive.zsmul_comp, Category.assoc] at key
  exact key

end General

/-! ### The relative cross product for nested subspaces

For nested subsets `s ⊆ t` of a space `Y` and subsets `s' ⊆ t'` of `Y × F` with the same points
as `s × F` and `t × F`, the relative cross product of the pair `(t, s)` with `F` lands in the
relative homology of `(t', s')`. -/

section OfInclusion

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {k : Type w} [CommRing k] {Y F : TopCat.{w}} {s t r : Set Y} {s' t' r' : Set ↑(Y ⊗ F)}
  (R S : ModuleCat.{w} k)

/-- **The relative cross product for nested subspaces** `Hₐ(t, s; R) ⊗ H_b(F; S) ⟶
Hₙ(t', s'; R ⊗ S)`: the relative cross product `TopCat.singularHomologyCrossRel` of the pair
`(t, s)` with `F`, transported along the identifications of `(t, s)` with the pair of `t` and the
preimage of `s` (`TopPair.ofSubsetPreimageValIso`), and of the product pair with `(t', s')`
(`TopCat.prodSubspacePairIso`). -/
def singularHomologyCrossRelOfInclusion (hst : s ⊆ t) (hst' : s' ⊆ t')
    (hs : ∀ x, x ∈ s' ↔ fst Y F x ∈ s) (ht : ∀ x, x ∈ t' ↔ fst Y F x ∈ t) (a b n : ℕ)
    (h : a + b = n) :
    (TopPair.ofInclusion hst).singularHomology R a ⊗ ((singularHomologyFunctor _ b).obj S).obj F ⟶
      (TopPair.ofInclusion hst').singularHomology (R ⊗ S) n :=
  (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hst).inv _ a ▷ _) ≫
    singularHomologyCrossRel (TopCat.of t) F (Subtype.val ⁻¹' s) R S a b n h ≫
    TopPair.singularHomologyMap (prodSubspacePairIso hst' hs ht).hom _ n

/-- The relative cross product for nested subspaces is the relative cross product
`TopCat.singularHomologyCrossRel` of `(t, s)` with `F`, transported along the identifications of
the pairs. -/
theorem singularHomologyCrossRelOfInclusion_def (hst : s ⊆ t) (hst' : s' ⊆ t')
    (hs : ∀ x, x ∈ s' ↔ fst Y F x ∈ s) (ht : ∀ x, x ∈ t' ↔ fst Y F x ∈ t) (a b n : ℕ)
    (h : a + b = n) :
    singularHomologyCrossRelOfInclusion R S hst hst' hs ht a b n h =
      (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hst).inv _ a ▷ _) ≫
        singularHomologyCrossRel (TopCat.of t) F (Subtype.val ⁻¹' s) R S a b n h ≫
        TopPair.singularHomologyMap (prodSubspacePairIso hst' hs ht).hom _ n :=
  (rfl)

/-- **The relative cross product for nested subspaces of an absolute class.** The relative cross
product of the image in `Hₐ(t, s; R)` of a class of `Hₐ(t; R)` is the image in relative homology
of the absolute cross product, carried to `t'` by `TopCat.prodSubspaceMap`. -/
@[reassoc]
theorem whiskerRight_singularHomologyπ_comp_singularHomologyCrossRelOfInclusion (hst : s ⊆ t)
    (hst' : s' ⊆ t') (hs : ∀ x, x ∈ s' ↔ fst Y F x ∈ s) (ht : ∀ x, x ∈ t' ↔ fst Y F x ∈ t)
    (a b n : ℕ) (h : a + b = n) :
    ((TopPair.ofInclusion hst).singularHomologyπ R a ▷
        ((singularHomologyFunctor _ b).obj S).obj F) ≫
      singularHomologyCrossRelOfInclusion R S hst hst' hs ht a b n h =
    singularHomologyCross (TopCat.of t) F R S a b n h ≫
      ((singularHomologyFunctor _ n).obj _).map (prodSubspaceMap F ht) ≫
        (TopPair.ofInclusion hst').singularHomologyπ _ n := by
  have h₁ : (TopPair.ofInclusion hst).singularHomologyπ R a ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hst).inv _ a =
        (TopPair.ofSubset (X := TopCat.of t) (Subtype.val ⁻¹' s)).singularHomologyπ _ a := by
    exact (HomologicalComplex.homologyMap_comp _ _ a).symm.trans
      (congrArg (HomologicalComplex.homologyMap · a)
        (TopPair.singularChainComplexπ_comp_singularChainComplexMap_of_fst_eq_id _
          (TopPair.ofSubsetPreimageValIso hst).inv TopPair.ofSubsetPreimageValIso_inv_fst))
  have h₂ := singularHomologyCross_comp_singularHomologyπ (TopCat.of t) F (Subtype.val ⁻¹' s) R S
    a b n h
  have h₃ := TopPair.singularHomologyπ_naturality (prodSubspacePairIso hst' hs ht).hom (R ⊗ S) n
  rw [prodSubspacePairIso_hom_fst] at h₃
  unfold singularHomologyCrossRelOfInclusion
  rw [← comp_whiskerRight_assoc, h₁]
  exact ((reassoc_of% h₂) _).symm.trans (congrArg (_ ≫ ·) h₃.symm)

/-- **The connecting map of a pair on a relative cross product for nested subspaces.** The
connecting map of the pair `(r', t')` sends the relative cross product `a × b` to the absolute
cross product `∂a × b`, carried to `t'` by `TopCat.prodSubspaceMap`. -/
@[reassoc]
theorem singularHomologyCrossRelOfInclusion_comp_singularHomologyδ (htr : t ⊆ r)
    (htr' : t' ⊆ r') (ht : ∀ x, x ∈ t' ↔ fst Y F x ∈ t) (hr : ∀ x, x ∈ r' ↔ fst Y F x ∈ r)
    (a b n : ℕ) (h : a + b = n) :
    singularHomologyCrossRelOfInclusion R S htr htr' ht hr (a + 1) b (n + 1) (by omega) ≫
        (TopPair.ofInclusion htr').singularHomologyδ (R ⊗ S) (n + 1) n =
      ((TopPair.ofInclusion htr).singularHomologyδ R (a + 1) a ▷
          ((singularHomologyFunctor _ b).obj S).obj F) ≫
        singularHomologyCross (TopCat.of t) F R S a b n h ≫
        ((singularHomologyFunctor _ n).obj _).map (prodSubspaceMap F ht) := by
  have h₁ := TopPair.singularHomologyδ_naturality (R ⊗ S) (prodSubspacePairIso htr' ht hr).hom
    (n + 1) n
  have h₂ := singularHomologyCrossRel_comp_singularHomologyδ (TopCat.of r) F
    (Subtype.val ⁻¹' t) R S (a + 1) b (n + 1) (by omega) (p' := a) rfl h
  have h₃ := TopPair.singularHomologyδ_naturality R (TopPair.ofSubsetPreimageValIso htr).inv
    (a + 1) a
  have h₄ := singularHomologyCross_naturality
    (TopPair.Hom.snd (TopPair.ofSubsetPreimageValIso htr).inv) (𝟙 F) R S a b n h
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at h₄
  -- The composite of `t × F ⟶ t₀ × F ⟶ fst⁻¹(t₀) ⟶ t'`, where `t₀` is the preimage of `t` in
  -- `r`, is the map `(x, y) ↦ (x, y)`.
  have h₅ : (TopPair.Hom.snd (TopPair.ofSubsetPreimageValIso htr).inv ▷ F) ≫
      (prodPreimageFstIso (TopCat.of r) F (Subtype.val ⁻¹' t)).hom ≫
        TopPair.Hom.snd (prodSubspacePairIso htr' ht hr).hom = prodSubspaceMap F ht := by
    ext x
    have hP : ((prodPreimageFstIso (TopCat.of r) F (Subtype.val ⁻¹' t)).hom
        ((TopPair.Hom.snd (TopPair.ofSubsetPreimageValIso htr).inv ▷ F) x)).val =
          ((TopPair.Hom.snd (TopPair.ofSubsetPreimageValIso htr).inv x.1).val, x.2) :=
      ConcreteCategory.congr_hom (prodPreimageFstIso_hom_comp_map (TopCat.of r) F
        (Subtype.val ⁻¹' t)) _
    have hi := TopPair.ofSubsetPreimageValIso_inv_snd_apply (hst := htr) x.1
    refine Subtype.ext (((prodSubspacePairIso_hom_snd_apply htr' ht hr _).trans ?_).trans
      (prodSubspaceMap_apply ht x).symm)
    exact Prod.ext ((congrArg (fun z ↦ (fst (TopCat.of r) F z).val) hP).trans
      (congrArg Subtype.val hi)) (congrArg (snd (TopCat.of r) F) hP)
  -- The connecting maps are moved from the pair `(r', t')` to the product pair (`h₁`), across the
  -- relative cross product (`h₂`), and to the pair `(r, t)` (`h₃`); the cross product is then
  -- natural in the subspace (`h₄`). The composites mix the two descriptions of absolute homology,
  -- as the homology of a subobject of a pair and as singular homology, which agree only up to
  -- unfolding, so they are assembled as terms.
  unfold singularHomologyCrossRelOfInclusion
  simp only [Category.assoc]
  refine (congrArg (_ ≫ _ ≫ ·) h₁.symm).trans ?_
  refine (congrArg (_ ≫ ·) (((reassoc_of% h₂) _).trans (Category.assoc _ _ _))).trans ?_
  refine (comp_whiskerRight_assoc (C := ModuleCat.{w} k) _ _ _ _).symm.trans ?_
  refine (congrArg (fun f ↦ MonoidalCategory.whiskerRight (C := ModuleCat.{w} k) f _ ≫ _)
    h₃.symm).trans ?_
  refine (comp_whiskerRight_assoc (C := ModuleCat.{w} k) _ _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    ((reassoc_of% h₄) _))).trans ?_
  refine congrArg (_ ≫ _ ≫ ·) ?_
  exact (congrArg (_ ≫ ·) (((singularHomologyFunctor _ n).obj (R ⊗ S)).map_comp _ _).symm).trans
    ((((singularHomologyFunctor _ n).obj _).map_comp _ _).symm.trans (congrArg _ h₅))

/-- **The relative cross product for nested subspaces commutes with the connecting maps of
triples.** For nested subsets `s ⊆ t ⊆ r` and the corresponding subsets `s' ⊆ t' ⊆ r'` of `Y × F`,
the connecting map `H_{n+1}(r', t') ⟶ Hₙ(t', s')` of the triple sends `a × b` to `∂a × b`, where
`∂` is the connecting map of the triple `(r, t, s)`. -/
theorem whiskerRight_singularHomologyδ_comp_singularHomologyCrossRelOfInclusion (hst : s ⊆ t)
    (htr : t ⊆ r) (hst' : s' ⊆ t') (htr' : t' ⊆ r') (hs : ∀ x, x ∈ s' ↔ fst Y F x ∈ s)
    (ht : ∀ x, x ∈ t' ↔ fst Y F x ∈ t) (hr : ∀ x, x ∈ r' ↔ fst Y F x ∈ r) (a b n : ℕ)
    (h : a + b = n) :
    ((TauCeti.TopTriple.ofInclusions hst htr).singularHomologyδ R (a + 1) a ▷
        ((singularHomologyFunctor _ b).obj S).obj F) ≫
      singularHomologyCrossRelOfInclusion R S hst hst' hs ht a b n h =
    singularHomologyCrossRelOfInclusion R S htr htr' ht hr (a + 1) b (n + 1) (by omega) ≫
      (TauCeti.TopTriple.ofInclusions hst' htr').singularHomologyδ _ (n + 1) n := by
  rw [TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ _ _ (a + 1) a,
    TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ _ _ (n + 1) n]
  -- The homology of `t` is the source of `π` as the subspace of the inner pair and the target of
  -- `δ` as the subspace of the outer pair; these agree only up to unfolding, so
  -- `rw [comp_whiskerRight_assoc]` gives an ill-typed motive and the steps are composed as terms.
  refine (comp_whiskerRight_assoc (C := ModuleCat.{w} k) _ _ _ _).trans ?_
  refine (congrArg (_ ≫ ·)
    (whiskerRight_singularHomologyπ_comp_singularHomologyCrossRelOfInclusion R S hst hst' hs ht
      a b n h)).trans ?_
  refine Eq.symm (((reassoc_of% (singularHomologyCrossRelOfInclusion_comp_singularHomologyδ R S
    htr htr' ht hr a b n h)) _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end OfInclusion

end TopCat
