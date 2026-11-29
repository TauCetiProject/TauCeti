/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Singular.CrossProduct.Relative
public import TauCeti.AlgebraicTopology.Singular.EilenbergZilber.Relative

/-!
# Relative cross products in singular cohomology and their Kronecker pairings

For open `A ⊆ X` and `B ⊆ Y`, the **relative cohomology cross product**
`TauCeti.singularRelativeCross` from
`Hᵖ(X, A; R, M) × H^q(Y, B; S, N)` to `Hⁿ(X × Y, A × Y ∪ X × B; R ⊗ S, L)`
(`p + q = n`) is the relative cup product (`TopCat.singularRelativeCup`) of the pullbacks along the
two projections, where `A × Y` and `X × B` are the preimages of `A` and `B`. It specializes
`TopCat.singularRelativeCupPullback`, is natural in both pairs and chain coefficients, maps to
`TauCeti.singularCross` in absolute cohomology, and is characterized on small chains by the cup
product along `TopCat.relativeAlexanderWhitneySmallChains`.

Under `TopPair.singularKronecker`, `TauCeti.singularRelativeCross` and
`TopCat.singularHomologyCrossPair` are dual with no sign (`⟨a × b, x × y⟩ = μ (⟨a, x⟩ ⊗ ⟨b, y⟩)` in
matching bidegrees, `0` when `p ≠ p'`). When `Z = fst⁻¹(A) ∪ snd⁻¹(B)` and `v : R' ⊗ S' ⟶ T`,
`u : T ⟶ R ⊗ S` satisfy `v ≫ u = φ ⊗ₘ ψ` (`φ : R' ⟶ R`, `ψ : S' ⟶ S`), pushing
`TopCat.singularHomologyCrossPair` forward along `v` and the identity-induced map to `(X × Y, Z)`
and pairing with `TopCat.singularRelativeCupPullback` along `u` precomposes the factor evaluations
with the homology coefficient maps induced by `φ` and `ψ` (and gives `0` when `p ≠ p'`).

The Kronecker multiplicativity formulas require only minimal hypotheses: `w`-indexed discrete and
`WalkingParallelPair` colimit preservation for `tensorLeft` of `Hₚ(X, A; R)` (or `R'`) and
`tensorRight` of `Z_q(Y, B; S)` and `C_{q+1}(Y, B; S)` (or `S'`), open subsets `A ⊆ X` and
`B ⊆ Y`, and `v ≫ u = φ ⊗ₘ ψ`, over arbitrary commutative rings without flatness or Künneth
hypotheses. By contrast, generator preservation and reflection for local cohomology cross products —
`span_singleton_complSingletonPairCross_eq_top_iff_of_linearEquiv_of_openPartialHomeomorph_of_isIso`
in `TauCeti.AlgebraicTopology.Cohomology.Local.Cross` — assume `T₁` ambient spaces and local
`OpenPartialHomeomorph` charts into finite-dimensional real normed spaces `Eᵢ` (with
`Module.finrank ℝ Eᵢ`, `Rᵢ, Mᵢ ≃ₗ[k] k`, and isomorphism pairings `u, μ`), whereas the Thom product
criterion `TauCeti.isThomClass_thomPairCup_iff_of_linearEquiv_of_isIso` in
`TauCeti.Topology.VectorBundle.Thom.Prod` applies to real vector bundles with rank-one coefficient
equivalences `Rᵢ, Mᵢ ≃ₗ[K] K` and isomorphism pairings `u, μ`.

## Main definitions and results

* `TauCeti.singularRelativeCross`: the relative cohomology cross product, with unfolding
  `TauCeti.singularRelativeCross_apply`,
  `TauCeti.singularRelativeCross_eq_singularRelativeCupPullback`,
  `TauCeti.singularCohomologyπ_singularRelativeCross`, `TauCeti.singularRelativeCross_naturality`,
  small-chain characterization `TauCeti.homologyMap_cochainComplexMap_singularRelativeCross`, and
  chain-coefficient naturality
  `TauCeti.singularCohomologyChainCoefficientMap_singularRelativeCross`.
* `TopCat.singularHomologyCrossPair_comp_singularKronecker_singularRelativeCross` and
  `TopCat.singularHomologyCrossPair_comp_singularKronecker_singularRelativeCross_of_ne`:
  Kronecker multiplicativity `⟨a × b, x × y⟩ = μ (⟨a, x⟩ ⊗ ⟨b, y⟩)` in matching bidegrees and
  off-diagonal vanishing (`p ≠ p'`) for relative cross products.
* `TopCat.singularHomologyCrossPair_comp_singularKronecker_singularRelativeCupPullback` and
  `TopCat.singularHomologyCrossPair_comp_singularKronecker_singularRelativeCupPullback_of_ne`:
  diagonal and off-diagonal Kronecker pairings for `TopCat.singularRelativeCupPullback` along `fst`
  and `snd` when `v ≫ u = φ ⊗ₘ ψ`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §§3.2, 3.B.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex

universe w v u

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

namespace TauCeti

/-! ### The relative cross product in singular cohomology -/

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S M N L : C}
  (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- **The relative cross product** `Hᵖ(X, A; R, M) × H^q(Y, B; S, N) ⟶
Hⁿ(X × Y, A × Y ∪ X × B; R ⊗ S, L)` for open subsets `A ⊆ X` and `B ⊆ Y`, and `p + q = n`: the
relative cup product (`TopCat.singularRelativeCup`) of the pullbacks of the two classes along the
projections `(X × Y, A × Y) ⟶ (X, A)` and `(X × Y, X × B) ⟶ (Y, B)`. Here `A × Y` and `X × B` are
the preimages of `A` and `B` under the projections, which are open, so the relative cup product
applies. It maps to the absolute cross product `TauCeti.singularCross`
(`TauCeti.singularCohomologyπ_singularRelativeCross`). -/
def singularRelativeCross (X Y : TopCat.{w}) {A : Set X} {B : Set Y} (hA : IsOpen A)
    (hB : IsOpen B) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset A).singularCohomology R k M p →ₗ[k]
      (TopPair.ofSubset B).singularCohomology S k N q →ₗ[k]
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularCohomology (R ⊗ S) k L n :=
  (TopCat.singularRelativeCup k (𝟙 (R ⊗ S)) μ (fst X Y ⁻¹' A) (snd X Y ⁻¹' B)
    (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union hA)
    (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union hB) p q n h).compl₁₂
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ _)) p).hom
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (snd X Y) (Set.mapsTo_preimage _ _)) q).hom

/-- The relative cross product is the relative cup product of the pullbacks along the two
projections. -/
lemma singularRelativeCross_apply (X Y : TopCat.{w}) {A : Set X} {B : Set Y} (hA : IsOpen A)
    (hB : IsOpen B) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q) :
    singularRelativeCross k X Y hA hB μ p q n h a b =
      TopCat.singularRelativeCup k (𝟙 (R ⊗ S)) μ (fst X Y ⁻¹' A) (snd X Y ⁻¹' B)
        (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union hA)
        (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union hB) p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ _))
          p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (snd X Y) (Set.mapsTo_preimage _ _))
          q b) :=
  (rfl)

/-- The relative cross product is the relative cup product of the classes pulled back along the
two projections (`TopCat.singularRelativeCupPullback`), on the union of the preimages of `A` and
`B`. -/
lemma singularRelativeCross_eq_singularRelativeCupPullback (X Y : TopCat.{w}) {A : Set X}
    {B : Set Y} (hA : IsOpen A) (hB : IsOpen B) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n) :
    singularRelativeCross k X Y hA hB μ p q n h =
      TopCat.singularRelativeCupPullback k (𝟙 (R ⊗ S)) μ (fst X Y) (snd X Y) hA hB subset_rfl p q
        n h := by
  refine LinearMap.ext₂ fun a b ↦ ?_
  rw [TopCat.singularRelativeCupPullback_apply, TopPair.ofSubsetMap_id,
    TopPair.singularCohomologyMap_id]
  rfl

/-- **Compatibility with the absolute cross product**: the image in `Hⁿ(X × Y)` of the relative
cross product of `a ∈ Hᵖ(X, A)` and `b ∈ H^q(Y, B)` is the cross product of the images of `a` in
`Hᵖ(X)` and of `b` in `H^q(Y)`. -/
@[simp]
lemma singularCohomologyπ_singularRelativeCross (X Y : TopCat.{w}) {A : Set X} {B : Set Y}
    (hA : IsOpen A) (hB : IsOpen B) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q) :
    (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularCohomologyπ (R ⊗ S) k L n
        (singularRelativeCross k X Y hA hB μ p q n h a b) =
      singularCross k X Y μ p q n h ((TopPair.ofSubset A).singularCohomologyπ R k M p a)
        ((TopPair.ofSubset B).singularCohomologyπ S k N q b) := by
  rw [singularRelativeCross_eq_singularRelativeCupPullback,
    TopCat.singularCohomologyπ_singularRelativeCupPullback]
  exact (singularCross_eq_singularCup k X Y μ p q n h _ _).symm

/-- **Naturality of the relative cross product** in maps `f : X ⟶ X'` carrying `A` into `A'` and
`g : Y ⟶ Y'` carrying `B` into `B'`. -/
lemma singularRelativeCross_naturality {X Y X' Y' : TopCat.{w}} {A : Set X} {B : Set Y}
    {A' : Set X'} {B' : Set Y'} (hA : IsOpen A) (hB : IsOpen B) (hA' : IsOpen A')
    (hB' : IsOpen B') (f : X ⟶ X') (g : Y ⟶ Y') (hf : Set.MapsTo f A A') (hg : Set.MapsTo g B B')
    (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A').singularCohomology R k M p)
    (b : (TopPair.ofSubset B').singularCohomology S k N q) :
    singularRelativeCross k X Y hA hB μ p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hf) p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hg) q b) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (f ⊗ₘ g)
          (TopCat.mapsTo_tensorHom_preimage_union f g hf hg)) n
        (singularRelativeCross k X' Y' hA' hB' μ p q n h a b) := by
  rw [singularRelativeCross_eq_singularRelativeCupPullback,
    singularRelativeCross_eq_singularRelativeCupPullback]
  exact TopCat.singularRelativeCupPullback_naturality k (𝟙 (R ⊗ S)) μ (f ⊗ₘ g) f g
    (tensorHom_fst f g).symm (tensorHom_snd f g).symm hA hB hA' hB'
    (TopCat.mapsTo_tensorHom_preimage_union f g hf hg) subset_rfl subset_rfl p q n h a b

section Cross

open AlgebraicTopology

/-- **Characterization of the relative cohomology cross product on small chains**: under the
small-chain isomorphism for `fst⁻¹(A)` and `snd⁻¹(B)`, `TauCeti.singularRelativeCross` is the
cohomological cup product along `TopCat.relativeAlexanderWhitneySmallChains`. -/
@[simp]
lemma homologyMap_cochainComplexMap_singularRelativeCross
    (X Y : TopCat.{w}) {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q) :
    homologyMap (SSetPair.cochainComplexMap (R := R ⊗ S) (k := k) (M := L)
        (TopCat.smallSingularSubcomplexPairToUnion (fst X Y ⁻¹' A) (snd X Y ⁻¹' B))) n
        (singularRelativeCross k X Y hA hB μ p q n h a b) =
      ChainComplex.cup k (TopCat.relativeAlexanderWhitneySmallChains X Y A B R S)
        μ p q n h a b := by
  rw [singularRelativeCross_apply, TopCat.homologyMap_cochainComplexMap_singularRelativeCup]
  have hid : (ChainComplex.linearYonedaFunctor k L).map
      (𝟙 (((X ⊗ Y).smallSingularSubcomplex
        ![fst X Y ⁻¹' A, snd X Y ⁻¹' B]).pair.chainComplex (R ⊗ S))).op = 𝟙 _ :=
    (congrArg _ op_id).trans ((ChainComplex.linearYonedaFunctor k L).map_id _)
  exact (ChainComplex.cup_naturality (k := k)
    (TopCat.relativeAlexanderWhitneySmallChains X Y A B R S) μ
    (TopCat.relativeAlexanderWhitneyDiagonal (fst X Y ⁻¹' A) (snd X Y ⁻¹' B) (𝟙 (R ⊗ S))) (𝟙 _)
    (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ _)) R)
    (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (snd X Y) (Set.mapsTo_preimage _ _)) S)
    ((Category.id_comp _).trans (TopCat.relativeAlexanderWhitneySmallChains_def X Y A B R S))
    p q n h a b).trans (ConcreteCategory.congr_hom
      ((congrArg (homologyMap · n) hid).trans (homologyMap_id _ n)) _)

/-- **Naturality of the relative cross product in chain coefficients**: changing chain coefficients
along `φ ⊗ₘ ψ` pulls back each factor along `φ` and `ψ`. -/
lemma singularCohomologyChainCoefficientMap_singularRelativeCross
    (X Y : TopCat.{w}) {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    {R' S' : C} (φ : R' ⟶ R) (ψ : S' ⟶ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q) :
    (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularCohomologyChainCoefficientMap
        k L (φ ⊗ₘ ψ) n (singularRelativeCross k X Y hA hB μ p q n h a b) =
      singularRelativeCross k X Y hA hB μ p q n h
        ((TopPair.ofSubset A).singularCohomologyChainCoefficientMap k M φ p a)
        ((TopPair.ofSubset B).singularCohomologyChainCoefficientMap k N ψ q b) := by
  have := TopCat.isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion
    (R' ⊗ S') k L (fst X Y ⁻¹' A) (snd X Y ⁻¹' B)
    (TopCat.isOpen_subtypeVal_preimage_preimage_fst_union hA)
    (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union hB) n
  apply (ModuleCat.mono_iff_injective (homologyMap (SSetPair.cochainComplexMap (R := R' ⊗ S')
    (k := k) (M := L)
    (TopCat.smallSingularSubcomplexPairToUnion (fst X Y ⁻¹' A) (snd X Y ⁻¹' B))) n)).1
    inferInstance
  have hnat :
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularCohomologyChainCoefficientMap
          k L (φ ⊗ₘ ψ) n ≫
        homologyMap (SSetPair.cochainComplexMap (R := R' ⊗ S') (k := k) (M := L)
          (TopCat.smallSingularSubcomplexPairToUnion (fst X Y ⁻¹' A) (snd X Y ⁻¹' B))) n =
      homologyMap (SSetPair.cochainComplexMap (R := R ⊗ S) (k := k) (M := L)
          (TopCat.smallSingularSubcomplexPairToUnion (fst X Y ⁻¹' A) (snd X Y ⁻¹' B))) n ≫
        homologyMap ((ChainComplex.linearYonedaFunctor k L).map
          (((SSetPair.chainComplexFunctor C).map (φ ⊗ₘ ψ)).app
            ((X ⊗ Y).smallSingularSubcomplex
              ![fst X Y ⁻¹' A, snd X Y ⁻¹' B]).pair).op) n := by
    have h := congrArg (fun f ↦ (ChainComplex.linearYonedaFunctor k L).map f.op)
      (((SSetPair.chainComplexFunctor C).map (φ ⊗ₘ ψ)).naturality
        (TopCat.smallSingularSubcomplexPairToUnion (fst X Y ⁻¹' A) (snd X Y ⁻¹' B)))
    simp only [op_comp, Functor.map_comp] at h
    exact (homologyMap_comp _ _ _).symm.trans
      ((congrArg (homologyMap · n) h).trans (homologyMap_comp _ _ _))
  rw [← ConcreteCategory.comp_apply, hnat]
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  rw [homologyMap_cochainComplexMap_singularRelativeCross,
    homologyMap_cochainComplexMap_singularRelativeCross]
  exact (ChainComplex.cup_naturality (k := k)
    (TopCat.relativeAlexanderWhitneySmallChains X Y A B R S) μ
    (TopCat.relativeAlexanderWhitneySmallChains X Y A B R' S')
    (((SSetPair.chainComplexFunctor C).map (φ ⊗ₘ ψ)).app
      ((X ⊗ Y).smallSingularSubcomplex ![fst X Y ⁻¹' A, snd X Y ⁻¹' B]).pair)
    (((SSetPair.chainComplexFunctor C).map φ).app (TopPair.toSSetPair.obj (TopPair.ofSubset A)))
    (((SSetPair.chainComplexFunctor C).map ψ).app (TopPair.toSSetPair.obj (TopPair.ofSubset B)))
    (TopCat.relativeAlexanderWhitneySmallChains_coefficient_naturality X Y A B φ ψ)
    p q n h a b).symm

end Cross

end TauCeti

namespace TopCat

/-! ### Kronecker pairings of relative cross products and pulled-back cup products -/

open AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C] {R' S' R S T M N L : C}

private lemma homologyMap_comp_singularKronecker_singularRelativeCupPullback
    (X Y : TopCat.{w}) {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    {Z : Set ↥(X ⊗ Y)} (hZ : Z ⊆ fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)
    (hZ' : fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B ⊆ Z)
    {φ : R' ⟶ R} {ψ : S' ⟶ S} {v : R' ⊗ S' ⟶ T} {u : T ⟶ R ⊗ S} (hu : v ≫ u = φ ⊗ₘ ψ)
    (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q) :
    (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap v n ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (B := fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)
        (B' := Z) (𝟙 (X ⊗ Y)) fun _ hx ↦ hZ' hx) T n ≫
      (TopPair.ofSubset Z).singularKronecker (R := T) (M := L) k n
        (singularRelativeCupPullback k u μ (fst X Y) (snd X Y) hA hB hZ p q n h a b) =
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap
          (φ ⊗ₘ ψ) n ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularKronecker (R := R ⊗ S) (M := L)
          k n (TauCeti.singularRelativeCross k X Y hA hB μ p q n h a b) := by
  let P := TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)
  let i₁ := TopPair.ofSubsetMap (B := fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) (B' := Z) (𝟙 _) fun _ h ↦ hZ' h
  let i₂ := TopPair.ofSubsetMap (B := Z) (B' := fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) (𝟙 _) fun _ h ↦ hZ h
  have hpair : i₁ ≫ i₂ = 𝟙 P := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (fun _ hx ↦ hx)
    (Category.comp_id _)).trans (TopPair.ofSubsetMap_id fun _ hx ↦ hx)
  have hidZ : TopPair.singularHomologyMap i₁ T n ≫ TopPair.singularHomologyMap i₂ T n = 𝟙 _ := by
    rw [← TopPair.singularHomologyMap_comp, hpair, TopPair.singularHomologyMap_id]
  have hvu : P.singularHomologyCoefficientMap v n ≫ P.singularHomologyCoefficientMap u n =
      P.singularHomologyCoefficientMap (φ ⊗ₘ ψ) n := by
    rw [← P.singularHomologyCoefficientMap_comp, hu]
  rw [singularRelativeCupPullback_apply, TopPair.singularKronecker_naturality,
    ← Category.assoc (TopPair.singularHomologyMap i₁ T n), hidZ, Category.id_comp,
    singularRelativeCup_eq_homologyMap_singularRelativeCup,
    ← TauCeti.singularRelativeCross_apply k X Y hA hB,
    TopPair.singularKronecker_singularCohomologyChainCoefficientMap]
  exact (Category.assoc _ _ _).symm.trans (eq_whisker hvu _)

variable [∀ (Z : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft Z)]
  [∀ (Z : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight Z)]
  (X Y : TopCat.{w}) {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B)

private lemma homologyMap_shufflePairToSmallChains_comp_singularKronecker_singularRelativeCross
    (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q) :
    homologyMap (shufflePairToSmallChains X Y A B R S) n ≫
        SSetPair.homologyMap (smallSingularSubcomplexPairToUnion (fst X Y ⁻¹' A) (snd X Y ⁻¹' B))
          (R ⊗ S) n ≫
        TauCeti.ChainComplex.kronecker k
          ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularChainComplex (R ⊗ S)) L n
          (TauCeti.singularRelativeCross k X Y hA hB μ p q n h a b) =
      TauCeti.ChainComplex.kronecker k
        (HomologicalComplex.tensorObj ((TopPair.ofSubset A).singularChainComplex R)
          ((TopPair.ofSubset B).singularChainComplex S)) L n
        (TauCeti.ChainComplex.cup k
          (𝟙 (HomologicalComplex.tensorObj ((TopPair.ofSubset A).singularChainComplex R)
            ((TopPair.ofSubset B).singularChainComplex S))) μ p q n h a b) := by
  rw [← TauCeti.ChainComplex.kronecker_naturality,
    TauCeti.homologyMap_cochainComplexMap_singularRelativeCross,
    ← TauCeti.ChainComplex.kronecker_naturality, ← TauCeti.ChainComplex.cup_precomp]
  exact congrArg _ (TauCeti.ChainComplex.cup_eq_of_homotopy _ μ
    (relativeShuffleAlexanderWhitneySmallChainsHomotopy X Y A B R S) p q n h a b)

private lemma singularHomologyCrossPair_comp_singularKronecker_singularRelativeCross_eq
    (μ : M ⊗ N ⟶ L) {p q p' q' n : ℕ} (h : p + q = n) (h' : p' + q' = n)
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset A).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]
    (a : (TopPair.ofSubset A).singularCohomology R k M p')
    (b : (TopPair.ofSubset B).singularCohomology S k N q') :
    singularHomologyCrossPair X Y R S A B p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularKronecker (R := R ⊗ S) (M := L)
          k n (TauCeti.singularRelativeCross k X Y hA hB μ p' q' n h' a b) =
      homologyCross ((TopPair.ofSubset A).singularChainComplex R)
          ((TopPair.ofSubset B).singularChainComplex S) p q n h ≫
        TauCeti.ChainComplex.kronecker k
          (HomologicalComplex.tensorObj ((TopPair.ofSubset A).singularChainComplex R)
            ((TopPair.ofSubset B).singularChainComplex S)) L n
          (TauCeti.ChainComplex.cup k
            (𝟙 (HomologicalComplex.tensorObj ((TopPair.ofSubset A).singularChainComplex R)
              ((TopPair.ofSubset B).singularChainComplex S))) μ p' q' n h' a b) := by
  rw [singularHomologyCrossPair_def,
    ← shufflePairToSmallChains_comp_smallSingularSubcomplexPairToUnion,
    homologyMap_comp, TopPair.singularKronecker_def]
  exact (Category.assoc _ _ _).trans <|
    whisker_eq _ ((Category.assoc _ _ _).trans
      (homologyMap_shufflePairToSmallChains_comp_singularKronecker_singularRelativeCross
        X Y hA hB μ p' q' n h' a b))

/-- **The Kronecker pairing of relative cross products**, `⟨a × b, x × y⟩ = μ (⟨a, x⟩ ⊗ ⟨b, y⟩)`
for open `A ⊆ X` and `B ⊆ Y`. -/
theorem singularHomologyCrossPair_comp_singularKronecker_singularRelativeCross
    (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset A).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]
    (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q) :
    singularHomologyCrossPair X Y R S A B p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularKronecker (R := R ⊗ S) (M := L)
          k n (TauCeti.singularRelativeCross k X Y hA hB μ p q n h a b) =
      ((TopPair.ofSubset A).singularKronecker (R := R) (M := M) k p a ⊗ₘ
        (TopPair.ofSubset B).singularKronecker (R := S) (M := N) k q b) ≫ μ := by
  have hkr := ChainComplex.homologyCross_comp_kronecker_cup
    ((TopPair.ofSubset A).singularChainComplex R) ((TopPair.ofSubset B).singularChainComplex S)
    μ p q n h a b
  rw [← TopPair.singularKronecker_def, ← TopPair.singularKronecker_def] at hkr
  exact (singularHomologyCrossPair_comp_singularKronecker_singularRelativeCross_eq
    X Y hA hB μ h h a b).trans hkr

/-- **Off-diagonal vanishing for the Kronecker pairing of relative cross products** (`p ≠ p'`). -/
theorem singularHomologyCrossPair_comp_singularKronecker_singularRelativeCross_of_ne
    (μ : M ⊗ N ⟶ L) {p q p' q' n : ℕ} (h : p + q = n) (h' : p' + q' = n) (hp : p ≠ p')
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset A).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]
    (a : (TopPair.ofSubset A).singularCohomology R k M p')
    (b : (TopPair.ofSubset B).singularCohomology S k N q') :
    singularHomologyCrossPair X Y R S A B p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularKronecker (R := R ⊗ S) (M := L)
          k n (TauCeti.singularRelativeCross k X Y hA hB μ p' q' n h' a b) = 0 :=
  (singularHomologyCrossPair_comp_singularKronecker_singularRelativeCross_eq
    X Y hA hB μ h h' a b).trans
    (ChainComplex.homologyCross_comp_kronecker_cup_of_ne _ _ μ p q h h' hp a b)

/-- **The Kronecker pairing of `TopCat.singularRelativeCupPullback` along `fst` and `snd`**:
when `v : R' ⊗ S' ⟶ T` and `u : T ⟶ R ⊗ S` satisfy `v ≫ u = φ ⊗ₘ ψ` (`φ : R' ⟶ R`, `ψ : S' ⟶ S`)
and `Z` agrees with `fst⁻¹(A) ∪ snd⁻¹(B)`, pushing `TopCat.singularHomologyCrossPair` forward
along `v` and the identity-induced map to the pair with subspace `Z`, then pairing with the
cup-pullback along `u`, precomposes the factor Kronecker evaluations with the homology coefficient
maps induced by `φ` and `ψ`. -/
theorem singularHomologyCrossPair_comp_singularKronecker_singularRelativeCupPullback
    {Z : Set ↥(X ⊗ Y)} (hZ : Z ⊆ fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)
    (hZ' : fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B ⊆ Z)
    {φ : R' ⟶ R} {ψ : S' ⟶ S} {v : R' ⊗ S' ⟶ T} {u : T ⟶ R ⊗ S} (hu : v ≫ u = φ ⊗ₘ ψ)
    (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset A).singularChainComplex R').homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S').cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S').X ((ComplexShape.down ℕ).prev q)))]
    (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q) :
    singularHomologyCrossPair X Y R' S' A B p q n h ≫
        homologyMap (K := (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularChainComplex
            (R' ⊗ S'))
          (L := (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularChainComplex T)
          (((SSetPair.chainComplexFunctor C).map v).app
            (TopPair.toSSetPair.obj (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)))) n ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (B := fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)
          (B' := Z) (𝟙 (X ⊗ Y)) fun _ hx ↦ hZ' hx) T n ≫
        (TopPair.ofSubset Z).singularKronecker (R := T) (M := L) k n
          (singularRelativeCupPullback k u μ (fst X Y) (snd X Y) hA hB hZ p q n h a b) =
      (((TopPair.ofSubset A).singularHomologyCoefficientMap φ p ≫
          (TopPair.ofSubset A).singularKronecker (R := R) (M := M) k p a) ⊗ₘ
        ((TopPair.ofSubset B).singularHomologyCoefficientMap ψ q ≫
          (TopPair.ofSubset B).singularKronecker (R := S) (M := N) k q b)) ≫ μ := by
  refine (whisker_eq _ (homologyMap_comp_singularKronecker_singularRelativeCupPullback
    X Y hA hB hZ hZ' hu μ p q n h a b)).trans ?_
  rw [← TopPair.singularKronecker_singularCohomologyChainCoefficientMap,
    TauCeti.singularCohomologyChainCoefficientMap_singularRelativeCross,
    singularHomologyCrossPair_comp_singularKronecker_singularRelativeCross
      X Y hA hB μ p q n h _ _,
    TopPair.singularKronecker_singularCohomologyChainCoefficientMap,
    TopPair.singularKronecker_singularCohomologyChainCoefficientMap]

/-- **Off-diagonal vanishing for the Kronecker pairing of `TopCat.singularRelativeCupPullback`
along `fst` and `snd`** (`p ≠ p'`, `v ≫ u = φ ⊗ₘ ψ`, `Z = fst⁻¹(A) ∪ snd⁻¹(B)`): pushing
`TopCat.singularHomologyCrossPair` forward along `v` and the identity-induced map to the pair with
subspace `Z`, then pairing with the cup-pullback along `u`, vanishes. -/
theorem singularHomologyCrossPair_comp_singularKronecker_singularRelativeCupPullback_of_ne
    {Z : Set ↥(X ⊗ Y)} (hZ : Z ⊆ fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)
    (hZ' : fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B ⊆ Z)
    {φ : R' ⟶ R} {ψ : S' ⟶ S} {v : R' ⊗ S' ⟶ T} {u : T ⟶ R ⊗ S} (hu : v ≫ u = φ ⊗ₘ ψ)
    (μ : M ⊗ N ⟶ L) {p q p' q' n : ℕ} (h : p + q = n) (h' : p' + q' = n) (hp : p ≠ p')
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset A).singularChainComplex R').homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S').cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset B).singularChainComplex S').X ((ComplexShape.down ℕ).prev q)))]
    (a : (TopPair.ofSubset A).singularCohomology R k M p')
    (b : (TopPair.ofSubset B).singularCohomology S k N q') :
    singularHomologyCrossPair X Y R' S' A B p q n h ≫
        homologyMap (K := (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularChainComplex
            (R' ⊗ S'))
          (L := (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularChainComplex T)
          (((SSetPair.chainComplexFunctor C).map v).app
            (TopPair.toSSetPair.obj (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)))) n ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (B := fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)
          (B' := Z) (𝟙 (X ⊗ Y)) fun _ hx ↦ hZ' hx) T n ≫
        (TopPair.ofSubset Z).singularKronecker (R := T) (M := L) k n
          (singularRelativeCupPullback k u μ (fst X Y) (snd X Y) hA hB hZ p' q' n h' a b) = 0 := by
  refine (whisker_eq _ (homologyMap_comp_singularKronecker_singularRelativeCupPullback
    X Y hA hB hZ hZ' hu μ p' q' n h' a b)).trans ?_
  rw [← TopPair.singularKronecker_singularCohomologyChainCoefficientMap,
    TauCeti.singularCohomologyChainCoefficientMap_singularRelativeCross,
    singularHomologyCrossPair_comp_singularKronecker_singularRelativeCross_of_ne
      X Y hA hB μ h h' hp _ _]

end TopCat
