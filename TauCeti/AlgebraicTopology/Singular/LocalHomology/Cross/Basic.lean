/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.CrossProduct.Relative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.Data.Set.Prod
public import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv

/-!
# The local homology cross product on complements of singletons

For `x₁ : V₁` and `x₂ : V₂`, pushing `TopCat.singularHomologyCrossPair` forward along
`v : R ⊗ S ⟶ T` and `(Set.compl_singleton_prodMk_eq_union x₁ x₂).superset` defines
`TauCeti.complSingletonPairHomologyCross`:
`Hₚ(V₁, V₁ ∖ {x₁}; R) ⊗ H_q(V₂, V₂ ∖ {x₂}; S) ⟶ Hₙ(V₁ × V₂, (V₁ × V₂) ∖ {(x₁, x₂)}; T)`
(`p + q = n`), paired via `TopPair.singularKronecker` with `TauCeti.complSingletonPairCross` in
`TauCeti.AlgebraicTopology.Cohomology.Local.Cross`. The Kronecker multiplicativity formula
(`TauCeti.complSingletonPairHomologyCross_comp_singularKronecker_complSingletonPairCross`) needs
only minimal algebraic hypotheses: `w`-indexed discrete and `WalkingParallelPair` colimit
preservation for `tensorLeft`/`tensorRight`, open complements `{x₁}ᶜ` and `{x₂}ᶜ`, and
`v ≫ u = φ ⊗ₘ ψ`, over arbitrary commutative rings without flatness or Künneth hypotheses.
Generator results for local homology at a charted point of a `T₁` space live separately in
`TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Generator`; in cohomology, the local
generator criterion
`span_singleton_complSingletonPairCross_eq_top_iff_of_linearEquiv_of_openPartialHomeomorph_of_isIso`
assumes `T₁` ambient spaces and local `OpenPartialHomeomorph` charts into finite-dimensional real
normed spaces `Eᵢ` (together with `Module.finrank ℝ Eᵢ`, `Rᵢ, Mᵢ ≃ₗ[k] k`, and isomorphism
pairings `u, μ`), whereas the Thom product criterion
`TauCeti.isThomClass_thomPairCup_iff_of_linearEquiv_of_isIso` in
`TauCeti.Topology.VectorBundle.Thom.Prod` is stated for real vector bundles with rank-one
coefficient equivalences `Rᵢ, Mᵢ ≃ₗ[K] K` and isomorphism pairings `u, μ`.

Every `complSingletonPairHomologyCross` declaration assumes discrete colimit preservation for
`tensorLeft`/`tensorRight`. For `WalkingParallelPair` colimit preservation,
`TauCeti.complSingletonPairHomologyCross` assumes it for `tensorLeft` of `Hₚ(V₁, {x₁}ᶜ; R)` and
`tensorRight` of `Z_q(V₂, {x₂}ᶜ; S)` and `C_{q+1}(V₂, {x₂}ᶜ; S)`, while the spatial and coefficient
naturality theorems also assume the corresponding instances for the target pairs or target
coefficients.

## Main definitions and results

* `TauCeti.complSingletonPairHomologyCross` (with unfolding
  `TauCeti.complSingletonPairHomologyCross_def`): the local homology cross product on complements
  of singletons.
* `TauCeti.complSingletonPairHomologyCross_naturality`: naturality in continuous maps preserving
  singleton complements.
* `TauCeti.complSingletonPairHomologyCross_coefficient_naturality`: naturality in coefficient
  morphisms `(φ ⊗ₘ ψ) ≫ v' = v ≫ χ`.
* Naturality at the origin under products of continuous linear equivalences (`ContinuousLinearEquiv`
  theorem `singularHomologyMap_complZeroPairIso_hom_tensorHom_complSingletonPairHomologyCross`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local orientations) and Section 3.B (the relative cross product).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology

universe w v u

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]
  {R S T : C}

namespace TauCeti

section Basic

variable {V₁ V₂ : Type w} [TopologicalSpace V₁] [TopologicalSpace V₂]
  (x₁ : V₁) (x₂ : V₂) (v : R ⊗ S ⟶ T) (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
    (((TopPair.ofSubset ({x₁}ᶜ : Set (TopCat.of V₁))).singularChainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight
    (((TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of V₂))).singularChainComplex S).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight
    (((TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of V₂))).singularChainComplex S).X
      ((ComplexShape.down ℕ).prev q)))]

/-- **The relative homology cross product on complements of singletons**
`Hₚ(V₁, V₁ ∖ {x₁}; R) ⊗ H_q(V₂, V₂ ∖ {x₂}; S) ⟶ Hₙ(V₁ × V₂, (V₁ × V₂) ∖ {(x₁, x₂)}; T)`
(`p + q = n`), along `v : R ⊗ S ⟶ T` and `Set.compl_singleton_prodMk_eq_union`. -/
def complSingletonPairHomologyCross :
    (TopPair.ofSubset (X := TopCat.of V₁) ({x₁}ᶜ : Set V₁)).singularHomology R p ⊗
      (TopPair.ofSubset (X := TopCat.of V₂) ({x₂}ᶜ : Set V₂)).singularHomology S q ⟶
        (TopPair.ofSubset (X := TopCat.of (V₁ × V₂))
          ({(x₁, x₂)}ᶜ : Set (V₁ × V₂))).singularHomology T n :=
  TopCat.singularHomologyCrossPair (TopCat.of V₁) (TopCat.of V₂) R S
      ({x₁}ᶜ : Set (TopCat.of V₁)) ({x₂}ᶜ : Set (TopCat.of V₂)) p q n h ≫
    (TopPair.ofSubset (fst (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₁}ᶜ : Set V₁) ∪
      snd (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₂}ᶜ : Set V₂))).singularHomologyCoefficientMap
      v n ≫
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of V₁ ⊗ TopCat.of V₂))
      (B := fst (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₁}ᶜ : Set V₁) ∪
        snd (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₂}ᶜ : Set V₂)) (B' := ({(x₁, x₂)}ᶜ : Set _))
      (Set.compl_singleton_prodMk_eq_union x₁ x₂).superset) T n

/-- Definitional unfolding of `TauCeti.complSingletonPairHomologyCross`. -/
theorem complSingletonPairHomologyCross_def :
    complSingletonPairHomologyCross x₁ x₂ v p q n h =
      TopCat.singularHomologyCrossPair (TopCat.of V₁) (TopCat.of V₂) R S
          ({x₁}ᶜ : Set (TopCat.of V₁)) ({x₂}ᶜ : Set (TopCat.of V₂)) p q n h ≫
        (TopPair.ofSubset (fst (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₁}ᶜ : Set V₁) ∪
          snd (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₂}ᶜ : Set V₂))).singularHomologyCoefficientMap
          v n ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of V₁ ⊗ TopCat.of V₂))
          (B := fst (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₁}ᶜ : Set V₁) ∪
            snd (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₂}ᶜ : Set V₂)) (B' := ({(x₁, x₂)}ᶜ : Set _))
          (Set.compl_singleton_prodMk_eq_union x₁ x₂).superset) T n :=
  (rfl)

end Basic

/-- **Naturality of `complSingletonPairHomologyCross`** in continuous maps `g₁ : V₁ ⟶ W₁` and
`g₂ : V₂ ⟶ W₂` carrying `{x₁}ᶜ` into `{y₁}ᶜ` and `{x₂}ᶜ` into `{y₂}ᶜ`. -/
@[reassoc]
theorem complSingletonPairHomologyCross_naturality
    {V₁ V₂ W₁ W₂ : Type w} [TopologicalSpace V₁] [TopologicalSpace V₂]
    [TopologicalSpace W₁] [TopologicalSpace W₂] {x₁ : V₁} {x₂ : V₂} {y₁ : W₁} {y₂ : W₂}
    (g₁ : TopCat.of V₁ ⟶ TopCat.of W₁) (g₂ : TopCat.of V₂ ⟶ TopCat.of W₂)
    (hg₁ : Set.MapsTo g₁ ({x₁}ᶜ : Set V₁) ({y₁}ᶜ : Set W₁))
    (hg₂ : Set.MapsTo g₂ ({x₂}ᶜ : Set V₂) ({y₂}ᶜ : Set W₂))
    (v : R ⊗ S ⟶ T) (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset ({x₁}ᶜ : Set (TopCat.of V₁))).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of V₂))).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of V₂))).singularChainComplex S).X
        ((ComplexShape.down ℕ).prev q)))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset ({y₁}ᶜ : Set (TopCat.of W₁))).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({y₂}ᶜ : Set (TopCat.of W₂))).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({y₂}ᶜ : Set (TopCat.of W₂))).singularChainComplex S).X
        ((ComplexShape.down ℕ).prev q)))] :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap g₁ hg₁) R p ⊗ₘ
        TopPair.singularHomologyMap (TopPair.ofSubsetMap g₂ hg₂) S q) ≫
      complSingletonPairHomologyCross y₁ y₂ v p q n h =
    complSingletonPairHomologyCross x₁ x₂ v p q n h ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (g₁ ⊗ₘ g₂)
        (TopCat.mapsTo_tensorHom_compl_singleton g₁ g₂ hg₁ hg₂)) T n := by
  let uPair := TopPair.ofSubsetMap (g₁ ⊗ₘ g₂)
    (TopCat.mapsTo_tensorHom_preimage_union g₁ g₂ hg₁ hg₂)
  let idV := TopPair.ofSubsetMap (B := fst (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₁}ᶜ : Set V₁) ∪
      snd (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₂}ᶜ : Set V₂)) (B' := ({(x₁, x₂)}ᶜ : Set _))
    (𝟙 (TopCat.of V₁ ⊗ TopCat.of V₂)) (Set.compl_singleton_prodMk_eq_union x₁ x₂).superset
  let idW := TopPair.ofSubsetMap (B := fst (TopCat.of W₁) (TopCat.of W₂) ⁻¹' ({y₁}ᶜ : Set W₁) ∪
      snd (TopCat.of W₁) (TopCat.of W₂) ⁻¹' ({y₂}ᶜ : Set W₂)) (B' := ({(y₁, y₂)}ᶜ : Set _))
    (𝟙 (TopCat.of W₁ ⊗ TopCat.of W₂)) (Set.compl_singleton_prodMk_eq_union y₁ y₂).superset
  -- `TopCat.of W₁ ⊗ TopCat.of W₂` and `TopCat.of (W₁ × W₂)` are defeq at `default` (not `implicit`)
  have hpair : uPair ≫ idW = idV ≫ TopPair.ofSubsetMap (g₁ ⊗ₘ g₂)
      (TopCat.mapsTo_tensorHom_compl_singleton g₁ g₂ hg₁ hg₂) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by rw [Category.comp_id, Category.id_comp])
  have hmap : TopPair.singularHomologyMap uPair T n ≫ TopPair.singularHomologyMap idW T n =
      TopPair.singularHomologyMap idV T n ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap
        (g₁ ⊗ₘ g₂) (TopCat.mapsTo_tensorHom_compl_singleton g₁ g₂ hg₁ hg₂)) T n := by
    rw [← TopPair.singularHomologyMap_comp, hpair, TopPair.singularHomologyMap_comp]
  exact (TopCat.singularHomologyCrossPair_naturality_assoc g₁ g₂ hg₁ hg₂ R S p q n h
    ((TopPair.ofSubset (fst (TopCat.of W₁) (TopCat.of W₂) ⁻¹' ({y₁}ᶜ : Set W₁) ∪
        snd (TopCat.of W₁) (TopCat.of W₂) ⁻¹' ({y₂}ᶜ : Set W₂))).singularHomologyCoefficientMap
        v n ≫ TopPair.singularHomologyMap idW T n)).trans <|
    (whisker_eq _ ((Category.assoc _ _ _).symm.trans
      ((eq_whisker (TopPair.singularHomologyCoefficientMap_naturality uPair v n) _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ hmap))))).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm

/-- **Naturality of `complSingletonPairHomologyCross` in coefficients**: when
`(φ ⊗ₘ ψ) ≫ v' = v ≫ χ`, changing coefficients along `φ`, `ψ`, `χ` commutes with
`complSingletonPairHomologyCross`. -/
@[reassoc]
theorem complSingletonPairHomologyCross_coefficient_naturality
    {V₁ V₂ : Type w} [TopologicalSpace V₁] [TopologicalSpace V₂] (x₁ : V₁) (x₂ : V₂)
    {R' S' T' : C} (φ : R ⟶ R') (ψ : S ⟶ S') (χ : T ⟶ T')
    {v : R ⊗ S ⟶ T} {v' : R' ⊗ S' ⟶ T'} (hv : (φ ⊗ₘ ψ) ≫ v' = v ≫ χ) (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset ({x₁}ᶜ : Set (TopCat.of V₁))).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of V₂))).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of V₂))).singularChainComplex S).X
        ((ComplexShape.down ℕ).prev q)))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset ({x₁}ᶜ : Set (TopCat.of V₁))).singularChainComplex R').homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of V₂))).singularChainComplex S').cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of V₂))).singularChainComplex S').X
        ((ComplexShape.down ℕ).prev q)))] :
    ((TopPair.ofSubset (X := TopCat.of V₁) ({x₁}ᶜ : Set V₁)).singularHomologyCoefficientMap φ p ⊗ₘ
        (TopPair.ofSubset (X := TopCat.of V₂)
          ({x₂}ᶜ : Set V₂)).singularHomologyCoefficientMap ψ q) ≫
      complSingletonPairHomologyCross x₁ x₂ v' p q n h =
    complSingletonPairHomologyCross x₁ x₂ v p q n h ≫
      (TopPair.ofSubset (X := TopCat.of (V₁ × V₂))
        ({(x₁, x₂)}ᶜ : Set (V₁ × V₂))).singularHomologyCoefficientMap χ n := by
  let P := TopPair.ofSubset (fst (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₁}ᶜ : Set V₁) ∪
    snd (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₂}ᶜ : Set V₂))
  let idV := TopPair.ofSubsetMap (B := fst (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₁}ᶜ : Set V₁) ∪
      snd (TopCat.of V₁) (TopCat.of V₂) ⁻¹' ({x₂}ᶜ : Set V₂)) (B' := ({(x₁, x₂)}ᶜ : Set _))
    (𝟙 (TopCat.of V₁ ⊗ TopCat.of V₂)) (Set.compl_singleton_prodMk_eq_union x₁ x₂).superset
  have hcoef : P.singularHomologyCoefficientMap (φ ⊗ₘ ψ) n ≫ P.singularHomologyCoefficientMap v' n =
      P.singularHomologyCoefficientMap v n ≫ P.singularHomologyCoefficientMap χ n := by
    rw [← P.singularHomologyCoefficientMap_comp, ← P.singularHomologyCoefficientMap_comp, hv]
  exact (TopCat.singularHomologyCrossPair_coefficient_naturality_assoc (TopCat.of V₁) (TopCat.of V₂)
    ({x₁}ᶜ : Set (TopCat.of V₁)) ({x₂}ᶜ : Set (TopCat.of V₂)) φ ψ p q n h
    (P.singularHomologyCoefficientMap v' n ≫ TopPair.singularHomologyMap idV T' n)).trans <|
    (whisker_eq _ ((Category.assoc _ _ _).symm.trans <|
      (eq_whisker hcoef _).trans <|
      (Category.assoc _ _ _).trans <|
      (whisker_eq _ (TopPair.singularHomologyCoefficientMap_naturality idV χ n).symm))).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm

end TauCeti

namespace ContinuousLinearEquiv

open TauCeti (complSingletonPairHomologyCross complSingletonPairHomologyCross_naturality)

/-- **Naturality of `complSingletonPairHomologyCross` at the origin** under products of continuous
linear equivalences `f₁ : V₁ ≃L W₁` and `f₂ : V₂ ≃L W₂`. -/
@[reassoc]
theorem singularHomologyMap_complZeroPairIso_hom_tensorHom_complSingletonPairHomologyCross
    {𝕜 : Type*} [Semiring 𝕜] {V₁ V₂ W₁ W₂ : Type w}
    [TopologicalSpace V₁] [AddCommMonoid V₁] [Module 𝕜 V₁]
    [TopologicalSpace V₂] [AddCommMonoid V₂] [Module 𝕜 V₂]
    [TopologicalSpace W₁] [AddCommMonoid W₁] [Module 𝕜 W₁]
    [TopologicalSpace W₂] [AddCommMonoid W₂] [Module 𝕜 W₂]
    (f₁ : V₁ ≃L[𝕜] W₁) (f₂ : V₂ ≃L[𝕜] W₂) (v : R ⊗ S ⟶ T) (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V₁))).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V₂))).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V₂))).singularChainComplex S).X
        ((ComplexShape.down ℕ).prev q)))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of W₁))).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of W₂))).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of W₂))).singularChainComplex S).X
        ((ComplexShape.down ℕ).prev q)))] :
    (TopPair.singularHomologyMap f₁.complZeroPairIso.hom R p ⊗ₘ
        TopPair.singularHomologyMap f₂.complZeroPairIso.hom S q) ≫
      complSingletonPairHomologyCross (0 : W₁) (0 : W₂) v p q n h =
    complSingletonPairHomologyCross (0 : V₁) (0 : V₂) v p q n h ≫
      TopPair.singularHomologyMap (f₁.prodCongr f₂).complZeroPairIso.hom T n := by
  rw [f₁.complZeroPairIso_hom, f₂.complZeroPairIso_hom, f₁.prodCongr_complZeroPairIso_hom f₂]
  exact complSingletonPairHomologyCross_naturality _ _ f₁.mapsTo_compl_zero f₂.mapsTo_compl_zero
    v p q n h

end ContinuousLinearEquiv
