/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Pair
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
import TauCeti.AlgebraicTopology.Cohomology.Local.OrientedProduct

/-!
# The shuffle and the cubical local cross products agree

Two cross products of local homology classes are in use. The *shuffle* one takes the cross product
of the relative singular chain complexes of `(M, M ∖ S)` and `(N, N ∖ T)` and applies the shuffle
map of the product of the pairs (`TopCat.shufflePair`), landing in the homology of
`(M × N, (M ∖ S) × N ∪ M × (N ∖ T))` with the tensor product of the coefficients. The local cross
product of a framed tube, which orients the core in the Pontryagin–Thom cap formula, is of this
kind (`TauCeti.IsFramedTube.localCross`). The *cubical* one, `TauCeti.localHomologyCross`, goes
through cubical chains and the Künneth map of pairs, with the integral coefficients `ULift ℤ`; the
local orientations of products of smooth oriented manifolds are computed with it
(`TauCeti.Manifold.Orientation.coe_prod_toHomologicalOrientation_apply`).

This file shows that the two agree once the pair `(M × N, (M ∖ S) × N ∪ M × (N ∖ T))` is
identified with `(M × N, M × N ∖ S × T)` (`TauCeti.prodPairIso`), the coefficients `ULift ℤ ⊗ ℤ` of
the shuffle cross product are read as `ULift ℤ` through the right unitor, and the second factor is
read with the unit coefficients `ℤ` (`TauCeti.integralCoeffIso`).

* On the images of absolute classes `a ∈ H_q(M)` and `b ∈ H_r(N)` both cross products are the
  image of the homology cross product `a × b`
  (`TauCeti.singularHomologyMap_prodPairIso_shufflePair_eq_localHomologyCross`): for the shuffle
  one this is `TopCat.singularHomologyCross_comp_singularHomologyπ_union`, for the cubical one
  `TauCeti.localHomologyCross_singularHomologyπ_tmul`, and the coefficients are matched by
  `TauCeti.singularHomologyFunctor_map_rightUnitor_singularHomologyCross`.
* When `N` is a finite-dimensional real normed space and `T = {0}`, they agree for the image of an
  absolute class of `M` and every local class of `N` at `0`
  (`TauCeti.singularHomologyMap_prodPairIso_shufflePair_eq_localHomologyCross_zero`). The space
  `N` embeds openly into a Hausdorff space in which every local class at the image of `0` is the
  image of an absolute class
  (`TauCeti.exists_isOpenEmbedding_span_singularHomologyπ_uliftInt_eq_top`); both cross products
  are natural in this open embedding, which is injective on local homology.

## Main results

* `TauCeti.singularHomologyFunctor_map_rightUnitor_singularHomologyCross`: the homology cross
  product with a factor read in the unit coefficients is the bilinear integral cross product.
* `TauCeti.singularHomologyMap_prodPairIso_shufflePair_eq_localHomologyCross`: the shuffle and the
  cubical local cross products of images of absolute classes agree.
* `TauCeti.singularHomologyMap_prodPairIso_shufflePair_eq_localHomologyCross_zero`: they agree
  with any local class of a finite-dimensional real normed space at `0` as second factor.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B (the relative cross product) and Section 3.3 (local homology).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace TauCeti

/-- **The homology cross product with a unit coefficient factor.** For classes
`a ∈ H_q(X; ℤ)` and `b ∈ H_r(Y; ℤ)` with coefficients `ULift ℤ`, the homology cross product of `a`
with `b` read with coefficients `ℤ`, whose coefficients `ULift ℤ ⊗ ℤ` are read as `ULift ℤ` through
the right unitor, is the bilinear integral cross product
(`TopCat.singularHomologyCrossBilinear`) of `a` and `b` read with coefficients `ℤ`. -/
theorem singularHomologyFunctor_map_rightUnitor_singularHomologyCross (X Y : TopCat.{0})
    {q r n : ℕ} (h : q + r = n)
    (a : ((TopCat.toSSet.obj X).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) q : ModuleCat.{0} ℤ))
    (b : ((TopCat.toSSet.obj Y).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) r : ModuleCat.{0} ℤ)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom).app
        (X ⊗ Y)
        (TopCat.singularHomologyCross X Y (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ _) q r n h
          (a ⊗ₜ (uliftIntHomologyIso Y r).hom b)) =
      (uliftIntHomologyIso (X ⊗ Y) n).inv
        (TopCat.singularHomologyCrossBilinear ℤ X Y q r n h ((uliftIntHomologyIso X q).hom a)
          ((uliftIntHomologyIso Y r).hom b)) := by
  have hcoef : (uliftIntIso.hom ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{0} ℤ))) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom =
      (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom ≫ uliftIntIso.hom := by
    rw [unitors_equal, tensorHom_id, rightUnitor_naturality]
  have hmor := TopCat.singularHomologyCross_coefficient_naturality X Y uliftIntIso.hom
    (𝟙 (𝟙_ (ModuleCat.{0} ℤ))) q r n h =≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
        (X ⊗ Y)
  simp only [Category.assoc] at hmor
  rw [← NatTrans.comp_app, ← Functor.map_comp, hcoef, Functor.map_comp, NatTrans.comp_app,
    CategoryTheory.Functor.map_id, NatTrans.id_app] at hmor
  refine (Iso.hom_inv_id_apply (uliftIntHomologyIso (X ⊗ Y) n) _).symm.trans
    (congrArg (uliftIntHomologyIso (X ⊗ Y) n).inv ?_)
  rw [uliftIntHomologyIso_hom, uliftIntHomologyIso_hom, uliftIntHomologyIso_hom]
  exact (ConcreteCategory.congr_hom hmor
    (a ⊗ₜ ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).map uliftIntIso.hom).app Y b)).symm.trans
      (TopCat.singularHomologyCrossBilinear_apply ℤ X Y q r n h _ _).symm

open TopPair CartesianMonoidalCategory in
/-- The identification `TauCeti.prodPairIso` of the product of the pairs `(M, M ∖ S)` and
`(N, N ∖ T)` with `(M × N, M × N ∖ S × T)` is compatible with the maps from absolute homology. -/
private lemma singularHomologyMap_prodPairIso_singularHomologyπ {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] (S : Set M) (T : Set N) (n : ℕ)
    (c : ((TopCat.toSSet.obj (TopCat.of M ⊗ TopCat.of N)).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n : ModuleCat.{0} ℤ)) :
    TopPair.singularHomologyMap (prodPairIso S T).hom (ModuleCat.of ℤ (ULift.{0} ℤ)) n
        ((TopPair.ofSubset (fst (TopCat.of M) (TopCat.of N) ⁻¹' Sᶜ ∪
          snd (TopCat.of M) (TopCat.of N) ⁻¹' Tᶜ)).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) n c) =
      (TopPair.ofSubset ((S ×ˢ T)ᶜ : Set (TopCat.of (M × N)))).singularHomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n c := by
  -- The ambient map of `prodPairIso` is the identity of `M × N`.
  have hid : SSet.homologyMap (TopCat.toSSet.map (Hom.fst (prodPairIso S T).hom))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n = 𝟙 _ := by
    rw [prodPairIso_hom_fst]
    exact (congrArg (SSet.homologyMap · _ _) (TopCat.toSSet.map_id _)).trans
      (SSet.homologyMap_id _ _ _)
  have hnat := ConcreteCategory.congr_hom
    (singularHomologyπ_naturality (f := (prodPairIso S T).hom) (ModuleCat.of ℤ (ULift.{0} ℤ)) n) c
  rw [hid] at hnat
  exact hnat.symm

/-- Reading the image of an absolute class `b ∈ H_r(N; ℤ)` in `H_r(N, N ∖ T; ℤ)` with the unit
coefficients `ℤ` is taking the image of `b` read with coefficients `ℤ`. -/
private lemma singularHomologyCoefficientMap_integralCoeffIso_singularHomologyπ {N : Type}
    [TopologicalSpace N] (T : Set N) (r : ℕ)
    (b : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) r :
      ModuleCat.{0} ℤ)) :
    (TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyCoefficientMap
      integralCoeffIso.hom r ((TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) r b) =
      (TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ)) r
        ((uliftIntHomologyIso (TopCat.of N) r).hom b) := by
  have he : uliftIntIso.hom = integralCoeffIso.hom := by
    ext n
    rw [uliftIntIso_hom_apply, integralCoeffIso_hom_apply]
  rw [uliftIntHomologyIso_hom, he]
  exact (congrArg (fun φ ↦ φ.hom b) ((TopPair.toSSetPair.obj
    (TopPair.ofSubset (Tᶜ : Set (TopCat.of N)))).homologyπ_coefficient_naturality
      integralCoeffIso.hom r)).symm

open TopPair CartesianMonoidalCategory in
/-- **The two local cross products agree on absolute classes.** For `S ⊆ M`, `T ⊆ N` and classes
`a ∈ H_q(M; ℤ)` and `b ∈ H_r(N; ℤ)`, the shuffle cross product of the images of `a` in
`H_q(M, M ∖ S; ℤ)` and of `b` in `H_r(N, N ∖ T; ℤ)`, the latter read with the unit coefficients
`ℤ`, read in `ULift ℤ` through the right unitor and in `H_(q+r)(M × N, M × N ∖ S × T; ℤ)` through
`TauCeti.prodPairIso`, is their cubical local cross product `TauCeti.localHomologyCross`. -/
theorem singularHomologyMap_prodPairIso_shufflePair_eq_localHomologyCross {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N] (S : Set M) (T : Set N) {q r : ℕ}
    (a : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) q :
      ModuleCat.{0} ℤ))
    (b : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) r :
      ModuleCat.{0} ℤ)) :
    TopPair.singularHomologyMap (prodPairIso S T).hom (ModuleCat.of ℤ (ULift.{0} ℤ)) (q + r)
        ((TopPair.ofSubset (fst (TopCat.of M) (TopCat.of N) ⁻¹' Sᶜ ∪
            snd (TopCat.of M) (TopCat.of N) ⁻¹' Tᶜ)).singularHomologyCoefficientMap
          (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom (q + r)
          (HomologicalComplex.homologyMap (TopCat.shufflePair (TopCat.of M) (TopCat.of N) Sᶜ Tᶜ
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))) (q + r)
            (HomologicalComplex.homologyCross
              ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularChainComplex
                (ModuleCat.of ℤ (ULift.{0} ℤ)))
              ((TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularChainComplex
                (𝟙_ (ModuleCat.{0} ℤ))) q r (q + r) rfl
              ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ
                  (ModuleCat.of ℤ (ULift.{0} ℤ)) q a ⊗ₜ
                (TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyCoefficientMap
                  integralCoeffIso.hom r
                  ((TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyπ
                    (ModuleCat.of ℤ (ULift.{0} ℤ)) r b))))) =
      localHomologyCross S T q r
        ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) q a ⊗ₜ
          (TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) r b) := by
  rw [localHomologyCross_singularHomologyπ_tmul]
  have hcross := congrArg (fun φ ↦ φ.hom (a ⊗ₜ (uliftIntHomologyIso (TopCat.of N) r).hom b))
      (TopCat.singularHomologyCross_comp_singularHomologyπ_union (TopCat.of M) (TopCat.of N) Sᶜ Tᶜ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ _) q r (q + r) rfl)
  have e : HomologicalComplex.homologyMap
      (TopCat.shufflePair (TopCat.of M) (TopCat.of N) Sᶜ Tᶜ (ModuleCat.of ℤ (ULift.{0} ℤ))
        (𝟙_ (ModuleCat.{0} ℤ))) (q + r)
      (HomologicalComplex.homologyCross
        ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularChainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ)))
        ((TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularChainComplex (𝟙_ (ModuleCat.{0} ℤ)))
        q r (q + r) rfl
        ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) q a ⊗ₜ
          (TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ)) r
            ((uliftIntHomologyIso (TopCat.of N) r).hom b))) =
      (TopPair.ofSubset (CartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of N) ⁻¹' Sᶜ ∪
          CartesianMonoidalCategory.snd (TopCat.of M) (TopCat.of N) ⁻¹' Tᶜ)).singularHomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ 𝟙_ (ModuleCat.{0} ℤ)) (q + r)
        (TopCat.singularHomologyCross (TopCat.of M) (TopCat.of N) (ModuleCat.of ℤ (ULift.{0} ℤ))
          (𝟙_ _) q r (q + r) rfl (a ⊗ₜ (uliftIntHomologyIso (TopCat.of N) r).hom b)) :=
    hcross.symm
  rw [singularHomologyCoefficientMap_integralCoeffIso_singularHomologyπ, e]
  have hρ := congrArg (fun φ ↦ φ.hom (TopCat.singularHomologyCross (TopCat.of M) (TopCat.of N)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ _) q r (q + r) rfl
      (a ⊗ₜ (uliftIntHomologyIso (TopCat.of N) r).hom b)))
    (SSetPair.homologyπ_coefficient_naturality
      (toSSetPair.obj (ofSubset (CartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of N) ⁻¹' Sᶜ ∪
        CartesianMonoidalCategory.snd (TopCat.of M) (TopCat.of N) ⁻¹' Tᶜ)))
      (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom (q + r))
  refine (congrArg _ hρ.symm).trans
    ((singularHomologyMap_prodPairIso_singularHomologyπ S T (q + r) _).trans ?_)
  exact congrArg _
    (singularHomologyFunctor_map_rightUnitor_singularHomologyCross (TopCat.of M) (TopCat.of N) rfl
      a b)

open TopPair CartesianMonoidalCategory Set in
/-- The map `id × g` of product pairs, read through `TauCeti.prodPairIso` and with the coefficients
`ULift ℤ ⊗ ℤ` read as `ULift ℤ` through the right unitor, is the map `id × g` of local homology. -/
private lemma singularHomologyMap_prodPairIso_comp_localHomologyMap {M N N' : Type}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace N'] (x : M) {y : N} {y' : N'}
    (g : C(N, N')) (hg : MapsTo g ({y}ᶜ : Set N) ({y'}ᶜ : Set N')) (G : C(M × N, M × N'))
    (hG : ∀ p, G p = (p.1, g p.2))
    (hxy : G ⁻¹' (({x} : Set M) ×ˢ ({y'} : Set N')) ⊆ ({x} : Set M) ×ˢ ({y} : Set N))
    (n : ℕ) :
    HomologicalComplex.homologyMap (TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of M) ⊗ₘ TopCat.ofHom g)
          (TopCat.mapsTo_tensorHom_preimage_union _ _ (fun _ h ↦ h) hg))
        (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ 𝟙_ (ModuleCat.{0} ℤ))) n ≫
      (TopPair.ofSubset (fst (TopCat.of M) (TopCat.of N') ⁻¹' {x}ᶜ ∪
        snd (TopCat.of M) (TopCat.of N') ⁻¹' {y'}ᶜ)).singularHomologyCoefficientMap
          (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom n ≫
      TopPair.singularHomologyMap (prodPairIso {x} {y'}).hom (ModuleCat.of ℤ (ULift.{0} ℤ)) n =
      (TopPair.ofSubset (fst (TopCat.of M) (TopCat.of N) ⁻¹' {x}ᶜ ∪
        snd (TopCat.of M) (TopCat.of N) ⁻¹' {y}ᶜ)).singularHomologyCoefficientMap
          (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom n ≫
      TopPair.singularHomologyMap (prodPairIso {x} {y}).hom (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≫
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) G hxy n := by
  let g' : TopCat.of N ⟶ TopCat.of N' := TopCat.ofHom g
  have hgm : MapsTo g' ({y}ᶜ : Set N) ({y'}ᶜ : Set (TopCat.of N')) := hg
  -- `id × g` as a map of product pairs, read through `prodPairIso`.
  have hpair : (prodPairIso {x} {y}).hom ≫ TopPair.ofSubsetMap (X := TopCat.of (M × N))
      (Y := TopCat.of (M × N')) (B := ({x} ×ˢ {y})ᶜ) (B' := ({x} ×ˢ {y'})ᶜ)
        (TopCat.ofHom G) (fun _ hp hp' ↦ hp (hxy hp')) =
      TopPair.ofSubsetMap (𝟙 (TopCat.of M) ⊗ₘ g')
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (fun _ h ↦ h) hgm) ≫
        (prodPairIso {x} {y'}).hom :=
    TopPair.hom_ext_of_fst _ (by
      simp only [TopPair.Hom.fst_comp, prodPairIso_hom_fst, TopPair.ofSubsetMap_fst]
      ext p
      -- `erw`: the ambient space of `TopPair.ofSubset` is `TopCat.of (M × N)` only after
      -- unfolding it, so `TopPair.ofSubsetMap_fst_apply` does not match syntactically.
      erw [TopPair.ofSubsetMap_fst_apply]
      exact hG p)
  rw [localHomologyMap_def, ← TopPair.singularHomologyMap_comp, hpair,
    TopPair.singularHomologyMap_comp]
  exact TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc _ _ _ _

open TopPair CartesianMonoidalCategory Set in
/-- **Naturality of the shuffle local cross product in the second factor.** For a continuous map
`g : N → N'` with `g ⁻¹' {y'} ⊆ {y}`, the shuffle local cross product of local classes of `M` at
`x` and of `N'` at `y'`, read as in
`TauCeti.singularHomologyMap_prodPairIso_shufflePair_eq_localHomologyCross`, after `g` on the second
factor, is the shuffle local cross product of the local classes of `M` at `x` and of `N` at `y`
followed by `id × g`. -/
private lemma singularHomologyMap_prodPairIso_shufflePair_naturality {M N N' : Type}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace N'] (x : M) {y : N} {y' : N'}
    (g : C(N, N')) (hg : MapsTo g ({y}ᶜ : Set N) ({y'}ᶜ : Set N')) (G : C(M × N, M × N'))
    (hG : ∀ p, G p = (p.1, g p.2))
    (hxy : G ⁻¹' (({x} : Set M) ×ˢ ({y'} : Set N')) ⊆ ({x} : Set M) ×ˢ ({y} : Set N))
    (q r : ℕ) :
    (𝟙 (((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularChainComplex
        (ModuleCat.of ℤ (ULift.{0} ℤ))).homology q) ⊗ₘ
      HomologicalComplex.homologyMap (TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (Y := TopCat.of N') (TopCat.ofHom g) hg) (𝟙_ (ModuleCat.{0} ℤ))) r) ≫
      HomologicalComplex.homologyCross
          ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularChainComplex
            (ModuleCat.of ℤ (ULift.{0} ℤ)))
          ((TopPair.ofSubset ({y'}ᶜ : Set (TopCat.of N'))).singularChainComplex
            (𝟙_ (ModuleCat.{0} ℤ))) q r (q + r) rfl ≫
        HomologicalComplex.homologyMap (TopCat.shufflePair (TopCat.of M) (TopCat.of N') {x}ᶜ
          {y'}ᶜ (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))) (q + r) ≫
        TopPair.singularHomologyCoefficientMap (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom
          (TopPair.ofSubset (fst (TopCat.of M) (TopCat.of N') ⁻¹' {x}ᶜ ∪
            snd (TopCat.of M) (TopCat.of N') ⁻¹' {y'}ᶜ)) (q + r) ≫
        TopPair.singularHomologyMap (prodPairIso {x} {y'}).hom (ModuleCat.of ℤ (ULift.{0} ℤ))
          (q + r) =
      (HomologicalComplex.homologyCross
           ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularChainComplex
             (ModuleCat.of ℤ (ULift.{0} ℤ)))
           ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).singularChainComplex
             (𝟙_ (ModuleCat.{0} ℤ))) q r (q + r) rfl ≫
         HomologicalComplex.homologyMap (TopCat.shufflePair (TopCat.of M) (TopCat.of N) {x}ᶜ
           {y}ᶜ (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))) (q + r) ≫
         TopPair.singularHomologyCoefficientMap (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom
           (TopPair.ofSubset (fst (TopCat.of M) (TopCat.of N) ⁻¹' {x}ᶜ ∪
             snd (TopCat.of M) (TopCat.of N) ⁻¹' {y}ᶜ)) (q + r) ≫
         TopPair.singularHomologyMap (prodPairIso {x} {y}).hom (ModuleCat.of ℤ (ULift.{0} ℤ))
           (q + r)) ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (G) hxy
          (q + r) := by
  let g' : TopCat.of N ⟶ TopCat.of N' := TopCat.ofHom g
  have hgm : MapsTo g' ({y}ᶜ : Set N) ({y'}ᶜ : Set (TopCat.of N')) := hg
  -- Naturality of the shuffle map and of the cross product of chain complexes.
  have hsh := TopCat.shufflePair_naturality (TopCat.of M) (TopCat.of N) {x}ᶜ {y}ᶜ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) (𝟙 (TopCat.of M)) (fun _ h ↦ h) g' hgm
  have hid : TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (fun _ h ↦ h) =
      𝟙 (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))) := TopPair.ofSubsetMap_id _
  rw [hid, TopPair.singularChainComplexMap_id] at hsh
  have hcr := HomologicalComplex.homologyCross_naturality
    (𝟙 ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularChainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))))
    (TopPair.singularChainComplexMap (TopPair.ofSubsetMap g' hgm) (𝟙_ (ModuleCat.{0} ℤ)))
    q r (q + r) rfl
  rw [HomologicalComplex.homologyMap_id] at hcr
  have hsh' : HomologicalComplex.tensorHom
      (𝟙 ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularChainComplex
        (ModuleCat.of ℤ (ULift.{0} ℤ))))
      (TopPair.singularChainComplexMap (TopPair.ofSubsetMap g' hgm) (𝟙_ (ModuleCat.{0} ℤ))) ≫
      TopCat.shufflePair (TopCat.of M) (TopCat.of N') {x}ᶜ {y'}ᶜ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) = _ := hsh
  have hmor := (hcr =≫ HomologicalComplex.homologyMap
      (TopCat.shufflePair (TopCat.of M) (TopCat.of N') {x}ᶜ {y'}ᶜ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))) (q + r))
  rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp, hsh',
    HomologicalComplex.homologyMap_comp] at hmor
  have hmor2 := hmor =≫ ((TopPair.ofSubset (fst (TopCat.of M) (TopCat.of N') ⁻¹' {x}ᶜ ∪
      snd (TopCat.of M) (TopCat.of N') ⁻¹' {y'}ᶜ)).singularHomologyCoefficientMap
        (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom (q + r) ≫
      TopPair.singularHomologyMap (prodPairIso {x} {y'}).hom (ModuleCat.of ℤ (ULift.{0} ℤ))
        (q + r))
  simp only [Category.assoc] at hmor2
  rw [singularHomologyMap_prodPairIso_comp_localHomologyMap x g hg G hG hxy] at hmor2
  simpa only [Category.assoc] using hmor2

open Set in
/-- The local cross product is natural in a map of the second factor: `id × g` carries the local
cross product of `u` and `v` to that of `u` and `g_* v`. -/
private lemma localHomologyMap_prodMap_id_localHomologyCross {M N N' : Type} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace N'] (x : M) {y : N} {y' : N'} (g : C(N, N'))
    (hg : g ⁻¹' {y'} ⊆ {y})
    (hxy : (ContinuousMap.id M).prodMap g ⁻¹' (({x} : Set M) ×ˢ ({y'} : Set N')) ⊆
      ({x} : Set M) ×ˢ ({y} : Set N)) {q r : ℕ}
    (u : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) q)
    (v : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) r) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ((ContinuousMap.id M).prodMap g) hxy (q + r)
        (localHomologyCross {x} {y} q r (u ⊗ₜ v)) =
      localHomologyCross {x} {y'} q r
        (u ⊗ₜ localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg r v) := by
  have hR := ConcreteCategory.congr_hom (localHomologyCross_comp_localHomologyMap
    (ContinuousMap.id M) g (S := {x}) (S' := {x}) subset_rfl hg q r hxy) (u ⊗ₜ v)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at hR
  have hidM : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M) (S := {x})
      (T := {x}) subset_rfl q = 𝟙 _ :=
    (localHomologyMap_id _ _ _).trans (localHomologyRestriction_refl _ _ _)
  rw [hidM, ModuleCat.id_apply] at hR
  exact hR

open Topology Set in
/-- A finite-dimensional real normed space `V` embeds openly into a Hausdorff space `Y` so that
every local class of `V` at `0` is carried to the image of an absolute class of `Y`. -/
private lemma exists_isOpenEmbedding_singularHomologyπ_eq (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {r : ℕ} (hV : Module.finrank ℝ V = r) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (χ : C(V, Y)), IsOpenEmbedding χ ∧
      ∃ hχ₀ : χ ⁻¹' {χ 0} ⊆ {0}, ∀ w : localHomology (A := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V) r,
        ∃ b, (TopPair.ofSubset ({χ 0}ᶜ : Set (TopCat.of Y))).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) r b =
          localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) χ hχ₀ r w := by
  obtain ⟨Y, _, _, χ, hχ, hex⟩ := exists_isOpenEmbedding_span_singularHomologyπ_uliftInt_eq_top V
  rw [hV] at hex
  obtain ⟨μ, hμ⟩ := hex
  refine ⟨Y, inferInstance, inferInstance, χ, hχ, by
    rw [← image_singleton, hχ.injective.preimage_image], fun w ↦ ?_⟩
  -- The local homology at `χ 0` is generated by the image of `μ`.
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hμ.ge (Submodule.mem_top
    (x := localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) χ _ r w)))
  exact ⟨c • μ, (map_zsmul _ c μ).trans ((int_smul_eq_zsmul _ c _).symm.trans hc)⟩

open TopPair CartesianMonoidalCategory Topology Set in
/-- **The two local cross products agree with a vector space fibre.** Let `x` be a point of a `T₁`
space `M` and `V` a real normed space of finite dimension `r`. For a class `a ∈ H_q(M; ℤ)` and
every local class `w ∈ H_r(V, V ∖ 0; ℤ)`, the shuffle cross product of the image of `a` in
`H_q(M, M ∖ x; ℤ)` with `w`, the latter read with the unit coefficients `ℤ`, read in `ULift ℤ`
through the right unitor and in the local homology of `M × V` along `{x} × {0}` through
`TauCeti.prodPairIso`, is their cubical local cross product `TauCeti.localHomologyCross`. -/
theorem singularHomologyMap_prodPairIso_shufflePair_eq_localHomologyCross_zero {M V : Type}
    [TopologicalSpace M] [T1Space M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (x : M) {q r : ℕ} (hV : Module.finrank ℝ V = r)
    (a : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) q :
      ModuleCat.{0} ℤ))
    (w : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set V)
      r) :
    TopPair.singularHomologyMap (prodPairIso {x} {0}).hom (ModuleCat.of ℤ (ULift.{0} ℤ))
        (q + r)
        ((TopPair.ofSubset (fst (TopCat.of M) (TopCat.of V) ⁻¹' {x}ᶜ ∪
            snd (TopCat.of M) (TopCat.of V) ⁻¹' {0}ᶜ)).singularHomologyCoefficientMap
          (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom (q + r)
          (HomologicalComplex.homologyMap (TopCat.shufflePair (TopCat.of M) (TopCat.of V) {x}ᶜ
              {0}ᶜ (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))) (q + r)
            (HomologicalComplex.homologyCross
              ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularChainComplex
                (ModuleCat.of ℤ (ULift.{0} ℤ)))
              ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))).singularChainComplex
                (𝟙_ (ModuleCat.{0} ℤ))) q r (q + r) rfl
              ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
                  (ModuleCat.of ℤ (ULift.{0} ℤ)) q a ⊗ₜ
                (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))).singularHomologyCoefficientMap
                  integralCoeffIso.hom r w)))) =
      localHomologyCross {x} {0} q r
        ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) q a ⊗ₜ w) := by
  -- Read the fibre in a Hausdorff space `Y` through an open embedding `χ`, carrying `w` to the
  -- image of an absolute class `b`.
  obtain ⟨Y, _, _, χ, hχ, hχ₀, hex⟩ := exists_isOpenEmbedding_singularHomologyπ_eq V hV
  set y₀ := χ 0
  obtain ⟨b, hb⟩ := hex w
  -- The product `id × χ` is injective on the local homology at `(x, 0)`.
  let g := (ContinuousMap.id M).prodMap χ
  have hg : IsOpenEmbedding g := IsOpenEmbedding.id.prodMap hχ
  have hgpre : g ⁻¹' ({x} ×ˢ {y₀}) = {x} ×ˢ {0} := by
    ext ⟨m, v⟩
    simp only [mem_preimage, mem_prod, mem_singleton_iff]
    exact and_congr Iff.rfl hχ.injective.eq_iff
  have hgiso := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg hgpre
    ((isClosed_singleton.prod isClosed_singleton)) (by
      rw [singleton_prod_singleton, singleton_subset_iff]; exact ⟨(x, 0), rfl⟩) (q + r)
  apply (ConcreteCategory.bijective_of_isIso
    (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hgpre.subset (q + r))).1
  -- The cubical side: `id × χ` carries the local cross product with `w` to the one with `χ_* w`.
  have hR := localHomologyMap_prodMap_id_localHomologyCross x χ hχ₀ hgpre.subset
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) q a) w
  rw [← hb] at hR
  refine Eq.trans ?_ ((singularHomologyMap_prodPairIso_shufflePair_eq_localHomologyCross {x} {y₀} a
    b).trans hR.symm)
  -- The simplicial side: the same naturality, through the shuffle map of the product of pairs.
  have hχm : MapsTo χ ({0}ᶜ : Set V) ({y₀}ᶜ : Set Y) := fun v hv hv' ↦ hv (hχ₀ hv')
  have hP := ConcreteCategory.congr_hom (singularHomologyMap_prodPairIso_shufflePair_naturality x
    χ hχm g (fun _ ↦ rfl) hgpre.subset q r)
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) q a ⊗ₜ
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))).singularHomologyCoefficientMap
        integralCoeffIso.hom r w)
  -- The image of `w` under `χ`, read with coefficients `ℤ`, is that of the absolute class `b`.
  have hw : HomologicalComplex.homologyMap (TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap (Y := TopCat.of Y) (TopCat.ofHom χ) hχm) (𝟙_ (ModuleCat.{0} ℤ))) r
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))).singularHomologyCoefficientMap
        integralCoeffIso.hom r w) =
      (TopPair.ofSubset ({y₀}ᶜ : Set (TopCat.of Y))).singularHomologyCoefficientMap
        integralCoeffIso.hom r
        ((TopPair.ofSubset ({y₀}ᶜ : Set (TopCat.of Y))).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) r b) := by
    rw [hb, localHomologyMap_def]
    exact (ConcreteCategory.congr_hom (singularHomologyMap_singularHomologyCoefficientMap
      integralCoeffIso.hom (TopPair.ofSubsetMap (TopCat.ofHom χ) hχm) r) w).symm
  rw [← hw]
  exact hP.symm

end TauCeti
