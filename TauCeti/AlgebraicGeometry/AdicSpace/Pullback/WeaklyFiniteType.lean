/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.PlusWeaklyFiniteType
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Cover
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.OpenImmersion

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Points
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Sheafy
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.RingTheory.Huber.TensorProduct.TopologicallyFiniteType
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Cancel

/-!
# Existence and base-change stability of fibre products of adic spaces

In the category `(Adic)` of adic spaces (`TauCeti.AdicSpace`), fibre products do not exist in full
generality because completed tensor products of sheafy Huber rings need not be sheafy. Following
Huber (1994, Proposition 3.7; 1996, Proposition 1.2.2(b) and Corollary 1.2.3) and Wedhorn
(§8.6, Theorem 8.56 and Remark 8.57(1)), this file establishes the existence of the fibre product
`X ×_S Y` and its base-change stability whenever one morphism is locally of weakly finite type
(`TauCeti.AdicSpace.LocallyOfWeaklyFiniteType`), the other morphism is adic
(`TauCeti.AdicSpace.IsAdic`), and the adic factor is locally stably sheafy
(`TauCeti.AdicSpace.IsLocallyStablySheafy` — for instance, any locally noetherian analytic adic
space).

## Existence

1. **Open subspaces and open-immersion pullbacks**: an open `U` of an adic space `X` restricts to an
   adic space `X.restrict U` with canonical open immersion `X.ofRestrict U : X.restrict U ⟶ X`, and
   open immersions admit pullbacks along arbitrary morphisms in `AdicSpace`
   (`TauCeti.AdicSpace.isPullback_restrictPreimage`,
   `TauCeti.AdicSpace.hasPullback_of_isOpenImmersion_left`, from
   `TauCeti.AlgebraicGeometry.AdicSpace.Pullback.OpenImmersion`).
2. **Global gluing**: given `f : X ⟶ S` locally of weakly finite type and `g : Y ⟶ S` adic with `Y`
   locally stably sheafy, `X` is covered by complete Hausdorff affinoid charts `(U_x, V_x)` of `f`
   (`LocallyOfWeaklyFiniteType.exists_complete_chart`). Since fibre products in `AdicSpace` are
   local on the source (`hasPullback_of_cover`), existence reduces to each chart `U_x ⟶ V_x` after
   base-changing `g` to `g⁻¹(V_x)` (`IsPullback.paste_vert`). Covering `g⁻¹(V_x)` by stably sheafy
   open affinoids `W_y` and applying `hasPullback_of_cover` in the symmetric variable reduces to
   the affinoid completed tensor product `Spa((C, C⁺) ⊗̂_A (B, B⁺))`
   (`isPullback_ofPresentation_completedTensor`,
   `isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_right`).

## Base-change stability

Given *any* pullback square `IsPullback p q f g` in `AdicSpace` with `f : X ⟶ S` chart-locally `Q`,
`g : Y ⟶ S` adic, and `Y` locally stably sheafy, around any point `z` of `Z` one chooses a complete
chart `U ⊆ X`, `V ⊆ S` of `f` at `p(z)` and a stably sheafy affinoid open `W ⊆ g⁻¹(V)` of `Y` at
`q(z)`. Both `Z|_{p⁻¹(U) ∩ q⁻¹(W)}` (`isPullback_restrict_inf_of_isPullback`) and
`Spa((C, C⁺) ⊗̂_A (B, B⁺))` are pullbacks of the restricted cospan `(X|_U ⟶ S, Y|_W ⟶ S)`, so
uniqueness of pullbacks (`IsPullback.isoIsPullback`) identifies `q` locally with `Spa(inr)`. From
the ring- and pair-level base-change theorems
(`TauCeti.Huber.CompletedTensor.isTopologicallyFiniteType_inr`,
`TauCeti.Huber.Pair.completedTensor.isPlusWeaklyFiniteType_inr`,
`TauCeti.Huber.Pair.completedTensor.isTopologicallyFiniteType_inr`), this yields base-change
stability of:

* `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType`,
* `TauCeti.AdicSpace.LocallyOfPlusWeaklyFiniteType`, and
* `TauCeti.AdicSpace.LocallyOfFiniteType` (along adic base change).

Base-change stability of `TauCeti.AdicSpace.IsAdic` along morphisms locally of weakly finite type
then follows directly from `LocallyOfWeaklyFiniteType.of_isPullback` via composition
(`IsAdic.isMultiplicative`) and cancellation (`IsAdic.of_comp`). Permanence of
`TauCeti.AdicSpace.IsLocallyStablySheafy`, `TauCeti.AdicSpace.IsLocallyNoetherian`, and
`TauCeti.AdicSpace.IsLocallyHuberStandard` on the fibre product likewise follows immediately from
`LocallyOfWeaklyFiniteType.of_isPullback`.

The same charts give base-change stability of `TauCeti.AdicSpace.QuasiCompact` for morphisms
locally of weakly finite type. It suffices to show that `q⁻¹(W)` is quasi-compact for the stably
sheafy affinoid opens `W` of `Y` mapped by `g` into a complete affinoid open `V` of `S`. The
preimage `f⁻¹(V)` is quasi-compact, so it is covered by finitely many charts `U_i` of `f` over
rational subsets `V_i ⊆ V` (`exists_openImmersion_over_rationalLocalization_of_chartLocally`).
Since `g` is a locally spectral map, `W ∩ g⁻¹(V_i)` is a quasi-compact open subset of `W`, hence a
finite union of stably sheafy affinoid opens `W_ij`, and `q⁻¹(W)` is the finite union of the
quasi-compact affinoid charts `p⁻¹(U_i) ∩ q⁻¹(W_ij) ≅ Spa((C_i, C_i⁺) ⊗̂_{A_i} (B_ij, B_ij⁺))`.

## Points

On the same charts, the underlying map `|Z| → |X| ×_{|S|} |Y|` is surjective: points `x ∈ U` and
`y ∈ W` with `f(x) = g(y)` are points of `Spa(C, C⁺)` and `Spa(B, B⁺)` with a common image in
`Spa(A, A⁺)`, so they lift to a point of `Spa((C, C⁺) ⊗̂_A (B, B⁺))`
(`TauCeti.ValuationSpectrum.exists_spaPoint_completedTensor`), whose image in `Z` under the
morphism induced by the affinoid pullback square lies over `x` and `y`. The lift need not be unique.

## Main results

* `TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`,
  `TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_right`: existence of `X ×_S Y` in
  `AdicSpace`, together with specializations to `+`weakly finite type, finite type, analytic bases,
  and locally noetherian analytic factors.
* `TauCeti.AdicSpace.hasPullback_self_of_locallyOfWeaklyFiniteType`: existence of the self-product
  `X ×_S X` of a morphism locally of weakly finite type out of a locally stably sheafy space.
* `TauCeti.AdicSpace.hasPullback_snd_comp`, `TauCeti.AdicSpace.hasPullback_fst_comp`: existence of
  the iterated fibre products `(X ×_S Y) ×_S Z` and `X ×_S (Y ×_S Z)`.
* `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.of_isPullback`,
  `TauCeti.AdicSpace.LocallyOfPlusWeaklyFiniteType.of_isPullback`,
  `TauCeti.AdicSpace.locallyOfFiniteType_of_isPullback`,
  `TauCeti.AdicSpace.IsAdic.of_isPullback_of_locallyOfWeaklyFiniteType`: base-change stability on
  arbitrary pullback squares (and `pullback.fst` / `pullback.snd` corollaries).
* `TauCeti.AdicSpace.QuasiCompact.of_isPullback`: base-change stability of quasi-compactness for
  morphisms locally of weakly finite type along adic morphisms from locally stably sheafy spaces
  (and `pullback.fst` / `pullback.snd` corollaries).
* `TauCeti.AdicSpace.IsLocallyStablySheafy.of_isPullback_of_locallyOfWeaklyFiniteType`,
  `TauCeti.AdicSpace.IsLocallyNoetherian.of_isPullback_of_locallyOfWeaklyFiniteType`,
  `TauCeti.AdicSpace.IsLocallyHuberStandard.of_isPullback_of_locallyOfWeaklyFiniteType`: permanence
  of local sheafiness and finiteness properties on fibre products.
* `TauCeti.AdicSpace.range_hom_base_of_isPullback`: the image of the base change is the preimage
  of the original image under the adic morphism.
* `TauCeti.AdicSpace.surjective_hom_base_of_isPullback`: base change along adic morphisms from
  locally stably sheafy spaces preserves surjectivity on points of morphisms
  locally of weakly finite type.
* `TauCeti.AdicSpace.exists_pullback_point`: every pair of points of `X` and `Y` with a common image
  in `S` lifts to a point of the fibre product.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §3, Proposition 3.7 and Lemma 3.9(i).
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.2, Proposition 1.2.2 and Corollary 1.2.3.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.6, Definition 8.54,
  Theorem 8.56, and Remark 8.57(1).
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum

universe u

/-! ### Affinoid chart and completed-tensor pullback helpers -/

section Helpers

/-- Lift a `PreAdicSpace` affinoid chart equation for `f : X ⟶ S` to an `AdicSpace` factorization
through `comapOfPresentation`. -/
private theorem ofRestrict_comp_eq_comapOfPresentation {X S : AdicSpace.{u}} {f : X ⟶ S}
    {U : Opens X.obj} {V : Opens S.obj}
    {A C : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
    {SA : Pair A} {UC : Pair C} (PA : PairOfDefinition A) (PC : PairOfDefinition C)
    (hPA : PA.ringOfDefinition ≤ SA.plus) (hPC : PC.ringOfDefinition ≤ UC.plus)
    (hsheafA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa SA.plus))
      (presentationLimitPresheaf PA SA.plus))
    (hsheafC : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa UC.plus))
      (presentationLimitPresheaf PC UC.plus))
    (φ : Pair.Hom SA UC)
    (eU₀ : X.obj.restrict U.isOpenEmbedding ≅
      presentationLimitPreAdicSpace PC UC.plus UC.isRingOfIntegralElements.isPowerBounded_of_mem
        hPC)
    (eV₀ : S.obj.restrict V.isOpenEmbedding ≅
      presentationLimitPreAdicSpace PA SA.plus SA.isRingOfIntegralElements.isPowerBounded_of_mem
        hPA)
    (hfac : X.obj.ofRestrict U.isOpenEmbedding ≫ f.hom =
      eU₀.hom ≫ presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom
        φ.map_mem_plus SA.isRingOfIntegralElements.isPowerBounded_of_mem
        UC.isRingOfIntegralElements.isPowerBounded_of_mem hPA hPC hsheafC ≫
        eV₀.inv ≫ S.obj.ofRestrict V.isOpenEmbedding) :
    X.ofRestrict U ≫ f =
      (ObjectProperty.isoMk PreAdicSpace.isAdic eU₀).hom ≫
        comapOfPresentation SA PA hPA hsheafA UC PC hPC hsheafC φ ≫
        (ObjectProperty.isoMk PreAdicSpace.isAdic eV₀).inv ≫ S.ofRestrict V := by
  ext1
  rw [ObjectProperty.FullSubcategory.comp_hom, ofRestrict_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_hom, ObjectProperty.isoMk_inv,
    ofRestrict_hom, comapOfPresentation_eq_homMk_presentationLimitPreAdicSpaceComap,
    ObjectProperty.homMk_hom]
  exact hfac

/-- Project an `AdicSpace` factorization through `comapOfPresentation` back to the underlying
`PreAdicSpace` chart equation consumed by `chartLocally`. -/
private theorem ofRestrict_comp_hom_of_comapOfPresentation {Z Y : AdicSpace.{u}} {q : Z ⟶ Y}
    {O : Opens Z.obj} {W : Opens Y.obj}
    {B E : Type u}
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsHuberRing E]
    {TB : Pair B} {WE : Pair E} (PB : PairOfDefinition B) (PE : PairOfDefinition E)
    (hPB : PB.ringOfDefinition ≤ TB.plus) (hPE : PE.ringOfDefinition ≤ WE.plus)
    (hsheafB : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa TB.plus))
      (presentationLimitPresheaf PB TB.plus))
    (hsheafE : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa WE.plus))
      (presentationLimitPresheaf PE WE.plus))
    (ψ : Pair.Hom TB WE)
    (eO : Z.restrict O ≅ ofPresentation WE PE hPE hsheafE)
    (eW₀ : Y.obj.restrict W.isOpenEmbedding ≅
      presentationLimitPreAdicSpace PB TB.plus TB.isRingOfIntegralElements.isPowerBounded_of_mem
        hPB)
    (heO : Z.ofRestrict O ≫ q =
      eO.hom ≫ comapOfPresentation TB PB hPB hsheafB WE PE hPE hsheafE ψ ≫
        (ObjectProperty.isoMk PreAdicSpace.isAdic eW₀).inv ≫ Y.ofRestrict W) :
    Z.obj.ofRestrict O.isOpenEmbedding ≫ q.hom =
      ((ObjectProperty.ι PreAdicSpace.isAdic).mapIso eO).hom ≫
        presentationLimitPreAdicSpaceComap ψ.toRingHom ψ.continuous_toRingHom ψ.map_mem_plus
          TB.isRingOfIntegralElements.isPowerBounded_of_mem
          WE.isRingOfIntegralElements.isPowerBounded_of_mem hPB hPE hsheafE ≫
        eW₀.inv ≫ Y.obj.ofRestrict W.isOpenEmbedding := by
  have h := congrArg InducedCategory.Hom.hom heO
  rwa [ObjectProperty.FullSubcategory.comp_hom, ofRestrict_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_inv, ofRestrict_hom,
    comapOfPresentation_eq_homMk_presentationLimitPreAdicSpaceComap,
    ObjectProperty.homMk_hom] at h

/-- Transport the restriction `g|_W : W ⟶ V` of an adic morphism `g : Y ⟶ S` (for opens
`W ⊆ g⁻¹(V)`) along isomorphisms `Y|_W ≅ Y'` and `S|_V ≅ S'`: the result is adic and, composed with
the open inclusion of `V`, recovers `g` on `W`. -/
private theorem isAdic_liftRestrict_conj {Y S Y' S' : AdicSpace.{u}} {g : Y ⟶ S} (hg : IsAdic g)
    {W : Opens Y.obj} {V : Opens S.obj} (hWV : W ≤ (Opens.map g.hom.base).obj V)
    (eW : Y.restrict W ≅ Y') (eV : S.restrict V ≅ S') :
    IsAdic (eW.inv ≫ liftRestrict g hWV ≫ eV.hom) ∧
      eW.hom ≫ (eW.inv ≫ liftRestrict g hWV ≫ eV.hom) ≫ eV.inv ≫ S.ofRestrict V =
        Y.ofRestrict W ≫ g := by
  refine ⟨IsAdic.isMultiplicative.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (IsAdic.isMultiplicative.comp_mem _ _ (IsAdic.of_comp (g := S.ofRestrict V) ?_)
      (MorphismProperty.of_isIso _ _)), ?_⟩
  · rw [liftRestrict_ofRestrict]
    exact IsAdic.isMultiplicative.comp_mem _ _ (IsAdic.of_isOpenImmersion _) hg
  · simp only [Category.assoc, Iso.hom_inv_id_assoc, liftRestrict_ofRestrict]

/-- Core affinoid pullback construction: given `φ : (A, A⁺) → (C, C⁺)` with `A → C` topologically of
finite type and an adic morphism `g₀ : Spa(B, B⁺) ⟶ Spa(A, A⁺)` with `B` stably sheafy (all three
rings complete and Hausdorff), `g₀` comes from an adic Huber-pair morphism `ψ : (A, A⁺) → (B, B⁺)`
and `Spa((C, C⁺) ⊗̂_A (B, B⁺))` forms a pullback square of `(Spa(φ), g₀)` in `AdicSpace`. Moreover,
points of `Spa(C, C⁺)` and `Spa(B, B⁺)` with a common image in `Spa(A, A⁺)` lift to a point of
`Spa((C, C⁺) ⊗̂_A (B, B⁺))` (Huber 1994, Lemma 3.9(i)). -/
private theorem exists_completedTensor_isPullback_of_isStablySheafyRing
    {A B C : Type u}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsHuberRing A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [CompleteSpace B] [T2Space B] [IsHuberRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [CompleteSpace C] [T2Space C] [IsHuberRing C]
    {SA : Pair A} {TB : Pair B} {UC : Pair C}
    (PA : PairOfDefinition A) (PB : PairOfDefinition B) (PC : PairOfDefinition C)
    (hPA : PA.ringOfDefinition ≤ SA.plus) (hPB : PB.ringOfDefinition ≤ TB.plus)
    (hPC : PC.ringOfDefinition ≤ UC.plus)
    (hsheafA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa SA.plus))
      (presentationLimitPresheaf PA SA.plus))
    (hsheafB : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa TB.plus))
      (presentationLimitPresheaf PB TB.plus))
    (hsheafC : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa UC.plus))
      (presentationLimitPresheaf PC UC.plus))
    (hB : IsStablySheafyRing.{u, u} B)
    (φ : Pair.Hom SA UC) (hφ : IsTopologicallyFiniteType φ.toRingHom)
    (g₀ : ofPresentation TB PB hPB hsheafB ⟶ ofPresentation SA PA hPA hsheafA)
    (hg₀ : IsAdic g₀) :
    ∃ (_ : Algebra A C) (_ : Algebra A B)
      (_ : IsAdicHom (algebraMap A C)) (_ : IsAdicHom (algebraMap A B))
      (_ : SA.plus ≤ TB.plus.comap (algebraMap A B))
      (_ : φ.toRingHom = algebraMap A C)
      (PE : PairOfDefinition (CompletedTensor A C B))
      (hPE : PE.ringOfDefinition ≤ (UC.completedTensor A TB).plus)
      (hsheafE : Presheaf.IsSheaf
        (Opens.grothendieckTopology ↥(spa (UC.completedTensor A TB).plus))
        (presentationLimitPresheaf PE (UC.completedTensor A TB).plus)),
      IsPullback
        (comapOfPresentation UC PC hPC hsheafC (UC.completedTensor A TB) PE hPE hsheafE
          (Pair.completedTensor.inl A UC TB))
        (comapOfPresentation TB PB hPB hsheafB (UC.completedTensor A TB) PE hPE hsheafE
          (Pair.completedTensor.inr A UC TB))
        (comapOfPresentation SA PA hPA hsheafA UC PC hPC hsheafC φ)
        g₀ ∧
      ∀ (a : spa UC.plus) (b : spa TB.plus),
        (comapOfPresentation SA PA hPA hsheafA UC PC hPC hsheafC φ).hom.base a = g₀.hom.base b →
        ∃ z : (ofPresentation (UC.completedTensor A TB) PE hPE hsheafE).obj,
          (comapOfPresentation UC PC hPC hsheafC (UC.completedTensor A TB) PE hPE hsheafE
            (Pair.completedTensor.inl A UC TB)).hom.base z = a ∧
          (comapOfPresentation TB PB hPB hsheafB (UC.completedTensor A TB) PE hPE hsheafE
            (Pair.completedTensor.inr A UC TB)).hom.base z = b := by
  let ψ : Pair.Hom SA TB := ofPresentationHomEquiv SA PA hPA hsheafA TB PB hPB hsheafB g₀
  have hψeq : comapOfPresentation SA PA hPA hsheafA TB PB hPB hsheafB ψ = g₀ := by
    rw [← ofPresentationHomEquiv_symm_apply]
    exact (ofPresentationHomEquiv SA PA hPA hsheafA TB PB hPB hsheafB).symm_apply_apply g₀
  have hψadic : IsAdicHom ψ.toRingHom :=
    (isAdic_comapOfPresentation_iff SA PA hPA hsheafA TB PB hPB hsheafB ψ).mp (hψeq ▸ hg₀)
  let _ : Algebra A C := φ.toRingHom.toAlgebra
  let _ : Algebra A B := ψ.toRingHom.toAlgebra
  have hAC : algebraMap A C = φ.toRingHom := RingHom.algebraMap_toAlgebra φ.toRingHom
  have hAB : algebraMap A B = ψ.toRingHom := RingHom.algebraMap_toAlgebra ψ.toRingHom
  have hACadic : IsAdicHom (algebraMap A C) := hAC ▸ hφ.isAdicHom
  have hABadic : IsAdicHom (algebraMap A B) := hAB ▸ hψadic
  have hsheafE_all : IsSheafyForEveryPresentation (UC.completedTensor A TB).plus :=
    isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_right UC TB hB (hAC ▸ hφ)
  obtain ⟨PE, hPE, hsheafE⟩ := hsheafE_all.exists_compatible_isSheaf
  have hplus : SA.plus ≤ TB.plus.comap (algebraMap A B) := fun a ha ↦ by
    rw [Subring.mem_comap, hAB]
    exact ψ.map_mem_plus a ha
  refine ⟨inferInstance, inferInstance, hACadic, hABadic, hplus, hAC.symm, PE, hPE, hsheafE,
    ?_, ?_⟩
  · rw [← hψeq]
    exact isPullback_ofPresentation_completedTensor PA PC PB PE hPA hPC hPB hPE
      hsheafA hsheafC hsheafB hsheafE φ ψ hAC.symm hAB.symm
  · intro a b hab
    rw [← hψeq] at hab
    have hab' := congrArg Subtype.val
      ((comapOfPresentation_base_apply SA PA hPA hsheafA UC PC hPC hsheafC φ a).symm.trans
        (hab.trans (comapOfPresentation_base_apply SA PA hPA hsheafA TB PB hPB hsheafB ψ b)))
    rw [Pair.Hom.spaComap_val, Pair.Hom.spaComap_val, ← hAC, ← hAB] at hab'
    obtain ⟨z, hz₁, hz₂⟩ := ValuationSpectrum.exists_spaPoint_completedTensor A UC TB a b hab'
    refine ⟨z, (comapOfPresentation_base_apply _ _ _ _ _ _ _ _ _ z).trans (Subtype.ext ?_),
      (comapOfPresentation_base_apply _ _ _ _ _ _ _ _ _ z).trans (Subtype.ext ?_)⟩
    · rw [Pair.Hom.spaComap_val, Pair.completedTensor.toRingHom_inl, hz₁]
    · rw [Pair.Hom.spaComap_val, Pair.completedTensor.toRingHom_inr, hz₂]

end Helpers

/-! ### Existence of fibre products of adic spaces -/

section Existence

/-- Local existence step: the fibre product of an explicit complete Hausdorff affinoid morphism
`Spa(C, C⁺) ⟶ Spa(A, A⁺)` (with `A → C` topologically of finite type) along any adic morphism
`g : Y ⟶ Spa(A, A⁺)` out of a locally stably sheafy adic space `Y` exists in `AdicSpace`. -/
private theorem hasPullback_comapOfPresentation_of_isLocallyStablySheafy
    {A C : Type u}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsHuberRing A]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [CompleteSpace C] [T2Space C] [IsHuberRing C]
    {SA : Pair A} {UC : Pair C} (PA : PairOfDefinition A) (PC : PairOfDefinition C)
    (hPA : PA.ringOfDefinition ≤ SA.plus) (hPC : PC.ringOfDefinition ≤ UC.plus)
    (hsheafA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa SA.plus))
      (presentationLimitPresheaf PA SA.plus))
    (hsheafC : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa UC.plus))
      (presentationLimitPresheaf PC UC.plus))
    (φ : Pair.Hom SA UC) (hφ : IsTopologicallyFiniteType φ.toRingHom)
    {Y : AdicSpace.{u}} (g : Y ⟶ ofPresentation SA PA hPA hsheafA)
    (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) :
    HasPullback (comapOfPresentation SA PA hPA hsheafA UC PC hPC hsheafC φ) g := by
  let f₀ := comapOfPresentation SA PA hPA hsheafA UC PC hPC hsheafC φ
  suffices HasPullback g f₀ from hasPullback_symmetry g f₀
  choose W hW hyW using isLocallyStablySheafy_iff.mp hY
  have hpb (y : Y.obj) : HasPullback (Y.ofRestrict (W y) ≫ g) f₀ := by
    obtain ⟨B, _, _, _, _, _, _, _, hB, TB, PB, hPB, ⟨eW₀⟩⟩ :=
      (isStablySheafyAffinoid_iff _).mp ((mem_propOpens_iff _).mp (hW y))
    have hsheafB :=
      isSheaf_presentationLimitPresheaf_of_isSheafyRing PB TB.isRingOfIntegralElements hPB
        hB.isSheafyRing
    let eW : Y.restrict (W y) ≅ ofPresentation TB PB hPB hsheafB :=
      ObjectProperty.isoMk PreAdicSpace.isAdic eW₀
    let g_y : ofPresentation TB PB hPB hsheafB ⟶ ofPresentation SA PA hPA hsheafA :=
      eW.inv ≫ Y.ofRestrict (W y) ≫ g
    have hg_y : IsAdic g_y :=
      IsAdic.isMultiplicative.comp_mem eW.inv _ (MorphismProperty.of_isIso _ _)
        (IsAdic.isMultiplicative.comp_mem _ _ (IsAdic.of_isOpenImmersion _) hg)
    obtain ⟨_, _, _, _, _, _, _, _, _, hpull₀, -⟩ :=
      exists_completedTensor_isPullback_of_isStablySheafyRing PA PB PC hPA hPB hPC
        hsheafA hsheafB hsheafC hB φ hφ g_y hg_y
    have heq : eW.hom ≫ g_y = Y.ofRestrict (W y) ≫ g := by
      simp only [g_y, Iso.hom_inv_id_assoc]
    rw [← heq]
    exact (HasPullback.comp_left_left_iff_of_isIso eW.hom).mpr hpull₀.flip.hasPullback
  exact hasPullback_of_cover g f₀ (fun y ↦ Y.ofRestrict (W y))
    fun y ↦ ⟨y, ⟨y, hyW y⟩, ofRestrict_base_apply Y (W y) ⟨y, hyW y⟩⟩

variable {X Y S : AdicSpace.{u}}

/-- **Existence of fibre products of adic spaces in the adic case** (Huber 1994, Proposition 3.7;
Huber 1996, Proposition 1.2.2(b); Wedhorn, Theorem 8.56): if `f : X ⟶ S` is locally of weakly finite
type, `g : Y ⟶ S` is adic, and `Y` is locally stably sheafy, then the fibre product `X ×_S Y` exists
in the category `AdicSpace`. -/
theorem hasPullback_of_locallyOfWeaklyFiniteType_left {f : X ⟶ S} {g : Y ⟶ S}
    (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) :
    HasPullback f g := by
  choose U hxU V _ rest using fun x : X.obj ↦ hf.exists_complete_chart x
  have hpb (x : X.obj) : HasPullback (X.ofRestrict (U x) ≫ f) g := by
    obtain ⟨A, _, _, _, _, _, _, _, SA, PA, hPA, C, _, _, _, _, _, _, _, UC, PC, hPC,
      φ, hφ, hsheafC, eU₀, eV₀, hfac⟩ := rest x
    have hsheafA := isSheaf_of_restrict_iso PA hPA eV₀
    let eU : X.restrict (U x) ≅ ofPresentation UC PC hPC hsheafC :=
      ObjectProperty.isoMk PreAdicSpace.isAdic eU₀
    let eV : S.restrict (V x) ≅ ofPresentation SA PA hPA hsheafA :=
      ObjectProperty.isoMk PreAdicSpace.isAdic eV₀
    let f₀ := comapOfPresentation SA PA hPA hsheafA UC PC hPC hsheafC φ
    let f_x : X.restrict (U x) ⟶ S.restrict (V x) := eU.hom ≫ f₀ ≫ eV.inv
    have hfac' : X.ofRestrict (U x) ≫ f = f_x ≫ S.ofRestrict (V x) := by
      simpa only [f_x, f₀, eU, eV, Category.assoc] using
        ofRestrict_comp_eq_comapOfPresentation PA PC hPA hPC hsheafA hsheafC φ eU₀ eV₀ hfac
    let Y' := Y.restrict ((Opens.map g.hom.base).obj (V x))
    let g_x : Y' ⟶ S.restrict (V x) := restrictPreimage g (V x)
    have hY' : Y'.IsLocallyStablySheafy := hY.of_isOpenImmersion (Y.ofRestrict _)
    have hg_x : IsAdic g_x := by
      refine IsAdic.of_comp (g := S.ofRestrict (V x)) ?_
      rw [restrictPreimage_ofRestrict]
      exact IsAdic.isMultiplicative.comp_mem _ _ (IsAdic.of_isOpenImmersion _) hg
    have hg_x_eV : IsAdic (g_x ≫ eV.hom) :=
      IsAdic.isMultiplicative.comp_mem _ _ hg_x (MorphismProperty.of_isIso _ _)
    have hpb₀ : HasPullback f₀ (g_x ≫ eV.hom) :=
      hasPullback_comapOfPresentation_of_isLocallyStablySheafy PA PC hPA hPC hsheafA hsheafC φ hφ
        (g_x ≫ eV.hom) hg_x_eV hY'
    have hpb₁ : HasPullback (f₀ ≫ eV.inv) g_x := by
      rw [HasPullback.comp_left_right_iff_of_isIso eV.inv]
      simpa using hpb₀
    have hpb₂ : HasPullback f_x g_x :=
      (HasPullback.comp_left_left_iff_of_isIso eU.hom).mpr hpb₁
    rw [hfac']
    exact ((IsPullback.of_hasPullback f_x g_x).paste_vert
      (isPullback_restrictPreimage g (V x))).hasPullback
  exact hasPullback_of_cover f g (fun x ↦ X.ofRestrict (U x))
    fun x ↦ ⟨x, ⟨x, hxU x⟩, ofRestrict_base_apply X (U x) ⟨x, hxU x⟩⟩

/-- **Symmetric form of `hasPullback_of_locallyOfWeaklyFiniteType_left`**: if `f : X ⟶ S` is adic,
`g : Y ⟶ S` is locally of weakly finite type, and `X` is locally stably sheafy, then `X ×_S Y`
exists in `AdicSpace`. -/
theorem hasPullback_of_locallyOfWeaklyFiniteType_right {f : X ⟶ S} {g : Y ⟶ S}
    (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g) (hX : X.IsLocallyStablySheafy) :
    HasPullback f g :=
  have := hasPullback_of_locallyOfWeaklyFiniteType_left hg hf hX
  hasPullback_symmetry g f

/-- **The self-product of a morphism locally of weakly finite type exists.** If `f : X ⟶ S` is
locally of weakly finite type and `X` is locally stably sheafy, then `X ×_S X` exists in
`AdicSpace` (Huber 1996, Proposition 1.2.2(b)), since `f` is adic. -/
theorem hasPullback_self_of_locallyOfWeaklyFiniteType {f : X ⟶ S}
    (hf : LocallyOfWeaklyFiniteType f) (hX : X.IsLocallyStablySheafy) : HasPullback f f :=
  hasPullback_of_locallyOfWeaklyFiniteType_left hf hf.isAdic hX

/-- Existence of `X ×_S Y` when `f` is locally of +weakly finite type, `g` is adic, and `Y` is
locally stably sheafy. -/
theorem hasPullback_of_locallyOfPlusWeaklyFiniteType_left {f : X ⟶ S} {g : Y ⟶ S}
    (hf : LocallyOfPlusWeaklyFiniteType f) (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) :
    HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_left hf.locallyOfWeaklyFiniteType hg hY

/-- Existence of `X ×_S Y` when `f` is adic, `g` is locally of +weakly finite type, and `X` is
locally stably sheafy. -/
theorem hasPullback_of_locallyOfPlusWeaklyFiniteType_right {f : X ⟶ S} {g : Y ⟶ S}
    (hf : IsAdic f) (hg : LocallyOfPlusWeaklyFiniteType g) (hX : X.IsLocallyStablySheafy) :
    HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_right hf hg.locallyOfWeaklyFiniteType hX

/-- Existence of `X ×_S Y` when `f` is locally of finite type, `g` is adic, and `Y` is locally
stably sheafy. -/
theorem hasPullback_of_locallyOfFiniteType_left {f : X ⟶ S} {g : Y ⟶ S}
    (hf : LocallyOfFiniteType f) (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) :
    HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_left hf.locallyOfWeaklyFiniteType hg hY

/-- Existence of `X ×_S Y` when `f` is adic, `g` is locally of finite type, and `X` is locally
stably sheafy. -/
theorem hasPullback_of_locallyOfFiniteType_right {f : X ⟶ S} {g : Y ⟶ S}
    (hf : IsAdic f) (hg : LocallyOfFiniteType g) (hX : X.IsLocallyStablySheafy) :
    HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_right hf hg.locallyOfWeaklyFiniteType hX

/-- **Existence of fibre products over an analytic base**: over an analytic adic space `S`, every
morphism `g : Y ⟶ S` is automatically adic (`IsAdic.of_isAnalytic`), so `X ×_S Y` exists whenever
`f : X ⟶ S` is locally of weakly finite type and `Y` is locally stably sheafy. -/
theorem hasPullback_of_locallyOfWeaklyFiniteType_left_of_isAnalytic {f : X ⟶ S} (g : Y ⟶ S)
    (hf : LocallyOfWeaklyFiniteType f) (hS : S.IsAnalytic) (hY : Y.IsLocallyStablySheafy) :
    HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_left hf (.of_isAnalytic g hS) hY

/-- Symmetric form of `hasPullback_of_locallyOfWeaklyFiniteType_left_of_isAnalytic`. -/
theorem hasPullback_of_locallyOfWeaklyFiniteType_right_of_isAnalytic (f : X ⟶ S) {g : Y ⟶ S}
    (hg : LocallyOfWeaklyFiniteType g) (hS : S.IsAnalytic) (hX : X.IsLocallyStablySheafy) :
    HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_right (.of_isAnalytic f hS) hg hX

/-- **Huber 1996, Proposition 1.2.2(b) over locally noetherian analytic spaces**: if
`f : X ⟶ S` is locally of weakly finite type, `g : Y ⟶ S` is adic, and `Y` is locally noetherian
analytic, then `X ×_S Y` exists in `AdicSpace`. -/
theorem hasPullback_of_locallyOfWeaklyFiniteType_left_of_isLocallyNoetherianAnalytic
    {f : X ⟶ S} {g : Y ⟶ S} (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyNoetherianAnalytic) : HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_left hf hg hY.isLocallyStablySheafy

/-- Symmetric form of
`hasPullback_of_locallyOfWeaklyFiniteType_left_of_isLocallyNoetherianAnalytic`. -/
theorem hasPullback_of_locallyOfWeaklyFiniteType_right_of_isLocallyNoetherianAnalytic
    {f : X ⟶ S} {g : Y ⟶ S} (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g)
    (hX : X.IsLocallyNoetherianAnalytic) : HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_right hf hg hX.isLocallyStablySheafy

end Existence

/-! ### Local chart identification on pullback squares and base-change stability -/

section BaseChange

variable {Z X Y S : AdicSpace.{u}}

/-- **Affinoid fibre product over a chart of `f`**: with `g` adic, let `(U, V)` be a chart of `f`
with complete Hausdorff rings on which `f` is induced by a topologically finite type
`φ : (A, A⁺) → (C, C⁺)`, and let `W ⊆ g⁻¹(V)` be a stably sheafy affinoid open of `Y`, identified
with `Spa(B, B⁺)` by `eW₀`. Then `Spa((C, C⁺) ⊗̂_A (B, B⁺))` is a pullback of `U ⟶ S` and
`W ⟶ S`, with second projection induced by `Pair.completedTensor.inr`, and points of `U` and `W`
with a common image in `S` lift to it (Huber 1994, Lemma 3.9(i)). -/
private theorem exists_completedTensor_isPullback_of_chart {f : X ⟶ S} {g : Y ⟶ S}
    {U : Opens X.obj} {V : Opens S.obj} {A : Type u} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsHuberRing A]
    {SA : Pair A} {PA : PairOfDefinition A} {hPA : PA.ringOfDefinition ≤ SA.plus}
    {C : Type u} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [CompleteSpace C] [T2Space C] [IsHuberRing C]
    {UC : Pair C} {PC : PairOfDefinition C} {hPC : PC.ringOfDefinition ≤ UC.plus}
    {φ : Pair.Hom SA UC} (hφ : IsTopologicallyFiniteType φ.toRingHom)
    {hsheafC : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa UC.plus))
      (presentationLimitPresheaf PC UC.plus)}
    (eU₀ : X.obj.restrict U.isOpenEmbedding ≅
      presentationLimitPreAdicSpace PC UC.plus UC.isRingOfIntegralElements.isPowerBounded_of_mem
        hPC)
    (eV₀ : S.obj.restrict V.isOpenEmbedding ≅
      presentationLimitPreAdicSpace PA SA.plus SA.isRingOfIntegralElements.isPowerBounded_of_mem
        hPA)
    (hfac_f : X.obj.ofRestrict U.isOpenEmbedding ≫ f.hom =
      eU₀.hom ≫ presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom
        φ.map_mem_plus SA.isRingOfIntegralElements.isPowerBounded_of_mem
        UC.isRingOfIntegralElements.isPowerBounded_of_mem hPA hPC hsheafC ≫
        eV₀.inv ≫ S.obj.ofRestrict V.isOpenEmbedding)
    (hg : IsAdic g) {W : Opens Y.obj} (hWss : W ∈ Y.obj.stablySheafyAffinoidOpens)
    (hWV : W ≤ (Opens.map g.hom.base).obj V) :
    ∃ (B : Type u) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : CompleteSpace B) (_ : T2Space B) (_ : IsHuberRing B)
      (TB : Pair B) (PB : PairOfDefinition B) (hPB : PB.ringOfDefinition ≤ TB.plus)
      (hsheafB : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa TB.plus))
        (presentationLimitPresheaf PB TB.plus))
      (eW₀ : Y.obj.restrict W.isOpenEmbedding ≅
        presentationLimitPreAdicSpace PB TB.plus TB.isRingOfIntegralElements.isPowerBounded_of_mem
          hPB)
      (_ : Algebra A C) (_ : Algebra A B)
      (_ : IsAdicHom (algebraMap A C)) (_ : IsAdicHom (algebraMap A B))
      (_ : SA.plus ≤ TB.plus.comap (algebraMap A B)) (_ : φ.toRingHom = algebraMap A C)
      (PE : PairOfDefinition (CompletedTensor A C B))
      (hPE : PE.ringOfDefinition ≤ (UC.completedTensor A TB).plus)
      (hsheafE : Presheaf.IsSheaf
        (Opens.grothendieckTopology ↥(spa (UC.completedTensor A TB).plus))
        (presentationLimitPresheaf PE (UC.completedTensor A TB).plus))
      (l : ofPresentation (UC.completedTensor A TB) PE hPE hsheafE ⟶ X.restrict U)
      (r : ofPresentation (UC.completedTensor A TB) PE hPE hsheafE ⟶ Y.restrict W),
      r = comapOfPresentation TB PB hPB hsheafB (UC.completedTensor A TB) PE hPE hsheafE
          (Pair.completedTensor.inr A UC TB) ≫
        (ObjectProperty.isoMk PreAdicSpace.isAdic eW₀ :
          Y.restrict W ≅ ofPresentation TB PB hPB hsheafB).inv ∧
      IsPullback l r (X.ofRestrict U ≫ f) (Y.ofRestrict W ≫ g) ∧
      ∀ (x : (X.restrict U).obj) (y : (Y.restrict W).obj),
        f.hom.base ((X.ofRestrict U).hom.base x) = g.hom.base ((Y.ofRestrict W).hom.base y) →
        ∃ z, l.hom.base z = x ∧ r.hom.base z = y := by
  have hsheafA := isSheaf_of_restrict_iso PA hPA eV₀
  obtain ⟨B, _, _, _, _, _, _, _, hB, TB, PB, hPB, ⟨eW₀⟩⟩ :=
    (isStablySheafyAffinoid_iff _).mp ((mem_propOpens_iff _).mp hWss)
  have hsheafB :=
    isSheaf_presentationLimitPresheaf_of_isSheafyRing PB TB.isRingOfIntegralElements hPB
      hB.isSheafyRing
  let eU : X.restrict U ≅ ofPresentation UC PC hPC hsheafC :=
    ObjectProperty.isoMk PreAdicSpace.isAdic eU₀
  let eV : S.restrict V ≅ ofPresentation SA PA hPA hsheafA :=
    ObjectProperty.isoMk PreAdicSpace.isAdic eV₀
  let eW : Y.restrict W ≅ ofPresentation TB PB hPB hsheafB :=
    ObjectProperty.isoMk PreAdicSpace.isAdic eW₀
  -- 1. On these affinoids, `f` is `Spa(φ)` and `g` is an adic morphism `g₀`.
  let f₀ := comapOfPresentation SA PA hPA hsheafA UC PC hPC hsheafC φ
  let g₀ : ofPresentation TB PB hPB hsheafB ⟶ ofPresentation SA PA hPA hsheafA :=
    eW.inv ≫ liftRestrict g hWV ≫ eV.hom
  have hfac_f' : eU.hom ≫ f₀ ≫ eV.inv ≫ S.ofRestrict V = X.ofRestrict U ≫ f :=
    (ofRestrict_comp_eq_comapOfPresentation PA PC hPA hPC hsheafA hsheafC φ eU₀ eV₀ hfac_f).symm
  have hfac_g' : eW.hom ≫ g₀ ≫ eV.inv ≫ S.ofRestrict V = Y.ofRestrict W ≫ g :=
    (isAdic_liftRestrict_conj hg hWV eW eV).2
  -- 2. Form the completed tensor product `(C, C⁺) ⊗̂_A (B, B⁺)` over `(U, W, V)`.
  obtain ⟨_, _, _, _, hplus, hφA, PE, hPE, hsheafE, hpull₀, hpts⟩ :=
    exists_completedTensor_isPullback_of_isStablySheafyRing PA PB PC hPA hPB hPC
      hsheafA hsheafB hsheafC hB φ hφ g₀ (isAdic_liftRestrict_conj hg hWV eW eV).1
  let WE := UC.completedTensor A TB
  let πC :=
    comapOfPresentation UC PC hPC hsheafC WE PE hPE hsheafE (Pair.completedTensor.inl A UC TB)
  let πB :=
    comapOfPresentation TB PB hPB hsheafB WE PE hPE hsheafE (Pair.completedTensor.inr A UC TB)
  have hpull₁ : IsPullback (πC ≫ eU.inv) (πB ≫ eW.inv)
      (eU.hom ≫ f₀ ≫ eV.inv) (eW.hom ≫ g₀ ≫ eV.inv) :=
    hpull₀.of_iso' (Iso.refl _) eU eW eV
      (by simp [πC, WE]) (by simp [πB, WE]) (by simp [f₀]) (by simp)
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, TB, PB, hPB, hsheafB, eW₀, inferInstance, inferInstance,
    inferInstance, inferInstance, hplus, hφA, PE, hPE, hsheafE, πC ≫ eU.inv, πB ≫ eW.inv, rfl,
    by simpa only [Category.assoc, hfac_f', hfac_g'] using hpull₁.comp_mono (S.ofRestrict V),
    fun x' y' hxy ↦ ?_⟩
  -- 3. Points of `U` and `W` over a common point of `Spa(A, A⁺)` lift to the tensor product.
  have hab : f₀.hom.base (eU.hom.hom.base x') = g₀.hom.base (eW.hom.hom.base y') := by
    refine (show Function.Injective (eV.inv ≫ S.ofRestrict V).hom.base by
      rw [comp_hom_base, ofRestrict_base]
      exact Subtype.val_injective.comp (isHomeomorph_hom_base_of_isIso eV.inv).injective) ?_
    rw [← comp_hom_base_apply f₀, ← comp_hom_base_apply eU.hom, ← comp_hom_base_apply g₀,
      ← comp_hom_base_apply eW.hom, hfac_f', hfac_g', comp_hom_base_apply, comp_hom_base_apply,
      hxy]
  obtain ⟨z₀, hz₀C, hz₀B⟩ := hpts _ _ hab
  exact ⟨z₀, by rw [comp_hom_base_apply, hz₀C, ← comp_hom_base_apply, Iso.hom_inv_id]; simp,
    by rw [comp_hom_base_apply, hz₀B, ← comp_hom_base_apply, Iso.hom_inv_id]; simp⟩

/-- **Affinoid charts of a fibre product over a chart of `f`**: in a pullback square
`IsPullback p q f g` with `g` adic, let `(U, V)` be a chart of `f` with complete Hausdorff rings on
which `f` is induced by `φ : (A, A⁺) → (C, C⁺)` satisfying `Q`, and let `W ⊆ g⁻¹(V)` be a stably
sheafy affinoid open of `Y`. Then `q` restricted to `p⁻¹(U) ∩ q⁻¹(W) ⟶ W` is a chart of `q` in
the sense of `TauCeti.PreAdicSpace.chartLocally`, induced by `Pair.completedTensor.inr` from the
completed tensor product `(C, C⁺) ⊗̂_A (B, B⁺)`, whenever `Q` implies topological finite type on
rings and passes to `Pair.completedTensor.inr`. -/
private theorem exists_chart_restrict_inf_of_isPullback
    (Q : ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
      {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
      {S : Pair A} {T : Pair B}, Pair.Hom S T → Prop)
    (hQtft : ∀ {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsHuberRing A] {SA : Pair A}
      {C : Type u} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
      [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsHuberRing C] {UC : Pair C}
      {φ : Pair.Hom SA UC}, Q φ → IsTopologicallyFiniteType φ.toRingHom)
    (hQbc : ∀ {A B C : Type u}
      [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
      [CompleteSpace A] [T2Space A] [IsHuberRing A]
      [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
      [CompleteSpace B] [T2Space B] [IsHuberRing B]
      [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
      [CompleteSpace C] [T2Space C] [IsHuberRing C]
      [Algebra A C] [Algebra A B] [IsAdicHom (algebraMap A C)] [IsAdicHom (algebraMap A B)]
      {SA : Pair A} {UC : Pair C} {TB : Pair B} {φ : Pair.Hom SA UC},
      SA.plus ≤ TB.plus.comap (algebraMap A B) →
      Q φ → φ.toRingHom = algebraMap A C →
      Q (Pair.completedTensor.inr A UC TB))
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g)
    {U : Opens X.obj} {V : Opens S.obj} {A : Type u} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsHuberRing A]
    {SA : Pair A} {PA : PairOfDefinition A} {hPA : PA.ringOfDefinition ≤ SA.plus}
    {C : Type u} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [CompleteSpace C] [T2Space C] [IsHuberRing C]
    {UC : Pair C} {PC : PairOfDefinition C} {hPC : PC.ringOfDefinition ≤ UC.plus}
    {φ : Pair.Hom SA UC} (hφQ : Q φ)
    {hsheafC : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa UC.plus))
      (presentationLimitPresheaf PC UC.plus)}
    (eU₀ : X.obj.restrict U.isOpenEmbedding ≅
      presentationLimitPreAdicSpace PC UC.plus UC.isRingOfIntegralElements.isPowerBounded_of_mem
        hPC)
    (eV₀ : S.obj.restrict V.isOpenEmbedding ≅
      presentationLimitPreAdicSpace PA SA.plus SA.isRingOfIntegralElements.isPowerBounded_of_mem
        hPA)
    (hfac_f : X.obj.ofRestrict U.isOpenEmbedding ≫ f.hom =
      eU₀.hom ≫ presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom
        φ.map_mem_plus SA.isRingOfIntegralElements.isPowerBounded_of_mem
        UC.isRingOfIntegralElements.isPowerBounded_of_mem hPA hPC hsheafC ≫
        eV₀.inv ≫ S.obj.ofRestrict V.isOpenEmbedding)
    (hg : IsAdic g) {W : Opens Y.obj} (hWss : W ∈ Y.obj.stablySheafyAffinoidOpens)
    (hWV : W ≤ (Opens.map g.hom.base).obj V) :
    ∃ (B : Type u) (_ : CommRing B) (_ : TopologicalSpace B) (_ : IsTopologicalRing B)
      (_ : IsHuberRing B) (TB : Pair B) (PB : PairOfDefinition B)
      (hPB : PB.ringOfDefinition ≤ TB.plus)
      (E : Type u) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : CompleteSpace E) (_ : T2Space E) (_ : IsHuberRing E)
      (WE : Pair E) (PE : PairOfDefinition E) (hPE : PE.ringOfDefinition ≤ WE.plus)
      (ψ : Pair.Hom TB WE) (_ : Q ψ)
      (hsheafE : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa WE.plus))
        (presentationLimitPresheaf PE WE.plus))
      (eO : Z.obj.restrict
          ((Opens.map p.hom.base).obj U ⊓ (Opens.map q.hom.base).obj W).isOpenEmbedding ≅
        presentationLimitPreAdicSpace PE WE.plus WE.isRingOfIntegralElements.isPowerBounded_of_mem
          hPE)
      (eW : Y.obj.restrict W.isOpenEmbedding ≅
        presentationLimitPreAdicSpace PB TB.plus TB.isRingOfIntegralElements.isPowerBounded_of_mem
          hPB),
      Z.obj.ofRestrict _ ≫ q.hom =
        eO.hom ≫ presentationLimitPreAdicSpaceComap ψ.toRingHom ψ.continuous_toRingHom
          ψ.map_mem_plus TB.isRingOfIntegralElements.isPowerBounded_of_mem
          WE.isRingOfIntegralElements.isPowerBounded_of_mem hPB hPE hsheafE ≫
          eW.inv ≫ Y.obj.ofRestrict W.isOpenEmbedding := by
  obtain ⟨B, _, _, _, _, _, _, _, TB, PB, hPB, hsheafB, eW₀, _, _, _, _, hplus, hφA, PE, hPE,
    hsheafE, l, r, rfl, hpull_aff, -⟩ :=
    exists_completedTensor_isPullback_of_chart (hQtft hφQ) eU₀ eV₀ hfac_f hg hWss hWV
  -- Identify `Z.restrict O` (`O = p⁻¹(U) ∩ q⁻¹(W)`) with `Spa(WE)` via `isoIsPullback`.
  have hpull_Z := isPullback_restrict_inf_of_isPullback hs U W
  let eO := hpull_Z.isoIsPullback _ _ hpull_aff
  have heO_q := congrArg (· ≫ Y.ofRestrict W) (hpull_Z.isoIsPullback_hom_snd _ _ hpull_aff)
  simp only [Category.assoc, liftRestrict_ofRestrict] at heO_q
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    TB, PB, hPB, CompletedTensor A C B, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, UC.completedTensor A TB, PE, hPE,
    Pair.completedTensor.inr A UC TB, hQbc hplus hφQ hφA, hsheafE,
    (ObjectProperty.ι PreAdicSpace.isAdic).mapIso eO, eW₀,
    ofRestrict_comp_hom_of_comapOfPresentation PB PE hPB hPE hsheafB hsheafE _ eO eW₀
      heO_q.symm⟩

/-- Parametric base-change stability of `chartLocally Q` along adic morphisms out of locally stably
sheafy adic spaces whenever `Q` implies topological finite type on rings, cancels on the right, and
passes to `Pair.completedTensor.inr`. -/
private theorem chartLocally_of_isPullback
    (Q : ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
      {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
      {S : Pair A} {T : Pair B}, Pair.Hom S T → Prop)
    (hQtft : ∀ {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsHuberRing A] {SA : Pair A}
      {C : Type u} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
      [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsHuberRing C] {UC : Pair C}
      {φ : Pair.Hom SA UC}, Q φ → IsTopologicallyFiniteType φ.toRingHom)
    (hQcomp : ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
      {SA : Pair A}
      {A₁ : Type u} [CommRing A₁] [UniformSpace A₁] [IsUniformAddGroup A₁]
      [IsTopologicalRing A₁] [CompleteSpace A₁] [T2Space A₁] [IsHuberRing A₁] {SA₁ : Pair A₁}
      {C : Type u} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
      [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsHuberRing C] {UC : Pair C}
      {ιA : Pair.Hom SA SA₁} {φ₁ : Pair.Hom SA₁ UC},
      Q (φ₁.comp ιA) → Q φ₁)
    (hQbc : ∀ {A B C : Type u}
      [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
      [CompleteSpace A] [T2Space A] [IsHuberRing A]
      [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
      [CompleteSpace B] [T2Space B] [IsHuberRing B]
      [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
      [CompleteSpace C] [T2Space C] [IsHuberRing C]
      [Algebra A C] [Algebra A B] [IsAdicHom (algebraMap A C)] [IsAdicHom (algebraMap A B)]
      {SA : Pair A} {UC : Pair C} {TB : Pair B} {φ : Pair.Hom SA UC},
      SA.plus ≤ TB.plus.comap (algebraMap A B) →
      Q φ → φ.toRingHom = algebraMap A C →
      Q (Pair.completedTensor.inr A UC TB))
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hs : IsPullback p q f g) (hf : chartLocally Q f.hom)
    (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) :
    chartLocally Q q.hom := by
  refine (chartLocally_iff q.hom).mpr fun z ↦ ?_
  -- 1. Choose a complete Hausdorff chart `(U, V)` of `f` around `p(z)`.
  obtain ⟨U, hzpU, V, hUV, A, _, _, _, _, _, _, _, SA, PA, hPA,
    C, _, _, _, _, _, _, _, UC, PC, hPC, φ, hφQ, hsheafC, eU₀, eV₀, hfac_f⟩ :=
    exists_complete_chart_of_chartLocally Q (fun _ ↦ hQcomp) hf (p.hom.base z)
  -- 2. Since `g(q(z)) = f(p(z)) ∈ V`, pick a stably sheafy affinoid `W ⊆ g⁻¹(V)` at `q(z)`.
  have hzqV : q.hom.base z ∈ (Opens.map g.hom.base).obj V :=
    Opens.mem_map.mpr <| by
      rw [← comp_hom_base_apply, ← hs.w, comp_hom_base_apply]
      exact hUV hzpU
  obtain ⟨W, hWss, hzqW, hWV⟩ :=
    Opens.isBasis_iff_nbhd.mp hY.isBasis_stablySheafyAffinoidOpens hzqV
  -- 3. Over `p⁻¹(U) ∩ q⁻¹(W)`, `q` is `Spa` of the second coprojection of `(C, C⁺) ⊗̂_A (B, B⁺)`.
  have hzO : z ∈ (Opens.map p.hom.base).obj U ⊓ (Opens.map q.hom.base).obj W := ⟨hzpU, hzqW⟩
  exact ⟨_, hzO, W, inf_le_right, exists_chart_restrict_inf_of_isPullback Q hQtft hQbc
    hs hφQ eU₀ eV₀ hfac_f hg hWss hWV⟩

/-- **Base-change stability of `LocallyOfWeaklyFiniteType`** (Huber 1996, Corollary 1.2.3(iii)(a);
Wedhorn, Remark 8.57(1)): in any pullback square `IsPullback p q f g` in `AdicSpace`, if `f : X ⟶ S`
is locally of weakly finite type, `g : Y ⟶ S` is adic, and `Y` is locally stably sheafy, then
`q : Z ⟶ Y` is locally of weakly finite type. -/
theorem LocallyOfWeaklyFiniteType.of_isPullback {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hs : IsPullback p q f g) (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) : LocallyOfWeaklyFiniteType q :=
  (locallyOfWeaklyFiniteType_iff_chartLocally q).mpr <|
    chartLocally_of_isPullback
      (fun φ ↦ IsTopologicallyFiniteType φ.toRingHom)
      (fun hφ ↦ hφ)
      (fun h ↦ Pair.Hom.isTopologicallyFiniteType_toRingHom_of_comp h)
      (fun _ hφ hφA ↦ by
        rw [Pair.completedTensor.toRingHom_inr]
        exact CompletedTensor.isTopologicallyFiniteType_inr (hφA ▸ hφ))
      hs ((locallyOfWeaklyFiniteType_iff_chartLocally f).mp hf) hg hY

/-- Symmetric form of `LocallyOfWeaklyFiniteType.of_isPullback`: if `g : Y ⟶ S` is locally of
weakly finite type, `f : X ⟶ S` is adic, and `X` is locally stably sheafy, then `p : Z ⟶ X` is
locally of weakly finite type. -/
theorem LocallyOfWeaklyFiniteType.of_isPullback_flip {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S}
    {g : Y ⟶ S} (hs : IsPullback p q f g) (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g)
    (hX : X.IsLocallyStablySheafy) : LocallyOfWeaklyFiniteType p :=
  hg.of_isPullback hs.flip hf hX

/-- The second projection `pullback.snd f g : X ×_S Y ⟶ Y` is locally of weakly finite type when
`f` is locally of weakly finite type, `g` is adic, and `Y` is locally stably sheafy. -/
theorem LocallyOfWeaklyFiniteType.pullback_snd {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g]
    (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) :
    LocallyOfWeaklyFiniteType (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hg hY

/-- The first projection `pullback.fst f g : X ×_S Y ⟶ X` is locally of weakly finite type when
`f` is adic, `g` is locally of weakly finite type, and `X` is locally stably sheafy. -/
theorem LocallyOfWeaklyFiniteType.pullback_fst {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g]
    (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g) (hX : X.IsLocallyStablySheafy) :
    LocallyOfWeaklyFiniteType (pullback.fst f g) :=
  hg.of_isPullback_flip (.of_hasPullback f g) hf hX

/-- **Base-change stability of `LocallyOfPlusWeaklyFiniteType`** (Huber 1996,
Corollary 1.2.3(ii)): in any pullback square `IsPullback p q f g` in `AdicSpace`, if `f : X ⟶ S` is
locally of +weakly finite type, `g : Y ⟶ S` is adic, and `Y` is locally stably sheafy, then
`q : Z ⟶ Y` is locally of +weakly finite type. -/
theorem LocallyOfPlusWeaklyFiniteType.of_isPullback {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S}
    {g : Y ⟶ S} (hs : IsPullback p q f g) (hf : LocallyOfPlusWeaklyFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) : LocallyOfPlusWeaklyFiniteType q :=
  (locallyOfPlusWeaklyFiniteType_iff_chartLocally q).mpr <|
    chartLocally_of_isPullback
      (fun φ ↦ φ.IsPlusWeaklyFiniteType)
      (fun hφ ↦ hφ.isTopologicallyFiniteType_toRingHom)
      (fun h ↦ h.of_comp)
      (fun hplus hφ hφA ↦ Pair.completedTensor.isPlusWeaklyFiniteType_inr _ hplus hφ hφA)
      hs ((locallyOfPlusWeaklyFiniteType_iff_chartLocally f).mp hf) hg hY

/-- Symmetric form of `LocallyOfPlusWeaklyFiniteType.of_isPullback`. -/
theorem LocallyOfPlusWeaklyFiniteType.of_isPullback_flip {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S}
    {g : Y ⟶ S} (hs : IsPullback p q f g) (hf : IsAdic f) (hg : LocallyOfPlusWeaklyFiniteType g)
    (hX : X.IsLocallyStablySheafy) : LocallyOfPlusWeaklyFiniteType p :=
  hg.of_isPullback hs.flip hf hX

/-- The second projection `pullback.snd f g : X ×_S Y ⟶ Y` is locally of +weakly finite type when
`f` is locally of +weakly finite type, `g` is adic, and `Y` is locally stably sheafy. -/
theorem LocallyOfPlusWeaklyFiniteType.pullback_snd {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g]
    (hf : LocallyOfPlusWeaklyFiniteType f) (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) :
    LocallyOfPlusWeaklyFiniteType (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hg hY

/-- The first projection `pullback.fst f g : X ×_S Y ⟶ X` is locally of +weakly finite type when
`f` is adic, `g` is locally of +weakly finite type, and `X` is locally stably sheafy. -/
theorem LocallyOfPlusWeaklyFiniteType.pullback_fst {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g]
    (hf : IsAdic f) (hg : LocallyOfPlusWeaklyFiniteType g) (hX : X.IsLocallyStablySheafy) :
    LocallyOfPlusWeaklyFiniteType (pullback.fst f g) :=
  hg.of_isPullback_flip (.of_hasPullback f g) hf hX

/-- **Adic base-change stability of `LocallyOfFiniteType`** (Huber 1996, Corollary 1.2.3(i);
Wedhorn, Remark 8.57(1)): in any pullback square `IsPullback p q f g` in `AdicSpace`, if `f : X ⟶ S`
is locally of finite type, `g : Y ⟶ S` is adic, and `Y` is locally stably sheafy, then
`q : Z ⟶ Y` is locally of finite type. -/
theorem locallyOfFiniteType_of_isPullback {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hs : IsPullback p q f g) (hf : LocallyOfFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) : LocallyOfFiniteType q :=
  (AdicSpace.locallyOfFiniteType_iff_chartLocally q).mpr <|
    chartLocally_of_isPullback
      (fun φ ↦ φ.IsTopologicallyFiniteType)
      (fun hφ ↦ hφ.isTopologicallyFiniteType_toRingHom)
      (fun h ↦ h.of_comp)
      (fun hplus hφ hφA ↦ Pair.completedTensor.isTopologicallyFiniteType_inr _ hplus hφ hφA)
      hs ((AdicSpace.locallyOfFiniteType_iff_chartLocally f).mp hf) hg hY

/-- Symmetric form of `locallyOfFiniteType_of_isPullback`. -/
theorem locallyOfFiniteType_of_isPullback_flip {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hs : IsPullback p q f g) (hf : IsAdic f) (hg : LocallyOfFiniteType g)
    (hX : X.IsLocallyStablySheafy) : LocallyOfFiniteType p :=
  locallyOfFiniteType_of_isPullback hs.flip hg hf hX

/-- The second projection `pullback.snd f g : X ×_S Y ⟶ Y` is locally of finite type when `f` is
locally of finite type, `g` is adic, and `Y` is locally stably sheafy. -/
theorem locallyOfFiniteType_pullback_snd {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g]
    (hf : LocallyOfFiniteType f) (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) :
    LocallyOfFiniteType (pullback.snd f g) :=
  locallyOfFiniteType_of_isPullback (.of_hasPullback f g) hf hg hY

/-- The first projection `pullback.fst f g : X ×_S Y ⟶ X` is locally of finite type when `f` is
adic, `g` is locally of finite type, and `X` is locally stably sheafy. -/
theorem locallyOfFiniteType_pullback_fst {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g]
    (hf : IsAdic f) (hg : LocallyOfFiniteType g) (hX : X.IsLocallyStablySheafy) :
    LocallyOfFiniteType (pullback.fst f g) :=
  locallyOfFiniteType_of_isPullback_flip (.of_hasPullback f g) hf hg hX

/-- **Base-change stability of `IsAdic` along morphisms locally of weakly finite type** (Huber 1994,
Proposition 3.7; Huber 1996, Corollary 1.2.3(iii)(a); Wedhorn, Remark 8.57(1)): in any pullback
square `IsPullback p q f g` in `AdicSpace`, if `f : X ⟶ S` is locally of weakly finite type,
`g : Y ⟶ S` is adic, and `Y` is locally stably sheafy, then `p : Z ⟶ X` is adic. -/
theorem IsAdic.of_isPullback_of_locallyOfWeaklyFiniteType {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S}
    {g : Y ⟶ S} (hs : IsPullback p q f g) (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) : IsAdic p := by
  apply IsAdic.of_comp (g := f)
  rw [hs.w]
  exact IsAdic.isMultiplicative.comp_mem _ _ (hf.of_isPullback hs hg hY).isAdic hg

/-- Symmetric form of `IsAdic.of_isPullback_of_locallyOfWeaklyFiniteType`: if `f : X ⟶ S` is adic,
`g : Y ⟶ S` is locally of weakly finite type, and `X` is locally stably sheafy, then `q : Z ⟶ Y` is
adic. -/
theorem IsAdic.of_isPullback_of_locallyOfWeaklyFiniteType_flip {p : Z ⟶ X} {q : Z ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g) (hf : IsAdic f)
    (hg : LocallyOfWeaklyFiniteType g) (hX : X.IsLocallyStablySheafy) : IsAdic q :=
  of_isPullback_of_locallyOfWeaklyFiniteType hs.flip hg hf hX

/-- The first projection `pullback.fst f g : X ×_S Y ⟶ X` is adic when `f` is locally of weakly
finite type, `g` is adic, and `Y` is locally stably sheafy. -/
theorem IsAdic.pullback_fst_of_locallyOfWeaklyFiniteType {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g]
    (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) :
    IsAdic (pullback.fst f g) :=
  of_isPullback_of_locallyOfWeaklyFiniteType (.of_hasPullback f g) hf hg hY

/-- The second projection `pullback.snd f g : X ×_S Y ⟶ Y` is adic when `f` is adic, `g` is locally
of weakly finite type, and `X` is locally stably sheafy. -/
theorem IsAdic.pullback_snd_of_locallyOfWeaklyFiniteType {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g]
    (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g) (hX : X.IsLocallyStablySheafy) :
    IsAdic (pullback.snd f g) :=
  of_isPullback_of_locallyOfWeaklyFiniteType_flip (.of_hasPullback f g) hf hg hX

/-! ### Permanence of local sheafiness and finiteness properties on fibre products -/

/-- **Fibre products inherit local stable sheafiness**: in any pullback square `IsPullback p q f g`
in `AdicSpace` with `f` locally of weakly finite type, `g` adic, and `Y` locally stably sheafy, the
fibre product `Z` is locally stably sheafy. -/
theorem IsLocallyStablySheafy.of_isPullback_of_locallyOfWeaklyFiniteType
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g)
    (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) :
    Z.IsLocallyStablySheafy :=
  hY.of_locallyOfWeaklyFiniteType (hf.of_isPullback hs hg hY)

/-- Symmetric form of `IsLocallyStablySheafy.of_isPullback_of_locallyOfWeaklyFiniteType`. -/
theorem IsLocallyStablySheafy.of_isPullback_of_locallyOfWeaklyFiniteType_flip
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g)
    (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g) (hX : X.IsLocallyStablySheafy) :
    Z.IsLocallyStablySheafy :=
  hX.of_isPullback_of_locallyOfWeaklyFiniteType hs.flip hg hf

/-- `pullback f g` is locally stably sheafy when `f` is locally of weakly finite type, `g` is adic,
and `Y` is locally stably sheafy. -/
theorem isLocallyStablySheafy_pullback_of_locallyOfWeaklyFiniteType_left
    {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g] (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) : (pullback f g).IsLocallyStablySheafy :=
  hY.of_isPullback_of_locallyOfWeaklyFiniteType (.of_hasPullback f g) hf hg

/-- `pullback f g` is locally stably sheafy when `f` is adic, `g` is locally of weakly finite type,
and `X` is locally stably sheafy. -/
theorem isLocallyStablySheafy_pullback_of_locallyOfWeaklyFiniteType_right
    {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g] (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g)
    (hX : X.IsLocallyStablySheafy) : (pullback f g).IsLocallyStablySheafy :=
  hX.of_isPullback_of_locallyOfWeaklyFiniteType_flip (.of_hasPullback f g) hf hg

/-- The iterated fibre product `(X ×_S Y) ×_S Z` exists when `f` is adic, `g`, `h` are locally of
weakly finite type and `X` is locally stably sheafy; so does the inner `X ×_S Y`. -/
theorem hasPullback_snd_comp {f : X ⟶ S} {g : Y ⟶ S} {h : Z ⟶ S}
    (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g) (hh : LocallyOfWeaklyFiniteType h)
    (hX : X.IsLocallyStablySheafy) :
    haveI := hasPullback_of_locallyOfWeaklyFiniteType_right hf hg hX
    HasPullback (pullback.snd f g ≫ g) h :=
  haveI := hasPullback_of_locallyOfWeaklyFiniteType_right hf hg hX
  hasPullback_of_locallyOfWeaklyFiniteType_right
    (IsAdic.isMultiplicative.comp_mem _ _
      (IsAdic.pullback_snd_of_locallyOfWeaklyFiniteType hf hg hX) hg.isAdic) hh
    (isLocallyStablySheafy_pullback_of_locallyOfWeaklyFiniteType_right hf hg hX)

/-- The iterated fibre product `X ×_S (Y ×_S Z)` exists when `f`, `g` are locally of weakly finite
type, `h` is adic and `Z` is locally stably sheafy; so does the inner `Y ×_S Z`. -/
theorem hasPullback_fst_comp {f : X ⟶ S} {g : Y ⟶ S} {h : Z ⟶ S}
    (hf : LocallyOfWeaklyFiniteType f) (hg : LocallyOfWeaklyFiniteType g) (hh : IsAdic h)
    (hZ : Z.IsLocallyStablySheafy) :
    haveI := hasPullback_of_locallyOfWeaklyFiniteType_left hg hh hZ
    HasPullback f (pullback.fst g h ≫ g) :=
  haveI := hasPullback_of_locallyOfWeaklyFiniteType_left hg hh hZ
  hasPullback_of_locallyOfWeaklyFiniteType_left hf
    (IsAdic.isMultiplicative.comp_mem _ _
      (IsAdic.pullback_fst_of_locallyOfWeaklyFiniteType hg hh hZ) hg.isAdic)
    (isLocallyStablySheafy_pullback_of_locallyOfWeaklyFiniteType_left hg hh hZ)

/-- **Fibre products over a locally noetherian factor inherit `IsLocallyNoetherian`** (Huber 1994,
Proposition 3.7): if `f` is locally of weakly finite type, `g` is adic, and `Y` is both locally
stably sheafy and locally noetherian, then `Z` is locally noetherian. -/
theorem IsLocallyNoetherian.of_isPullback_of_locallyOfWeaklyFiniteType
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g)
    (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g) (hYss : Y.IsLocallyStablySheafy)
    (hY : Y.IsLocallyNoetherian) : Z.IsLocallyNoetherian :=
  hY.of_locallyOfWeaklyFiniteType (hf.of_isPullback hs hg hYss)

/-- Symmetric form of `IsLocallyNoetherian.of_isPullback_of_locallyOfWeaklyFiniteType`. -/
theorem IsLocallyNoetherian.of_isPullback_of_locallyOfWeaklyFiniteType_flip
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g)
    (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g) (hXss : X.IsLocallyStablySheafy)
    (hX : X.IsLocallyNoetherian) : Z.IsLocallyNoetherian :=
  hX.of_isPullback_of_locallyOfWeaklyFiniteType hs.flip hg hf hXss

/-- `pullback f g` is locally noetherian when `f` is locally of weakly finite type, `g` is adic, and
`Y` is locally stably sheafy and locally noetherian. -/
theorem isLocallyNoetherian_pullback_of_locallyOfWeaklyFiniteType_left
    {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g] (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hYss : Y.IsLocallyStablySheafy) (hY : Y.IsLocallyNoetherian) :
    (pullback f g).IsLocallyNoetherian :=
  hY.of_isPullback_of_locallyOfWeaklyFiniteType (.of_hasPullback f g) hf hg hYss

/-- `pullback f g` is locally noetherian when `f` is adic, `g` is locally of weakly finite type, and
`X` is locally stably sheafy and locally noetherian. -/
theorem isLocallyNoetherian_pullback_of_locallyOfWeaklyFiniteType_right
    {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g] (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g)
    (hXss : X.IsLocallyStablySheafy) (hX : X.IsLocallyNoetherian) :
    (pullback f g).IsLocallyNoetherian :=
  hX.of_isPullback_of_locallyOfWeaklyFiniteType_flip (.of_hasPullback f g) hf hg hXss

/-- **Fibre products over a factor locally of Huber's standing class inherit
`IsLocallyHuberStandard`**: if `f` is locally of weakly finite type, `g` is adic, and `Y` is locally
stably sheafy and locally of Huber's standing class, then `Z` is locally of Huber's standing class.
-/
theorem IsLocallyHuberStandard.of_isPullback_of_locallyOfWeaklyFiniteType
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g)
    (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g) (hYss : Y.IsLocallyStablySheafy)
    (hY : Y.IsLocallyHuberStandard) : Z.IsLocallyHuberStandard :=
  hY.of_locallyOfWeaklyFiniteType (hf.of_isPullback hs hg hYss)

/-- Symmetric form of `IsLocallyHuberStandard.of_isPullback_of_locallyOfWeaklyFiniteType`. -/
theorem IsLocallyHuberStandard.of_isPullback_of_locallyOfWeaklyFiniteType_flip
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g)
    (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g) (hXss : X.IsLocallyStablySheafy)
    (hX : X.IsLocallyHuberStandard) : Z.IsLocallyHuberStandard :=
  hX.of_isPullback_of_locallyOfWeaklyFiniteType hs.flip hg hf hXss

/-- `pullback f g` is locally of Huber's standing class when `f` is locally of weakly finite type,
`g` is adic, and `Y` is locally stably sheafy and locally of Huber's standing class. -/
theorem isLocallyHuberStandard_pullback_of_locallyOfWeaklyFiniteType_left
    {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g] (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hYss : Y.IsLocallyStablySheafy) (hY : Y.IsLocallyHuberStandard) :
    (pullback f g).IsLocallyHuberStandard :=
  hY.of_isPullback_of_locallyOfWeaklyFiniteType (.of_hasPullback f g) hf hg hYss

/-- `pullback f g` is locally of Huber's standing class when `f` is adic, `g` is locally of weakly
finite type, and `X` is locally stably sheafy and locally of Huber's standing class. -/
theorem isLocallyHuberStandard_pullback_of_locallyOfWeaklyFiniteType_right
    {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g] (hf : IsAdic f) (hg : LocallyOfWeaklyFiniteType g)
    (hXss : X.IsLocallyStablySheafy) (hX : X.IsLocallyHuberStandard) :
    (pullback f g).IsLocallyHuberStandard :=
  hX.of_isPullback_of_locallyOfWeaklyFiniteType_flip (.of_hasPullback f g) hf hg hXss

/-! ### Base-change stability of quasi-compactness -/

open CompleteAffinoidOpen

/-- **Fibre products of affinoid charts are quasi-compact**: in a pullback square
`IsPullback p q f g` with `g` adic, let `f` be induced over complete affinoid opens `CS` of `S` and
`CX` of `X` by a homomorphism of Huber pairs `φ` topologically of finite type, and let `W` be a
stably sheafy affinoid open of `Y` mapped by `g` into `CS`. Then `p⁻¹(CX) ∩ q⁻¹(W)` is
quasi-compact, being the adic spectrum of a completed tensor product. -/
private theorem isCompact_preimage_inter_preimage_of_mem_stablySheafyAffinoidOpens
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g) (hg : IsAdic g)
    (CS : CompleteAffinoidOpen S.obj) (CX : CompleteAffinoidOpen X.obj)
    (φ : Pair.Hom CS.pair CX.pair) (hφ : IsTopologicallyFiniteType φ.toRingHom)
    (hsq : CS.pairComap CX φ ≫ CS.hom = CX.hom ≫ f.hom) {W : Opens Y.obj}
    (hW : W ∈ Y.obj.stablySheafyAffinoidOpens)
    (hWV : (W : Set Y.obj) ⊆ g.hom.base ⁻¹' Set.range CS.hom.base) :
    IsCompact (p.hom.base ⁻¹' Set.range CX.hom.base ∩ q.hom.base ⁻¹' W) := by
  let U : Opens X.obj := ⟨Set.range CX.hom.base, CX.hom.isOpenEmbedding.isOpen_range⟩
  let V : Opens S.obj := ⟨Set.range CS.hom.base, CS.hom.isOpenEmbedding.isOpen_range⟩
  obtain ⟨eU₀, eV₀, hfac⟩ :=
    exists_ofRestrict_comp_eq_of_pairComap_comp_hom CS CX φ hsq (U := U) rfl (V := V) rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, WE, PE, hPE, -, -, -, eO, -, -⟩ :=
    exists_chart_restrict_inf_of_isPullback (fun φ ↦ IsTopologicallyFiniteType φ.toRingHom)
      (fun hφ ↦ hφ)
      (fun _ hφ hφA ↦ by
        rw [Pair.completedTensor.toRingHom_inr]
        exact CompletedTensor.isTopologicallyFiniteType_inr (hφA ▸ hφ))
      hs hφ eU₀ eV₀ hfac hg hW (V := V) fun _ hy ↦ hWV hy
  exact isCompact_of_mem_affinoidOpens ((mem_propOpens_iff _).mpr
    (ObjectProperty.prop_of_iso isAffinoid eO.symm
      (isAffinoid_presentationLimitPreAdicSpace WE PE hPE)))

/-- Variant of `isCompact_preimage_inter_preimage_of_mem_stablySheafyAffinoidOpens` for a
quasi-compact open subset `K` of a locally stably sheafy `Y` mapped by `g` into `CS`: `K` is a
finite union of stably sheafy affinoid opens. -/
private theorem isCompact_preimage_inter_preimage_of_isCompact
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) (CS : CompleteAffinoidOpen S.obj)
    (CX : CompleteAffinoidOpen X.obj) (φ : Pair.Hom CS.pair CX.pair)
    (hφ : IsTopologicallyFiniteType φ.toRingHom)
    (hsq : CS.pairComap CX φ ≫ CS.hom = CX.hom ≫ f.hom) {K : Set Y.obj} (hKo : IsOpen K)
    (hKc : IsCompact K) (hKV : K ⊆ g.hom.base ⁻¹' Set.range CS.hom.base) :
    IsCompact (p.hom.base ⁻¹' Set.range CX.hom.base ∩ q.hom.base ⁻¹' K) := by
  -- `K` is a finite union of basic opens, each a stably sheafy affinoid open contained in `K`
  obtain ⟨t, hK⟩ := eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _
    hY.isBasis_stablySheafyAffinoidOpens K hKc hKo
  have htK : ∀ w ∈ t, (w : Set Y.obj) ⊆ K := fun w hw ↦
    hK ▸ Set.subset_sUnion_of_mem ⟨w, hw, rfl⟩
  have hpiece : ∀ w ∈ t, IsCompact (p.hom.base ⁻¹' Set.range CX.hom.base ∩
      q.hom.base ⁻¹' (w : Set Y.obj)) := fun w hw ↦ by
    obtain ⟨W, hW, hWw⟩ := w.prop
    rw [← hWw]
    exact isCompact_preimage_inter_preimage_of_mem_stablySheafyAffinoidOpens hs hg CS CX φ hφ hsq
      hW ((hWw.trans_subset (htK w hw)).trans hKV)
  convert t.isCompact_biUnion hpiece using 1
  rw [hK, Set.sUnion_image, Set.preimage_iUnion₂, Set.inter_iUnion₂, Finset.set_biUnion_coe]

/-- **Quasi-compactness of base changes over an affinoid chart**: in a pullback square
`IsPullback p q f g` with `f` quasi-compact and locally of weakly finite type, `g` adic and `Y`
locally stably sheafy, the preimage under `q` of a stably sheafy affinoid open `W` of `Y` mapped by
`g` into a complete affinoid open `CS` of `S` is quasi-compact. -/
private theorem isCompact_preimage_of_mem_stablySheafyAffinoidOpens
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g)
    (hf : QuasiCompact f) (hf' : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) (CS : CompleteAffinoidOpen S.obj) {W : Opens Y.obj}
    (hW : W ∈ Y.obj.stablySheafyAffinoidOpens)
    (hWV : (W : Set Y.obj) ⊆ g.hom.base ⁻¹' Set.range CS.hom.base) :
    IsCompact (q.hom.base ⁻¹' W) := by
  have hVo : IsOpen (Set.range CS.hom.base) := CS.hom.isOpenEmbedding.isOpen_range
  have : SpectralSpace W := spectralSpace_of_isAffinoid
    ((mem_propOpens_iff _).mp (stablySheafyAffinoidOpens_subset_affinoidOpens hW))
  -- 1. Charts of `f` over rational localisations of `CS` at the points of `f⁻¹(CS)`.
  choose TA sA hTA _ CX β hβ c₀ hc₀ hsq using fun x : f.hom.base ⁻¹' Set.range CS.hom.base ↦
    hf'.exists_openImmersion_over_rationalLocalization CS x x.prop.choose_spec
  set CS₁ := fun x ↦ CS.rationalLocalization (TA x) (sA x) (hTA x)
  have hCS₁ x : Set.range (CS₁ x).hom.base ⊆ Set.range CS.hom.base :=
    CS.range_rationalLocalization_hom_base_subset _ _ _
  have hxCX x : x.val ∈ Set.range (CX x).hom.base := ⟨c₀ x, hc₀ x⟩
  -- 2. Finitely many of these charts cover the quasi-compact preimage `f⁻¹(CS)`.
  obtain ⟨t, htcov⟩ :=
    (hf.isCompact_preimage (U := ⟨_, hVo⟩) CS.isCompact_range_hom_base).elim_finite_subcover
      (fun x ↦ Set.range (CX x).hom.base) (fun x ↦ (CX x).hom.isOpenEmbedding.isOpen_range)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxCX ⟨x, hx⟩⟩)
  -- 3. Over the chart `CX x`, the points of `q⁻¹(W)` lie over `W ∩ g⁻¹(CS₁ x)`, which is a
  -- quasi-compact open subset of `W` since `g` is a locally spectral map.
  have hpiece : ∀ x ∈ t, IsCompact (p.hom.base ⁻¹' Set.range (CX x).hom.base ∩
      q.hom.base ⁻¹' W) := fun x _ ↦ by
    have hWV' : Set.MapsTo g.hom.base W (Set.range CS.hom.base) := fun _ hy ↦ hWV hy
    have hK := (hWV'.isSpectralMap_restrict_iff g.hom.base.hom.continuous.continuousOn hVo).mp
      (hg.isLocallySpectralMap.isSpectralMap_restrict hWV' W.isOpen hVo) _ (hCS₁ x)
      (CS₁ x).hom.isOpenEmbedding.isOpen_range
      (CS₁ x).isCompact_range_hom_base
    convert isCompact_preimage_inter_preimage_of_isCompact hs hg hY (CS₁ x) (CX x) (β x)
      (hβ x) (hsq x)
      (W.isOpen.inter ((CS₁ x).hom.isOpenEmbedding.isOpen_range.preimage
        g.hom.base.hom.continuous)) hK Set.inter_subset_right using 1
    ext z
    refine ⟨fun ⟨⟨c, hc⟩, hzW⟩ ↦ ⟨⟨c, hc⟩, hzW, ?_⟩, fun ⟨hzU, hzW, _⟩ ↦ ⟨hzU, hzW⟩⟩
    rw [Set.mem_preimage, ← comp_hom_base_apply, ← hs.w, comp_hom_base_apply, ← hc,
      ← (CS₁ x).pairComap_comp_hom_base (CX x) (β x) (hsq x) c]
    exact Set.mem_range_self _
  -- 4. Hence `q⁻¹(W)` is a finite union of quasi-compact sets.
  convert t.isCompact_biUnion hpiece using 1
  ext z
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  refine ⟨fun hzW ↦ ?_, fun ⟨_, _, _, hzW⟩ ↦ hzW⟩
  have hzV : p.hom.base z ∈ f.hom.base ⁻¹' Set.range CS.hom.base := by
    rw [Set.mem_preimage, ← comp_hom_base_apply, hs.w, comp_hom_base_apply]
    exact hWV hzW
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (htcov hzV)
  exact ⟨x, hx, hzx, hzW⟩

/-- **Base-change stability of quasi-compactness** (Huber 1996, Proposition 1.2.2(b) and its
proof): in any pullback square `IsPullback p q f g` in `AdicSpace`, if `f : X ⟶ S` is
quasi-compact and locally of weakly finite type, `g : Y ⟶ S` is adic, and `Y` is locally stably
sheafy, then `q : Z ⟶ Y` is quasi-compact. Over affinoid charts the fibre product is the adic
spectrum of a completed tensor product, which is quasi-compact. -/
theorem QuasiCompact.of_isPullback {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hs : IsPullback p q f g) (hf : QuasiCompact f) (hf' : LocallyOfWeaklyFiniteType f)
    (hg : IsAdic g) (hY : Y.IsLocallyStablySheafy) : QuasiCompact q := by
  -- test on stably sheafy affinoid opens mapped into a complete affinoid open of `S`
  refine quasiCompact_of_isBasis_of_forall_exists hY.isBasis_stablySheafyAffinoidOpens fun y ↦ ?_
  obtain ⟨CS, hCS⟩ := exists_mem_range_hom_base S.property.isLocallyAffinoid
    S.property.isSheafy (g.hom.base y)
  exact ⟨⟨_, CS.hom.isOpenEmbedding.isOpen_range.preimage g.hom.base.hom.continuous⟩, hCS,
    fun W hW hWV ↦ isCompact_preimage_of_mem_stablySheafyAffinoidOpens hs hf hf' hg hY CS hW hWV⟩

/-- Symmetric form of `QuasiCompact.of_isPullback`: if `g : Y ⟶ S` is quasi-compact and locally of
weakly finite type, `f : X ⟶ S` is adic, and `X` is locally stably sheafy, then `p : Z ⟶ X` is
quasi-compact. -/
theorem QuasiCompact.of_isPullback_flip {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hs : IsPullback p q f g) (hf : IsAdic f) (hg : QuasiCompact g)
    (hg' : LocallyOfWeaklyFiniteType g) (hX : X.IsLocallyStablySheafy) : QuasiCompact p :=
  hg.of_isPullback hs.flip hg' hf hX

/-- The second projection `pullback.snd f g : X ×_S Y ⟶ Y` is quasi-compact when `f` is
quasi-compact and locally of weakly finite type, `g` is adic, and `Y` is locally stably sheafy. -/
theorem QuasiCompact.pullback_snd {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g]
    (hf : QuasiCompact f) (hf' : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) : QuasiCompact (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hf' hg hY

/-- The first projection `pullback.fst f g : X ×_S Y ⟶ X` is quasi-compact when `f` is adic, `g`
is quasi-compact and locally of weakly finite type, and `X` is locally stably sheafy. -/
theorem QuasiCompact.pullback_fst {f : X ⟶ S} {g : Y ⟶ S} [HasPullback f g] (hf : IsAdic f)
    (hg : QuasiCompact g) (hg' : LocallyOfWeaklyFiniteType g) (hX : X.IsLocallyStablySheafy) :
    QuasiCompact (pullback.fst f g) :=
  hg.of_isPullback_flip (.of_hasPullback f g) hf hg' hX

end BaseChange

/-! ### Points of fibre products -/

section Points

variable {Z X Y S : AdicSpace.{u}}

/-- **Points of a fibre product surject onto compatible pairs** (Huber 1994, Lemma 3.9(i);
Huber 1996, Corollary 1.2.3(iii)(d)): in a pullback square `IsPullback p q f g` in `AdicSpace` with
`f : X ⟶ S` locally of weakly finite type, `g : Y ⟶ S` adic and `Y` locally stably sheafy, every
pair of points `x ∈ X`, `y ∈ Y` with `f(x) = g(y)` is the image of a point `z ∈ Z`. The point `z`
need not be unique. -/
theorem exists_pullback_point {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hs : IsPullback p q f g) (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) (x : X.obj) (y : Y.obj)
    (hxy : f.hom.base x = g.hom.base y) :
    ∃ z, p.hom.base z = x ∧ q.hom.base z = y := by
  -- Choose a complete chart `(U, V)` of `f` at `x` and a stably sheafy affinoid `W ⊆ g⁻¹(V)`
  -- at `y`; then `x` and `y` lift to the affinoid fibre product over `(U, W)`.
  obtain ⟨U, hxU, V, hUV, A, _, _, _, _, _, _, _, SA, PA, hPA,
    C, _, _, _, _, _, _, _, UC, PC, hPC, φ, hφ, hsheafC, eU₀, eV₀, hfac_f⟩ :=
    hf.exists_complete_chart x
  obtain ⟨W, hWss, hyW, hWV⟩ := Opens.isBasis_iff_nbhd.mp hY.isBasis_stablySheafyAffinoidOpens
    (Opens.mem_map.mpr (hxy ▸ hUV hxU) : y ∈ (Opens.map g.hom.base).obj V)
  obtain ⟨x', rfl⟩ : ∃ x' : (X.restrict U).obj, (X.ofRestrict U).hom.base x' = x :=
    ⟨⟨x, hxU⟩, ofRestrict_base_apply X U _⟩
  obtain ⟨y', rfl⟩ : ∃ y' : (Y.restrict W).obj, (Y.ofRestrict W).hom.base y' = y :=
    ⟨⟨y, hyW⟩, ofRestrict_base_apply Y W _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, l, r, -, hpull, hpts⟩ :=
    exists_completedTensor_isPullback_of_chart hφ eU₀ eV₀ hfac_f hg hWss hWV
  obtain ⟨z₀, hz₀x, hz₀y⟩ := hpts x' y' hxy
  have hw : (l ≫ X.ofRestrict U) ≫ f = (r ≫ Y.ofRestrict W) ≫ g := by
    simpa only [Category.assoc] using hpull.w
  refine ⟨(hs.lift _ _ hw).hom.base z₀, ?_, ?_⟩
  · rw [← comp_hom_base_apply, hs.lift_fst, comp_hom_base_apply, hz₀x]
  · rw [← comp_hom_base_apply, hs.lift_snd, comp_hom_base_apply, hz₀y]


/-- For a morphism locally of weakly finite type, base change along an adic morphism from a
locally stably sheafy space pulls back the image on points. -/
theorem range_hom_base_of_isPullback {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hs : IsPullback p q f g) (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) :
    Set.range q.hom.base = g.hom.base ⁻¹' Set.range f.hom.base := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨p.hom.base z, by rw [← comp_hom_base_apply, ← comp_hom_base_apply, hs.w]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, -, hz⟩ := exists_pullback_point hs hf hg hY x y hx
    exact ⟨z, hz⟩

/-- **Surjectivity is stable under adic base change**: in a pullback square `IsPullback p q f g` in
`AdicSpace` with `f : X ⟶ S` locally of weakly finite type and surjective on points, `g : Y ⟶ S`
adic and `Y` locally stably sheafy, the base change `q : Z ⟶ Y` is surjective on points. -/
theorem surjective_hom_base_of_isPullback {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hs : IsPullback p q f g) (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g)
    (hY : Y.IsLocallyStablySheafy) (hsurj : Function.Surjective f.hom.base) :
    Function.Surjective q.hom.base := by
  rw [← Set.range_eq_univ, range_hom_base_of_isPullback hs hf hg hY, hsurj.range_eq]
  exact Set.preimage_univ

end Points

end TauCeti.AdicSpace
