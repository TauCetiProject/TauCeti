/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Open
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Local

import TauCeti.RingTheory.Huber.LocalizationTopology.IdealQuotient

/-!
# Restricting closed immersions over opens of the target

A closed immersion `f : X ⟶ Y` of pre-adic spaces (`TauCeti.PreAdicSpace.IsClosedImmersion`) is
defined by asking for a closed quotient model `Spa(A ⧸ J, (A ⧸ J)⁺) ⟶ Spa(A, A⁺)` over *some* open
neighbourhood of each point of `Y`. This file shows that, when the structure presheaf of `Y` is a
sheaf, closed immersions restrict to closed immersions over every open of `Y`. So being a closed
immersion is local on the target, and it does not depend on the charts used to verify it.

The local input is the restriction of the quotient morphism over a rational subset `R(T/s)` of
`Spa(A, A⁺)`. By Wedhorn's Remark 8.8, `R(T/s)` is `Spa(A⟨T/s⟩, A_U⁺)` and its preimage is
`Spa((A ⧸ J)⟨q(T)/q(s)⟩, (A ⧸ J)_U⁺)`, where `q : A → A ⧸ J` is the quotient map. Under these
identifications the restricted morphism is induced by the quotient mapping
`A⟨T/s⟩ → (A ⧸ J)⟨q(T)/q(s)⟩`
(`TauCeti.Huber.PairOfDefinition.isQuotientMapping_completionLocQuotientPairHom`), whose kernel is
the closure of `J · A⟨T/s⟩`, and a morphism induced by a quotient mapping with closed kernel is a
closed immersion (`isClosedImmersion_presentationLimitPreAdicSpaceComap_of_isQuotientMapping`).
Rational subsets form a basis of the topology, and closed immersions descend along open covers of
the target (`TauCeti.PreAdicSpace.IsClosedImmersion.of_iSup_eq_top`), which gives the general case.

The sheaf condition on the target is used for the morphism `Spa(A⟨T/s⟩, A_U⁺) ⟶ Spa(A, A⁺)` induced
by the structure map, which needs the structure presheaf of its source to be a sheaf.

## Main results

* `isClosedImmersion_restrictPreimage_presentationLimitPreAdicSpaceQuotientComap`: over a
  sheafy `Spa(A, A⁺)`, the quotient morphism restricted over a rational subset is a closed
  immersion.
* `TauCeti.ValuationSpectrum.exists_quotientComap_rationalSubset_square`: if a morphism `f` is the
  quotient morphism over a sheafy `Spa(A, A⁺)`, up to open immersions of the source and the target,
  then over the image of `R(T/s)`, with `T` spanning an open ideal, `f` is induced by a quotient
  mapping between the Huber pairs of two complete affinoid opens
  (`TauCeti.PreAdicSpace.CompleteAffinoidOpen`).
* `TauCeti.PreAdicSpace.IsClosedImmersion.restrictPreimage`: a closed immersion into a sheafy
  pre-adic space restricts to a closed immersion over every open of the target.
* `TauCeti.PreAdicSpace.isClosedImmersion_iff_of_iSup_eq_top`: over a sheafy target, a morphism is
  a closed immersion exactly when its restrictions over the members of an open cover are.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definition 7.22, Proposition 7.38, Remark 8.8
  and §8.3.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace TauCeti

open Huber Huber.PairOfDefinition

universe u

namespace ValuationSpectrum

open PreAdicSpace CompleteAffinoidOpen

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (S : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus) (J : Ideal A)
  (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (S.quotient J).plus))
    (presentationLimitPresheaf (P.quotient J) (S.quotient J).plus))

open scoped Classical in
/-- **The completed square over a rational subset.** Let `(A, A⁺)` be a Huber pair whose structure
presheaf is a sheaf, `J ⊆ A` an ideal with sheafy quotient pair, and `f : X ⟶ Y` a morphism which
restricts to the quotient morphism `Spa(A ⧸ J) ⟶ Spa(A)` along open immersions `kX : Spa(A ⧸ J) ⟶ X`
and `kY : Spa(A) ⟶ Y`. For a rational subset `R(T/s)` of `Spa(A)` with `T` spanning an open ideal,
there are complete affinoid opens `CY` of `Y`, with image `kY(R(T/s))`, and `CX` of `X`, with image
`kX(R(q(T)/q(s)))` for `q : A → A ⧸ J`, over which `f` is induced by a quotient mapping
`π : CY.pair → CX.pair` of Huber pairs. -/
theorem exists_quotientComap_rationalSubset_square {X Y : PreAdicSpace.{u}} {f : X ⟶ Y}
    (kY : presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP ⟶ Y) [IsOpenImmersion kY]
    (kX : presentationLimitPreAdicSpace (P.quotient J) (S.quotient J).plus
      (S.quotient J).isRingOfIntegralElements.isPowerBounded_of_mem
      (P.quotient_ringOfDefinition_le_quotient_plus hP J) ⟶ X) [IsOpenImmersion kX]
    (hk : presentationLimitPreAdicSpaceQuotientComap S P hP J hsheaf ≫ kY = kX ≫ f)
    {T : Finset A} {s : A} (hT : IsOpen (Ideal.span (T : Set A) : Set A))
    (hsA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    ∃ (CY : CompleteAffinoidOpen Y) (CX : CompleteAffinoidOpen X) (π : Pair.Hom CY.pair CX.pair),
      π.IsQuotientMapping ∧
      Set.range CY.hom.base = kY.base '' (spaBasicOpen S.plus T s : Set (spa S.plus)) ∧
      Set.range CX.hom.base = kX.base '' (spaBasicOpen (S.quotient J).plus
        (T.image (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J s) : Set (spa (S.quotient J).plus)) ∧
      CY.pairComap CX π ≫ CY.hom = CX.hom ≫ f := by
  have hT' : ((T.image (Ideal.Quotient.mk J) : Finset (A ⧸ J)) : Set (A ⧸ J)) =
      Ideal.Quotient.mk J '' T := Finset.coe_image
  have hTq : IsOpen (Ideal.span ((T.image (Ideal.Quotient.mk J) : Finset (A ⧸ J)) :
      Set (A ⧸ J)) : Set (A ⧸ J)) := by
    rw [hT', ← Ideal.map_span, Ideal.map_eq_image_of_surjective _ Ideal.Quotient.mk_surjective]
    exact (QuotientRing.isOpenQuotientMap_mk J).isOpenMap _ hT
  have hPq := P.quotient_ringOfDefinition_le_quotient_plus hP J
  have hden := P.hasDenominatorPower_of_isOpen_span T s (Localization.Away s) hT
  -- The top side `A⟨T/s⟩ → (A ⧸ J)⟨q(T)/q(s)⟩` of the square of Huber pairs, for `q : A → A ⧸ J`.
  let π : Pair.Hom (ofRationalLocalization P hP hsA kY T s hT).pair
      (ofRationalLocalization (P.quotient J) hPq hsheaf kX (T.image (Ideal.Quotient.mk J))
        (Ideal.Quotient.mk J s) hTq).pair :=
    P.completionLocQuotientPairHom J T s (Localization.Away s) hT'
      (Localization.Away (Ideal.Quotient.mk J s)) S hP hden
  -- It is compatible with the structure maps of the two completed localizations.
  have hπ : π.comp (toRationalLocalizationHom P hP hsA kY T s hT) =
      (toRationalLocalizationHom (P.quotient J) hPq hsheaf kX (T.image (Ideal.Quotient.mk J))
        (Ideal.Quotient.mk J s) hTq).comp (S.quotientHom J) := by
    rw [toRationalLocalizationHom_def, toRationalLocalizationHom_def]
    exact P.completionLocQuotientPairHom_comp_toCompletionLocHom J T s (Localization.Away s) hT'
      (Localization.Away (Ideal.Quotient.mk J s)) S hP hden
  have hq : presentationLimitPreAdicSpaceQuotientComap S P hP J hsheaf =
      presentationLimitPreAdicSpacePairComap P (P.quotient J) hP hPq hsheaf (S.quotientHom J) := by
    rw [presentationLimitPreAdicSpaceQuotientComap_def, presentationLimitPreAdicSpacePairComap_def]
    exact presentationLimitPreAdicSpaceComap_congr (Pair.Hom.toRingHom_quotientHom S J).symm ..
  refine ⟨ofRationalLocalization P hP hsA kY T s hT,
    ofRationalLocalization (P.quotient J) hPq hsheaf kX (T.image (Ideal.Quotient.mk J))
      (Ideal.Quotient.mk J s) hTq, π,
    P.isQuotientMapping_completionLocQuotientPairHom J T s (Localization.Away s) hT'
      (Localization.Away (Ideal.Quotient.mk J s)) S hP hden,
    range_ofRationalLocalization_hom_base .., range_ofRationalLocalization_hom_base .., ?_⟩
  -- Both composites are `kY` after the morphism induced by one of the two sides of `hπ`.
  rw [ofRationalLocalization_hom, ofRationalLocalization_hom, Category.assoc, ← hk, hq,
    toRationalLocalizationComap_def, toRationalLocalizationComap_def, pairComap,
    ← Category.assoc, ← Category.assoc, ← presentationLimitPreAdicSpacePairComap_comp,
    ← presentationLimitPreAdicSpacePairComap_comp, hπ]

/-- **The quotient morphism restricts to a closed immersion over a rational subset.** Let
`(A, A⁺)` be a Huber pair whose structure presheaf is a sheaf, `J ⊆ A` an ideal with sheafy
quotient pair, and `R(T/s)` a rational subset of `Spa(A, A⁺)` with `T` spanning an open ideal.
Then the quotient morphism `Spa(A ⧸ J, (A ⧸ J)⁺) ⟶ Spa(A, A⁺)`, restricted over `R(T/s)`, is a
closed immersion. The ideal `J` need not be closed: over `R(T/s) ≅ Spa(A⟨T/s⟩, A_U⁺)` the closed
ideal of the quotient model is the closure of `J · A⟨T/s⟩` in `A⟨T/s⟩`. -/
theorem isClosedImmersion_restrictPreimage_presentationLimitPreAdicSpaceQuotientComap
    {T : Finset A} {s : A} (hT : IsOpen (Ideal.span (T : Set A) : Set A))
    (hsheafA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    IsClosedImmersion ((presentationLimitPreAdicSpaceQuotientComap S P hP J hsheaf).restrictPreimage
      (spaBasicOpen S.plus T s)) := by
  -- In the completed square the top side is induced by a quotient mapping with closed kernel,
  -- so it is a closed immersion, and the vertical sides are open immersions.
  classical
  obtain ⟨CY, CX, π, hπ, hv, hu, hsq⟩ :=
    exists_quotientComap_rationalSubset_square S P hP J hsheaf (T := T) (s := s) (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) hT hsheafA
  have hid (Z : PreAdicSpace.{u}) (U : Set Z) : (𝟙 Z : Z ⟶ Z).base '' U = U :=
    Set.EqOn.image_eq_self fun x _ ↦ PreAdicSpace.id_base_apply Z x
  have hvr : Set.range CY.hom.base = (spaBasicOpen S.plus T s : Set (spa S.plus)) :=
    hv.trans (hid _ _)
  have hur : Set.range CX.hom.base = (spaBasicOpen (S.quotient J).plus
      (T.image (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J s) : Set (spa (S.quotient J).plus)) :=
    hu.trans (hid _ _)
  have hcl : IsClosedImmersion (CY.pairComap CX π) := by
    change IsClosedImmersion (presentationLimitPreAdicSpacePairComap CY.pairOfDefinition
      CX.pairOfDefinition CY.le_plus CX.le_plus CX.isSheaf π)
    rw [presentationLimitPreAdicSpacePairComap_def]
    exact isClosedImmersion_presentationLimitPreAdicSpaceComap_of_isQuotientMapping CY.pair
      CY.pairOfDefinition CY.le_plus CX.pairOfDefinition CX.le_plus π hπ
      (isClosed_singleton.preimage π.continuous_toRingHom) CX.isSheaf
  refine (Hom.prop_restrictPreimage_iff_of_isOpenImmersion _ (spaBasicOpen S.plus T s)
    (@IsClosedImmersion.{u}) _ CX.hom CY.hom hvr ?_ hsq).mpr hcl
  -- the preimage of `R(T/s)` under the quotient morphism is `R(q(T)/q(s))`
  rw [hur, coe_presentationLimitPreAdicSpaceQuotientComap_base]
  ext x
  have := Set.ext_iff.mp ((S.quotientHom J).spaComap_preimage_rationalSubset T s) x
  simp only [Pair.Hom.toRingHom_quotientHom] at this
  exact mem_spaBasicOpen.trans (this.symm.trans mem_spaBasicOpen.symm)

end ValuationSpectrum

namespace PreAdicSpace

open ValuationSpectrum

variable {X Y : PreAdicSpace.{u}}

-- Every point `y` of an open `W` of the target has an open neighbourhood `V' ≤ W` over which a
-- closed immersion into a sheafy pre-adic space restricts to a closed immersion: `V'` is the image
-- of a rational subset `R(T/s)` of an affinoid chart `Spa(A, A⁺)` at `y`, and over it the closed
-- immersion is the restriction of the quotient morphism `Spa(A ⧸ J) ⟶ Spa(A)` to `R(T/s)`.
private theorem IsClosedImmersion.exists_le_isClosedImmersion_restrictPreimage {f : X ⟶ Y}
    (hf : IsClosedImmersion f) (hY : isSheafy Y) (W : Opens Y) (y : W) :
    ∃ V' : Opens Y, y.val ∈ V' ∧ V' ≤ W ∧ IsClosedImmersion (f.restrictPreimage V') := by
  obtain ⟨V, hyV, A, _, _, _, _, S, P, hP, J, -, hsheaf, eV, eU, hfac⟩ :=
    (isClosedImmersion_iff f).mp hf y.val
  have hsA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus) :=
    ObjectProperty.prop_of_iso isSheafy eV (isSheafy_restrict _ hY)
  -- a rational open `R(T/s)` of `Spa(A, A⁺)` around the image of `y`, inside the image of `W`
  let O' : Opens (spa S.plus) := (Opens.map eV.inv.base).obj
    ((Opens.map (Y.ofRestrict V.isOpenEmbedding).base).obj W)
  have hinv : eV.inv.base (eV.hom.base ⟨y.val, hyV⟩) = ⟨y.val, hyV⟩ :=
    congrArg (fun g ↦ g.base ⟨y.val, hyV⟩) eV.hom_inv_id
  have hz : eV.hom.base ⟨y.val, hyV⟩ ∈ O' := by
    refine Opens.mem_map.mpr (Opens.mem_map.mpr ?_)
    have h : (Y.ofRestrict V.isOpenEmbedding).base (eV.inv.base (eV.hom.base ⟨y.val, hyV⟩)) =
        y.val := by
      rw [hinv]
      rfl
    exact Eq.mpr (congrArg (· ∈ W) h) y.property
  obtain ⟨R, hR, hzR, hRO⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_spaRationalOpens S.plus) hz
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hR
  -- over the image `V'` of `R(T/s)` in `Y`, `f` is the quotient morphism restricted to `R(T/s)`
  let q := presentationLimitPreAdicSpaceQuotientComap S P hP J hsheaf
  let R : Opens (presentationLimitPreAdicSpace P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP) := spaBasicOpen S.plus T s
  let v := (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP).ofRestrict R.isOpenEmbedding ≫
    eV.inv ≫ Y.ofRestrict V.isOpenEmbedding
  let u := (presentationLimitPreAdicSpace (P.quotient J) (S.quotient J).plus
      (S.quotient J).isRingOfIntegralElements.isPowerBounded_of_mem
      (P.quotient_ringOfDefinition_le_quotient_plus hP J)).ofRestrict
      ((Opens.map q.base).obj R).isOpenEmbedding ≫
    eU.inv ≫ X.ofRestrict ((Opens.map f.base).obj V).isOpenEmbedding
  let V' : Opens Y := ⟨Set.range v.base, v.isOpenEmbedding.isOpen_range⟩
  have w : q.restrictPreimage R ≫ v = u ≫ f := restrictPreimage_comp_eq_of_chart eU eV hfac R
  have hu : Set.range u.base = f.base ⁻¹' (V' : Set Y) :=
    range_restrictPreimage_comp_eq_preimage_range hfac R
  have hV' : IsClosedImmersion (f.restrictPreimage V') :=
    (Hom.prop_restrictPreimage_iff_of_isOpenImmersion f V' (@IsClosedImmersion.{u})
      (q.restrictPreimage R) u v rfl hu w).mpr
      (isClosedImmersion_restrictPreimage_presentationLimitPreAdicSpaceQuotientComap S P hP J
        hsheaf hT hsA)
  have hV'W : (V' : Set Y) ⊆ W := by
    rintro _ ⟨r, rfl⟩
    exact Opens.mem_map.mp (Opens.mem_map.mp (hRO r.property))
  exact ⟨V', ⟨⟨eV.hom.base ⟨y.val, hyV⟩, hzR⟩, congrArg Subtype.val hinv⟩, hV'W, hV'⟩

/-- **A closed immersion restricts to a closed immersion over every open of the target**, when the
target is sheafy: if `f : X ⟶ Y` is a closed immersion and the structure presheaf of `Y` is a
sheaf, then `f⁻¹(W) → W` is a closed immersion for every open `W` of `Y`. So the closed quotient
models of `f` exist over every open of `Y`, not only over the neighbourhoods chosen in the
definition. -/
theorem IsClosedImmersion.restrictPreimage {f : X ⟶ Y} (hf : IsClosedImmersion f)
    (hY : isSheafy Y) (W : Opens Y) : IsClosedImmersion (f.restrictPreimage W) :=
  Hom.prop_restrictPreimage_of_forall_exists_le f (@IsClosedImmersion.{u})
    (fun _ ↦ IsClosedImmersion.of_iSup_eq_top) W
    (hf.exists_le_isClosedImmersion_restrictPreimage hY W)

/-- **Being a closed immersion is local on a sheafy target**: for a morphism `f : X ⟶ Y` into a
pre-adic space with sheaf structure presheaf and an open cover `V` of `Y`, `f` is a closed immersion
exactly when each restriction `f⁻¹(V i) → V i` is. In particular the condition does not depend on
the cover, or on the affinoid charts, used to verify it. -/
theorem isClosedImmersion_iff_of_iSup_eq_top {f : X ⟶ Y} (hY : isSheafy Y) {ι : Type*}
    (V : ι → Opens Y) (hV : iSup V = ⊤) :
    IsClosedImmersion f ↔ ∀ i, IsClosedImmersion (f.restrictPreimage (V i)) :=
  ⟨fun hf i ↦ hf.restrictPreimage hY (V i), IsClosedImmersion.of_iSup_eq_top V hV⟩

end PreAdicSpace

end TauCeti

end
