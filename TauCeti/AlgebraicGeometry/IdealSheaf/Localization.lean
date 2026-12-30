/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Closed subschemes over a local spectrum

The ideal sheaf of a reduced closed point pulls back to the ideal of the residue-field morphism
on the spectrum of the local ring. This identifies the centre of any scheme-theoretic fibre
over the point after localization. More generally, localizing the base of a closed subscheme
at a point preserves that subscheme if its support maps into the generizations of the point.
An isomorphism away from a closed point localizes to an isomorphism away from the closed point
of its local spectrum. Reduced closed subschemes stay reduced under this base change, so vanishing
ideals pull back to vanishing ideals
(`CategoryTheory.IsPullback.comap_vanishingIdeal_of_fromSpecStalk`).

Adapted from `QPainleve/AlgebraicGeometry/IdealSheaf/ResidueField.lean` in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- Localizing the ideal sheaf of a reduced closed point gives the kernel ideal of the residue
map on its local spectrum. -/
theorem ker_fromSpecResidueField_comap_fromSpecStalk (X : Scheme.{u}) {p : X}
    (hp : IsClosed ({p} : Set X)) :
    (X.fromSpecResidueField p).ker.comap (X.fromSpecStalk p) = (Spec.map (X.residue p)).ker := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hp
  have h : IsPullback (Spec.map (X.residue p)) (𝟙 _) (X.fromSpecStalk p)
      (X.fromSpecResidueField p) :=
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (snd := Spec.map (X.residue p))
      ⟨by simp [fromSpecResidueField]⟩).flip
  exact (IdealSheafData.ker_eq_comap_of_isPullback _ h).symm

namespace IdealSheafData

variable {X S : Scheme.{u}}

/-- Localizing the base of `f : X ⟶ S` at `s` preserves the closed subscheme of `I` if its
support maps into the generizations of `s`. In particular, this applies to every positive
thickening of a closed subscheme supported over `s`. -/
theorem isIso_subschemeMap_comap_fromSpecStalk (I : X.IdealSheafData) (f : X ⟶ S) {s : S}
    (hs : ∀ x ∈ (I.support : Set X), f x ⤳ s) :
    IsIso (subschemeMap (I.comap (pullback.fst f (S.fromSpecStalk s))) I
      (pullback.fst f (S.fromSpecStalk s)) (I.le_map_comap _)) :=
  (I.isPullback_subschemeMap_comap f (IsPullback.of_hasPullback f (S.fromSpecStalk s)))
    |>.isIso_fst_of_fromSpecStalk fun x ↦ hs _ (I.range_subschemeι ▸ Set.mem_range_self x)

end IdealSheafData

namespace Hom

open IdealSheafData

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {p : Y}

local notation "s" => Y.fromSpecStalk p
local notation "a" => pullback.fst f s
local notation "g" => pullback.snd f s
local notation "J" => Hom.ker (Y.fromSpecResidueField p)
local notation "K" => Hom.ker (Spec.map (Y.residue p))

/-- Localizing at a closed point identifies the pullback of its fibre with the closed fibre of
the localized morphism, as ideal sheaves. -/
theorem comap_ker_residue_pullback_snd_fromSpecStalk (hp : IsClosed ({p} : Set Y)) :
    (K).comap g = ((J).comap f).comap a := by
  rw [← Y.ker_fromSpecResidueField_comap_fromSpecStalk hp, ← comap_comp, ← pullback.condition,
    comap_comp]

/-- If `f` is an isomorphism away from a closed point, its localization at that point is
an isomorphism off the closed point of the local spectrum.

Adapted from `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Localization.lean`
in [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0). -/
theorem support_ker_residue_compl_le_isoLocus_pullback_snd_fromSpecStalk
    (hp : IsClosed ({p} : Set Y)) (hU : (J).support.compl ≤ f.isoLocus) :
    (K).support.compl ≤ (g).isoLocus := by
  rw [← Y.ker_fromSpecResidueField_comap_fromSpecStalk hp, support_comap]
  exact ((Y.fromSpecStalk p).preimage_mono hU).trans
    (f.preimage_isoLocus_le_of_isPullback (IsPullback.of_hasPullback f s).flip)

end Hom

end AlgebraicGeometry.Scheme

namespace CategoryTheory.IsPullback

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

variable {S Y Y' : Scheme.{u}} {s : S} {g : Y ⟶ Y'} {p : Y ⟶ Spec (S.presheaf.stalk s)}
  {q : Y' ⟶ S}

/-- **Reduced closed subschemes pull back to reduced closed subschemes along the localization at a
point.** In a cartesian square `h : IsPullback g p q ι` over `ι : Spec 𝒪_{S,s} ⟶ S`, the vanishing
ideal of a closed subset `Z` of `Y'` pulls back along `g` to the vanishing ideal of `g ⁻¹' Z`. The
closed subscheme it cuts out is the base change along `ι` of the reduced closed subscheme on `Z`,
which is reduced. -/
theorem comap_vanishingIdeal_of_fromSpecStalk (h : IsPullback g p q (S.fromSpecStalk s))
    (Z : Closeds Y') :
    (vanishingIdeal Z).comap g = vanishingIdeal ⟨g ⁻¹' Z, Z.isClosed'.preimage g.continuous⟩ := by
  set I := vanishingIdeal Z
  have hI := I.isPullback_subschemeMap_comap q h
  have : IsReduced (pullback (I.subschemeι ≫ q) (S.fromSpecStalk s)) :=
    Scheme.isReduced_pullback_fromSpecStalk _ _
  have : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion hI.isoPullback.hom
  rw [← (I.comap g).vanishingIdeal_support_of_isReduced]
  congr 1
  ext z
  simp [Scheme.IdealSheafData.support_comap, I]

/-- In a cartesian square `h : IsPullback g p q ι` over `ι : Spec 𝒪_{S,s} ⟶ S`, the vanishing
ideal of the closure of `g y` pulls back along `g` to the vanishing ideal of the closure of `y`.
For a closed point `y` over the closed point of `Spec 𝒪_{S,s}`, with `s` closed, these are the
reduced closed points `g y` and `y`
(`CategoryTheory.IsPullback.isClosed_singleton_apply_iff_of_fromSpecStalk`). -/
theorem comap_vanishingIdeal_closure_singleton_apply_of_fromSpecStalk
    (h : IsPullback g p q (S.fromSpecStalk s)) (y : Y) :
    (vanishingIdeal ⟨closure {g y}, isClosed_closure⟩).comap g =
      vanishingIdeal ⟨closure {y}, isClosed_closure⟩ := by
  have : IsPreimmersion g := MorphismProperty.of_isPullback h.flip inferInstance
  rw [h.comap_vanishingIdeal_of_fromSpecStalk]
  congr 1
  ext z
  simp only [Closeds.coe_mk, g.isEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_singleton]

end CategoryTheory.IsPullback
