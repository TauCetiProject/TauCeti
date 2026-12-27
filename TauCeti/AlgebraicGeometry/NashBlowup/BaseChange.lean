/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Etale
public import TauCeti.AlgebraicGeometry.NashBlowup.Basic
public import TauCeti.AlgebraicGeometry.NashModification.BaseChange
public import TauCeti.AlgebraicGeometry.NashModification.Congr

import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale

/-!
# Étale localization and base change of the Nash blowup

Let `X` be a scheme locally of finite type over a Noetherian ring `R`, with Nash blowup `ν : X* ⟶ X`
in dimension `d`. This file compares the Nash blowups of `X` and of a scheme `X'` over `X` in two
cases.

* For an étale morphism `f : X' ⟶ X` over `Spec R`, the Nash blowup of `X'` is the fibre product
  `X* ×_X X'`. No hypothesis on the smooth locus is needed. In particular the Nash blowup of an open
  `V` of `X` is `ν⁻¹(V)`, so Nash blowups can be computed on an open cover.
* For a flat base change `X' = X ×_{Spec R} Spec S` to a reduced ring `S`, the Nash blowup of `X'`
  over `Spec S` is `X* ×_{Spec R} Spec S`, if the smooth locus of dimension `d` is dense in `X`. For
  a field `k` this applies to every extension of `k`, if `X` is pure of dimension `d` with dense
  smooth locus (`TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_iff`). Then `X'` has the same
  properties (`TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_of_isPullback`), and is reduced if
  `X` is (`TauCeti.AlgebraicGeometry.isReduced_of_isPullback_of_dense_smoothLocusOfDim`).

In both cases the isomorphism identifies the Nash cotangent bundles. The common reason is that the
differentials of `X` pull back to those of `X'`, and that the Nash modification commutes with flat
base change.

## Main definitions

* `TauCeti.AlgebraicGeometry.nashBlowupMap`: the morphism `X'* ⟶ X*` over a morphism `X' ⟶ X` along
  which the differentials pull back to the differentials.
* `TauCeti.AlgebraicGeometry.nashBlowupMapCotangentIso`: the Nash cotangent bundle of `X` pulls back
  to that of `X'` along `X'* ⟶ X*`.
* `TauCeti.AlgebraicGeometry.nashBlowupMapOfEtale`: the case of an étale morphism.
* `TauCeti.AlgebraicGeometry.nashBlowupRestrictIso`: the isomorphism `V* ≅ ν⁻¹(V)` for an open `V`.
* `TauCeti.AlgebraicGeometry.nashBlowupBaseChangeMap`: the case of a flat base change.
* `TauCeti.AlgebraicGeometry.nashBlowupBaseChangeIso`: the isomorphism of the Nash blowup of
  `X ×_{Spec R} Spec S` with `X* ×_{Spec R} Spec S`.

## Main results

* `TauCeti.AlgebraicGeometry.isPullback_nashBlowupMapOfEtale` and
  `TauCeti.AlgebraicGeometry.isPullback_nashBlowupBaseChangeMap`: the cartesian squares over `X`.
* `TauCeti.AlgebraicGeometry.isPullback_nashBlowupBaseChangeMap_over`: the cartesian square over
  `Spec S ⟶ Spec R`.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Map

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X' X : Scheme.{u}}
  [X.Over (Spec (.of R))] [X'.Over (Spec (.of S))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))]
  [LocallyOfFinitePresentation (X' ↘ Spec (.of S))] {f : X' ⟶ X}
  (C : CommSq f (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  [IsIso (relativeDifferentialsPullbackHom C)] (d : ℕ)
  (hle : f ⁻¹ᵁ smoothLocusOfDim R X d ≤ smoothLocusOfDim S X' d)
  [IsSchemeTheoreticallyDominant (X'.homOfLE hle)]

/-- The Nash modification of `f^* Ω_{X/R}` along the inverse image of the smooth locus of dimension
`d` of `X` is the Nash blowup of `X'`. -/
private abbrev nashBlowupCongr :
    Scheme.Modules.nashModification ((Scheme.Modules.pullback f).obj (X.relativeDifferentials R)) d
        (f ⁻¹ᵁ smoothLocusOfDim R X d)
        (Scheme.Modules.isFiniteLocallyFree_pullback_preimage f _ _
          (isFiniteLocallyFree_pullback_relativeDifferentials R _))
        (Scheme.Modules.rank_pullback_preimage f _ d _
          (isFiniteLocallyFree_pullback_relativeDifferentials R _)
          (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)) ≅
      nashBlowup S X' d :=
  Scheme.Modules.nashModificationCongr d _ _ (asIso (relativeDifferentialsPullbackHom C)) hle
    (isFiniteLocallyFree_pullback_relativeDifferentials S _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim S X' d _)

/-- **The morphism of Nash blowups over a morphism `f : X' ⟶ X`.** Here `X'` is a scheme over
`Spec S` and `X` a scheme over `Spec R`, the pullback of `Ω_{X/R}` is `Ω_{X'/S}`, and the inverse
image of the smooth locus of dimension `d` of `X` is a scheme-theoretically dense open of that of
`X'`. -/
def nashBlowupMap : nashBlowup S X' d ⟶ nashBlowup R X d :=
  (nashBlowupCongr C d hle).inv ≫
    Scheme.Modules.nashModificationMap f (X.relativeDifferentials R) d (smoothLocusOfDim R X d)
      (isFiniteLocallyFree_pullback_relativeDifferentials R _)
      (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)

/-- The morphism of Nash blowups lies over `f`. -/
@[reassoc (attr := simp)]
theorem nashBlowupMap_nashBlowupHom :
    nashBlowupMap C d hle ≫ nashBlowupHom R X d = nashBlowupHom S X' d ≫ f := by
  simp [nashBlowupMap]

/-- For flat `f` and Noetherian `R`, the Nash blowup of `X'` is the fibre product of `X'` and the
Nash blowup of `X` over `X`. -/
theorem isPullback_nashBlowupMap [Flat f] [IsNoetherianRing R] :
    IsPullback (nashBlowupMap C d hle) (nashBlowupHom S X' d) (nashBlowupHom R X d) f :=
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  .of_iso (Scheme.Modules.isPullback_nashModificationMap f (X.relativeDifferentials R) d
      (smoothLocusOfDim R X d) (isFiniteLocallyFree_pullback_relativeDifferentials R _)
      (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _))
    (nashBlowupCongr C d hle) (.refl _) (.refl _) (.refl _)
    (by simp [nashBlowupMap]) (by simp) (by simp) (by simp)

omit [Algebra R S] in
include hle in
/-- The inverse image in the Nash blowup of `X'` of the smooth locus of dimension `d` of `X` is
scheme-theoretically dense. -/
private theorem isSchemeTheoreticallyDominant_preimage_nashBlowupHom_comp :
    IsSchemeTheoreticallyDominant ((nashBlowupHom S X' d ≫ f) ⁻¹ᵁ smoothLocusOfDim R X d).ι := by
  rw [Scheme.Hom.comp_preimage]
  exact Scheme.Modules.isSchemeTheoreticallyDominant_preimage_nashModificationToBase_of_le
    (X'.relativeDifferentials S) d (smoothLocusOfDim S X' d) _ _ hle

/-- **The Nash cotangent bundles correspond.** The Nash cotangent bundle of `X'` is the pullback of
that of `X` along the morphism of Nash blowups, compatibly with the projections from the
differentials
(`TauCeti.AlgebraicGeometry.nashCotangentπ_nashBlowupMapCotangentIso_hom`). -/
def nashBlowupMapCotangentIso :
    (nashCotangent S X' d).obj ≅
      (Scheme.Modules.pullback (nashBlowupMap C d hle)).obj (nashCotangent R X d).obj :=
  have := isSchemeTheoreticallyDominant_preimage_nashBlowupHom_comp (f := f) d hle
  Scheme.Modules.nashModificationQuotientPullbackIso (X.relativeDifferentials R) d
    (smoothLocusOfDim R X d) (isFiniteLocallyFree_pullback_relativeDifferentials R _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)
    (nashBlowupHom S X' d ≫ f)
    ((Scheme.Modules.pullbackComp (nashBlowupHom S X' d) f).inv.app (X.relativeDifferentials R) ≫
      (Scheme.Modules.pullback (nashBlowupHom S X' d)).map (relativeDifferentialsPullbackHom C) ≫
      nashCotangentπ S X' d)
    (Scheme.Modules.rank_nashModificationQuotient _ _ _ _ _) (nashBlowupMap C d hle)
    (nashBlowupMap_nashBlowupHom C d hle)

/-- The identification of the Nash cotangent bundles is compatible with the projections and with the
identification `f^* Ω_{X/R} ≅ Ω_{X'/S}`. -/
@[reassoc]
theorem nashCotangentπ_nashBlowupMapCotangentIso_hom :
    (Scheme.Modules.pullback (nashBlowupHom S X' d)).map (relativeDifferentialsPullbackHom C) ≫
        nashCotangentπ S X' d ≫ (nashBlowupMapCotangentIso C d hle).hom =
      (Scheme.Modules.pullbackComp (nashBlowupHom S X' d) f).hom.app (X.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackCongr (nashBlowupMap_nashBlowupHom C d hle).symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp (nashBlowupMap C d hle) (nashBlowupHom R X d)).inv.app _ ≫
        (Scheme.Modules.pullback (nashBlowupMap C d hle)).map (nashCotangentπ R X d) := by
  have := isSchemeTheoreticallyDominant_preimage_nashBlowupHom_comp (f := f) d hle
  have h := Scheme.Modules.comp_nashModificationQuotientPullbackIso_hom
    (X.relativeDifferentials R) d (smoothLocusOfDim R X d)
    (isFiniteLocallyFree_pullback_relativeDifferentials R _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)
    (nashBlowupHom S X' d ≫ f)
    ((Scheme.Modules.pullbackComp (nashBlowupHom S X' d) f).inv.app (X.relativeDifferentials R) ≫
      (Scheme.Modules.pullback (nashBlowupHom S X' d)).map (relativeDifferentialsPullbackHom C) ≫
      nashCotangentπ S X' d)
    (Scheme.Modules.rank_nashModificationQuotient _ _ _ _ _) (nashBlowupMap C d hle)
    (nashBlowupMap_nashBlowupHom C d hle)
  rw [← h]
  simp [nashBlowupMapCotangentIso]

end Map

section Etale

variable (R : Type u) [CommRing R] {X' X : Scheme.{u}} [X'.Over (Spec (.of R))]
  [X.Over (Spec (.of R))] [LocallyOfFinitePresentation (X' ↘ Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (f : X' ⟶ X) [Etale f]
  [f.IsOver (Spec (.of R))] (d : ℕ)

omit [LocallyOfFinitePresentation (X' ↘ Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))] in
/-- Differentials pull back to differentials along an étale morphism. -/
private theorem isIso_relativeDifferentialsPullbackHom_of_etale :
    IsIso (relativeDifferentialsPullbackHom (f.commSq_specMap_algebraMap_self R)) := by
  rw [← cotangentMap_eq_relativeDifferentialsPullbackHom]
  infer_instance

/-- The inclusion of the inverse image of the smooth locus of dimension `d` of `X` into that of `X'`
is an isomorphism for an étale morphism, hence scheme-theoretically dominant. -/
private theorem isSchemeTheoreticallyDominant_homOfLE_of_etale :
    IsSchemeTheoreticallyDominant
      (X'.homOfLE (preimage_smoothLocusOfDim_eq_of_etale R f d).le) := by
  rw [← X'.isoOfEq_hom (preimage_smoothLocusOfDim_eq_of_etale R f d)]
  infer_instance

/-- **The morphism of Nash blowups over an étale morphism.** -/
def nashBlowupMapOfEtale : nashBlowup R X' d ⟶ nashBlowup R X d :=
  have := isIso_relativeDifferentialsPullbackHom_of_etale R f
  have := isSchemeTheoreticallyDominant_homOfLE_of_etale R f d
  nashBlowupMap (f.commSq_specMap_algebraMap_self R) d
    (preimage_smoothLocusOfDim_eq_of_etale R f d).le

/-- The morphism of Nash blowups over an étale morphism `f` lies over `f`. -/
@[reassoc (attr := simp)]
theorem nashBlowupMapOfEtale_nashBlowupHom :
    nashBlowupMapOfEtale R f d ≫ nashBlowupHom R X d = nashBlowupHom R X' d ≫ f :=
  have := isIso_relativeDifferentialsPullbackHom_of_etale R f
  have := isSchemeTheoreticallyDominant_homOfLE_of_etale R f d
  nashBlowupMap_nashBlowupHom _ d _

/-- **The Nash blowup commutes with étale localization.** For an étale morphism `f : X' ⟶ X` over a
Noetherian ring, the Nash blowup of `X'` is the fibre product of `X'` and the Nash blowup of `X`
over `X`. -/
theorem isPullback_nashBlowupMapOfEtale [IsNoetherianRing R] :
    IsPullback (nashBlowupMapOfEtale R f d) (nashBlowupHom R X' d) (nashBlowupHom R X d) f :=
  have := isIso_relativeDifferentialsPullbackHom_of_etale R f
  have := isSchemeTheoreticallyDominant_homOfLE_of_etale R f d
  isPullback_nashBlowupMap _ d _

/-- Along the morphism of Nash blowups over an étale morphism, the Nash cotangent bundle of `X`
pulls back to that of `X'`. -/
def nashBlowupMapOfEtaleCotangentIso :
    (nashCotangent R X' d).obj ≅
      (Scheme.Modules.pullback (nashBlowupMapOfEtale R f d)).obj (nashCotangent R X d).obj :=
  have := isIso_relativeDifferentialsPullbackHom_of_etale R f
  have := isSchemeTheoreticallyDominant_homOfLE_of_etale R f d
  nashBlowupMapCotangentIso _ d _

/-- The identification of the Nash cotangent bundles over an étale morphism `f` is compatible with
the projections and the cotangent map `f^* Ω_{X/R} ≅ Ω_{X'/R}`. -/
@[reassoc]
theorem nashCotangentπ_nashBlowupMapOfEtaleCotangentIso_hom :
    (Scheme.Modules.pullback (nashBlowupHom R X' d)).map (cotangentMap R f) ≫
        nashCotangentπ R X' d ≫ (nashBlowupMapOfEtaleCotangentIso R f d).hom =
      (Scheme.Modules.pullbackComp (nashBlowupHom R X' d) f).hom.app (X.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackCongr (nashBlowupMapOfEtale_nashBlowupHom R f d).symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp (nashBlowupMapOfEtale R f d) (nashBlowupHom R X d)).inv.app _ ≫
        (Scheme.Modules.pullback (nashBlowupMapOfEtale R f d)).map (nashCotangentπ R X d) := by
  have := isIso_relativeDifferentialsPullbackHom_of_etale R f
  have := isSchemeTheoreticallyDominant_homOfLE_of_etale R f d
  rw [cotangentMap_eq_relativeDifferentialsPullbackHom R f (f.commSq_specMap_algebraMap_self R)]
  exact nashCotangentπ_nashBlowupMapCotangentIso_hom _ d _

end Etale

section Opens

variable (R : Type u) [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (V : X.Opens) (d : ℕ)

/-- **The Nash blowup is local.** For an open `V` of a scheme `X` locally of finite type over a
Noetherian ring, the Nash blowup of `V` is the part `ν⁻¹(V)` of the Nash blowup of `X`. -/
def nashBlowupRestrictIso : nashBlowup R V d ≅ (nashBlowupHom R X d ⁻¹ᵁ V).toScheme :=
  (isPullback_nashBlowupMapOfEtale R V.ι d).isoIsPullback _ _
    (isPullback_morphismRestrict (nashBlowupHom R X d) V).flip

/-- The isomorphism `V* ≅ ν⁻¹(V)`, followed by the inclusion of `ν⁻¹(V)`, is the morphism of Nash
blowups over the inclusion of `V`. -/
@[reassoc (attr := simp)]
theorem nashBlowupRestrictIso_hom_ι :
    (nashBlowupRestrictIso R V d).hom ≫ (nashBlowupHom R X d ⁻¹ᵁ V).ι =
      nashBlowupMapOfEtale R V.ι d :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The isomorphism `V* ≅ ν⁻¹(V)` lies over `V`. -/
@[reassoc (attr := simp)]
theorem nashBlowupRestrictIso_hom_morphismRestrict :
    (nashBlowupRestrictIso R V d).hom ≫ nashBlowupHom R X d ∣_ V = nashBlowupHom R V d :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- The isomorphism `ν⁻¹(V) ≅ V*` lies over `V`. -/
@[reassoc (attr := simp)]
theorem nashBlowupRestrictIso_inv_nashBlowupHom :
    (nashBlowupRestrictIso R V d).inv ≫ nashBlowupHom R V d = nashBlowupHom R X d ∣_ V :=
  IsPullback.isoIsPullback_inv_snd _ _ _ _

/-- The isomorphism `ν⁻¹(V) ≅ V*`, followed by the morphism of Nash blowups over the inclusion of
`V`, is the inclusion of `ν⁻¹(V)`. -/
@[reassoc (attr := simp)]
theorem nashBlowupRestrictIso_inv_nashBlowupMapOfEtale :
    (nashBlowupRestrictIso R V d).inv ≫ nashBlowupMapOfEtale R V.ι d =
      (nashBlowupHom R X d ⁻¹ᵁ V).ι :=
  IsPullback.isoIsPullback_inv_fst _ _ _ _

end Opens

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [IsNoetherianRing R] [_root_.IsReduced S] {X' X : Scheme.{u}} [X.Over (Spec (.of R))]
  [X'.Over (Spec (.of S))] [LocallyOfFinitePresentation (X ↘ Spec (.of R))]
  [LocallyOfFinitePresentation (X' ↘ Spec (.of S))] {g : X' ⟶ X}
  (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))) {d : ℕ}
  (hX : Dense (smoothLocusOfDim R X d : Set X))

/-- **The morphism of Nash blowups over a flat base change** `X' = X ×_{Spec R} Spec S ⟶ X`, for
Noetherian `R` and reduced `S`, if the smooth locus of dimension `d` is dense in `X`. The Nash
blowup of `X'` is taken over `Spec S`. -/
def nashBlowupBaseChangeMap : nashBlowup S X' d ⟶ nashBlowup R X d :=
  have := isIso_relativeDifferentialsPullbackHom H
  have := isSchemeTheoreticallyDominant_homOfLE_smoothLocusOfDim_of_isPullback H hX
  nashBlowupMap H.toCommSq d (preimage_smoothLocusOfDim_le_of_isPullback H d)

/-- The morphism of Nash blowups over a base change lies over the projection `X' ⟶ X`. -/
@[reassoc (attr := simp)]
theorem nashBlowupBaseChangeMap_nashBlowupHom :
    nashBlowupBaseChangeMap H hX ≫ nashBlowupHom R X d = nashBlowupHom S X' d ≫ g :=
  have := isIso_relativeDifferentialsPullbackHom H
  have := isSchemeTheoreticallyDominant_homOfLE_smoothLocusOfDim_of_isPullback H hX
  nashBlowupMap_nashBlowupHom _ d _

/-- **The Nash blowup commutes with flat base change**: the Nash blowup of `X'` is the fibre product
of `X'` and the Nash blowup of `X` over `X`. -/
theorem isPullback_nashBlowupBaseChangeMap :
    IsPullback (nashBlowupBaseChangeMap H hX) (nashBlowupHom S X' d) (nashBlowupHom R X d) g :=
  have := isIso_relativeDifferentialsPullbackHom H
  have := isSchemeTheoreticallyDominant_homOfLE_smoothLocusOfDim_of_isPullback H hX
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr ‹_›)
  have : Flat g := MorphismProperty.of_isPullback H.flip this
  isPullback_nashBlowupMap _ d _

/-- **The Nash blowup commutes with flat base change**, as a cartesian square over
`Spec S ⟶ Spec R`. For a field `k` and an extension `k'` of `k` this says that `(X_{k'})*` is
`(X*)_{k'}`. -/
theorem isPullback_nashBlowupBaseChangeMap_over :
    IsPullback (nashBlowupBaseChangeMap H hX) (nashBlowup S X' d ↘ Spec (.of S))
      (nashBlowup R X d ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [← HomIsOver.comp_over (f := nashBlowupHom S X' d) (S := Spec (.of S)),
    ← HomIsOver.comp_over (f := nashBlowupHom R X d) (S := Spec (.of R))]
  exact (isPullback_nashBlowupBaseChangeMap H hX).paste_vert H

/-- **Base change of the Nash blowup.** For `X' = X ×_{Spec R} Spec S`, with `S` a reduced flat
algebra over the Noetherian ring `R`, the isomorphism `X'* ≅ X* ×_{Spec R} Spec S`, if the smooth
locus of dimension `d` is dense in `X`. -/
def nashBlowupBaseChangeIso :
    nashBlowup S X' d ≅ pullback (nashBlowup R X d ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (isPullback_nashBlowupBaseChangeMap_over H hX).isoPullback

/-- The base change isomorphism, followed by the first projection, is the morphism of Nash blowups
over `X' ⟶ X`. -/
@[reassoc (attr := simp)]
theorem nashBlowupBaseChangeIso_hom_fst :
    (nashBlowupBaseChangeIso H hX).hom ≫ pullback.fst _ _ = nashBlowupBaseChangeMap H hX :=
  (isPullback_nashBlowupBaseChangeMap_over H hX).isoPullback_hom_fst

/-- The base change isomorphism lies over `Spec S`. -/
@[reassoc (attr := simp)]
theorem nashBlowupBaseChangeIso_hom_snd :
    (nashBlowupBaseChangeIso H hX).hom ≫ pullback.snd _ _ = nashBlowup S X' d ↘ Spec (.of S) :=
  (isPullback_nashBlowupBaseChangeMap_over H hX).isoPullback_hom_snd

/-- Along the morphism of Nash blowups over a base change `X' ⟶ X`, the Nash cotangent bundle of `X`
pulls back to that of `X'`. -/
def nashBlowupBaseChangeMapCotangentIso :
    (nashCotangent S X' d).obj ≅
      (Scheme.Modules.pullback (nashBlowupBaseChangeMap H hX)).obj (nashCotangent R X d).obj :=
  have := isIso_relativeDifferentialsPullbackHom H
  have := isSchemeTheoreticallyDominant_homOfLE_smoothLocusOfDim_of_isPullback H hX
  nashBlowupMapCotangentIso _ d _

/-- The identification of the Nash cotangent bundles over a base change `g : X' ⟶ X` is compatible
with the projections and the base change isomorphism `g^* Ω_{X/R} ≅ Ω_{X'/S}`. -/
@[reassoc]
theorem nashCotangentπ_nashBlowupBaseChangeMapCotangentIso_hom :
    (Scheme.Modules.pullback (nashBlowupHom S X' d)).map
          (relativeDifferentialsBaseChangeIso H).hom ≫
        nashCotangentπ S X' d ≫ (nashBlowupBaseChangeMapCotangentIso H hX).hom =
      (Scheme.Modules.pullbackComp (nashBlowupHom S X' d) g).hom.app (X.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackCongr
          (nashBlowupBaseChangeMap_nashBlowupHom H hX).symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp (nashBlowupBaseChangeMap H hX)
          (nashBlowupHom R X d)).inv.app _ ≫
        (Scheme.Modules.pullback (nashBlowupBaseChangeMap H hX)).map (nashCotangentπ R X d) := by
  have := isIso_relativeDifferentialsPullbackHom H
  have := isSchemeTheoreticallyDominant_homOfLE_smoothLocusOfDim_of_isPullback H hX
  rw [relativeDifferentialsBaseChangeIso_hom]
  exact nashCotangentπ_nashBlowupMapCotangentIso_hom _ d _

end BaseChange

end

end TauCeti.AlgebraicGeometry
