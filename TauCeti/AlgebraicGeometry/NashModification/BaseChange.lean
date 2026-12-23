/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
public import TauCeti.AlgebraicGeometry.NashModification.Basic

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

/-!
# Restriction and flat base change of the Nash modification

Let `F` be a quasi-coherent sheaf on a scheme `X` which is finite locally free of constant rank `r`
over an open `U`, and let `g : X' ⟶ X` be a morphism. Then `g^* F` is finite locally free of rank
`r` over `g⁻¹(U)`, and the morphisms `σ_{g⁻¹(U)}` and `σ_U` to the Grassmannians of `g^* F` and `F`
are compatible with `g`. So there is a morphism of Nash modifications
`N(X', g^* F, r, g⁻¹(U)) ⟶ N(X, F, r, U)` over `g`
(`AlgebraicGeometry.Scheme.Modules.nashModificationMap`), along which the rank-`r` quotient of `F`
on `N(X, F, r, U)` pulls back to that of `g^* F` on `N(X', g^* F, r, g⁻¹(U))`
(`AlgebraicGeometry.Scheme.Modules.nashModificationMapQuotientIso`).

If `g` is flat and the inclusion of `U` is quasi-compact, for instance if `X` is locally
Noetherian, the scheme-theoretic image of `σ_U` commutes with the base change along `g`, and the
square formed by this morphism and the projections to `X'` and `X` is cartesian
(`AlgebraicGeometry.Scheme.Modules.isPullback_nashModificationMap`): the Nash modification
commutes with flat base change, and in particular with restriction to an open `V` of `X`.

If moreover `X` is reduced and `U` is dense in `X`, then `g⁻¹(U)` is dense in `X'`
(`AlgebraicGeometry.Scheme.Hom.dense_preimage_of_flat`).

Flatness is needed. For the ideal sheaf `F` of the origin of the affine plane, `r = 1` and `U` the
complement of the origin, the Nash modification is the blowup of the origin. Its fibre over the
origin is a projective line, while the Nash modification of the fibre of `F` along the empty open is
empty.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.nashModificationMap`: the morphism from the Nash modification
  of `g^* F` to that of `F`, for any `g`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationMapQuotientIso`: its compatibility with the
  universal quotients.
* `AlgebraicGeometry.Scheme.Modules.nashModificationBaseChangeIso`: for flat `g`, the isomorphism
  of `N(X', g^* F, r, g⁻¹(U))` with the fibre product of `N(X, F, r, U)` and `X'` over `X`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationRestrictOpenIso`: for an open `V` of `X`, the
  isomorphism of `N(V, F|_V, r, U ∩ V)` with the part of `N(X, F, r, U)` over `V`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.ker_nashModificationSection_pullback`: for flat `g`, the ideal
  of `N(X', g^* F, r, g⁻¹(U))` in `G(r, g^* F)` is the inverse image of that of `N(X, F, r, U)`.
* `AlgebraicGeometry.Scheme.Modules.isPullback_nashModificationMap`: the cartesian square.
* `AlgebraicGeometry.Scheme.Modules.isReduced_pullback_nashModificationToBase`: for flat `g` and
  reduced `X'`, the base change of `N(X, F, r, U)` to `X'` is reduced.

## References

* The Stacks Project, Tag 01R8 for the restriction of scheme-theoretic images to opens and
  Tag 081I for their flat base change.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

namespace Modules

noncomputable section

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (F : X.Modules)

/-- The restriction to `g⁻¹(U)` of the pullback `g^* F` is the pullback of `F|_U` along the
restriction `g⁻¹(U) ⟶ U` of `g`. -/
private def pullbackPreimageIso (U : X.Opens) :
    (pullback (g ∣_ U)).obj ((pullback U.ι).obj F) ≅
      (pullback (g ⁻¹ᵁ U).ι).obj ((pullback g).obj F) :=
  (pullbackComp (g ∣_ U) U.ι).app F ≪≫ (pullbackCongr (morphismRestrict_ι g U)).app F ≪≫
    ((pullbackComp (g ⁻¹ᵁ U).ι g).app F).symm

variable [F.IsQuasicoherent] (r : ℕ) (U : X.Opens)
  (hF : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U.ι).obj F, hF⟩ x = r)

omit [F.IsQuasicoherent] in
include hF in
/-- If `F` is finite locally free over `U`, then `g^* F` is finite locally free over `g⁻¹(U)`. -/
theorem isFiniteLocallyFree_pullback_preimage :
    Scheme.Modules.isFiniteLocallyFree (g ⁻¹ᵁ U)
      ((pullback (g ⁻¹ᵁ U).ι).obj ((pullback g).obj F)) :=
  (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso (pullbackPreimageIso g F U)
    (isFiniteLocallyFree_pullback (g ∣_ U) hF)

omit [F.IsQuasicoherent] in
include hr in
/-- If `F` is finite locally free of constant rank `r` over `U`, then so is `g^* F` over
`g⁻¹(U)`. -/
theorem rank_pullback_preimage (x : (g ⁻¹ᵁ U).toScheme) :
    FiniteLocallyFreeSheaf.rank ⟨(pullback (g ⁻¹ᵁ U).ι).obj ((pullback g).obj F),
      isFiniteLocallyFree_pullback_preimage g F U hF⟩ x = r := by
  rw [← FiniteLocallyFreeSheaf.rank_eq_of_iso
      (E := ⟨_, isFiniteLocallyFree_pullback (g ∣_ U) hF⟩) (pullbackPreimageIso g F U),
    FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply (g ∣_ U) ⟨_, hF⟩, hr]

/-- The morphisms `σ_{g⁻¹(U)}` and `σ_U` to the Grassmannians of `g^* F` and of `F` are compatible
with `g`. -/
@[reassoc]
theorem nashModificationSection_pullbackGrassmannianHom :
    nashModificationSection ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF) (rank_pullback_preimage g F r U hF hr) ≫
        g.pullbackGrassmannianHom F r =
      g ∣_ U ≫ nashModificationSection F r U hF hr :=
  eq_comp_nashModificationSection F r U hF hr (g ∣_ U) _ (by simp)

/-- The square formed by `σ_{g⁻¹(U)}`, `σ_U` and the base change morphism of Grassmannians is
cartesian. -/
theorem isPullback_nashModificationSection :
    IsPullback (g ∣_ U)
      (nashModificationSection ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF) (rank_pullback_preimage g F r U hF hr))
      (nashModificationSection F r U hF hr) (g.pullbackGrassmannianHom F r) :=
  .of_bot (by simpa using isPullback_morphismRestrict g U)
    (nashModificationSection_pullbackGrassmannianHom g F r U hF hr).symm
    (g.isPullback_pullbackGrassmannianHom F r).flip

/-- **Functoriality of the Nash modification in the base.** For a morphism `g : X' ⟶ X`, the
morphism `N(X', g^* F, r, g⁻¹(U)) ⟶ N(X, F, r, U)` over `g`, the restriction of the base change
morphism of Grassmannians. -/
def nashModificationMap :
    nashModification ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF) (rank_pullback_preimage g F r U hF hr) ⟶
      nashModification F r U hF hr :=
  IsClosedImmersion.lift (nashModificationι F r U hF hr)
    (nashModificationι ((pullback g).obj F) r (g ⁻¹ᵁ U) _ _ ≫ g.pullbackGrassmannianHom F r) (by
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_imageι_comp,
        nashModificationSection_pullbackGrassmannianHom]
      exact Scheme.Hom.le_ker_comp _ _)

/-- The morphism of Nash modifications is the restriction of the base change morphism of
Grassmannians. -/
@[reassoc (attr := simp)]
theorem nashModificationMap_nashModificationι :
    nashModificationMap g F r U hF hr ≫ nashModificationι F r U hF hr =
      nashModificationι ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF) (rank_pullback_preimage g F r U hF hr) ≫
        g.pullbackGrassmannianHom F r :=
  IsClosedImmersion.lift_fac _ _ _

/-- The morphism of Nash modifications lies over `g`. -/
@[reassoc (attr := simp)]
theorem nashModificationMap_nashModificationToBase :
    nashModificationMap g F r U hF hr ≫ nashModificationToBase F r U hF hr =
      nashModificationToBase ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF) (rank_pullback_preimage g F r U hF hr) ≫
        g := by
  rw [← nashModificationι_grassmannianToBase, nashModificationMap_nashModificationι_assoc,
    g.pullbackGrassmannianHom_toBase, nashModificationι_grassmannianToBase_assoc]

/-- Over `U`, the morphism of Nash modifications is the restriction `g⁻¹(U) ⟶ U` of `g`. -/
@[reassoc (attr := simp)]
theorem toNashModification_nashModificationMap :
    toNashModification ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF) (rank_pullback_preimage g F r U hF hr) ≫
        nashModificationMap g F r U hF hr =
      g ∣_ U ≫ toNashModification F r U hF hr := by
  rw [← cancel_mono (nashModificationι F r U hF hr), Category.assoc, Category.assoc,
    nashModificationMap_nashModificationι, Scheme.Hom.toImage_imageι_assoc,
    Scheme.Hom.toImage_imageι, nashModificationSection_pullbackGrassmannianHom]

/-! ### Compatibility with the universal quotients -/

/-- The quotient of the pullback of `g^* F` to `N(X', g^* F, r, g⁻¹(U))` obtained by pulling back
the rank-`r` quotient of `F` on `N(X, F, r, U)` along `nashModificationMap`. -/
private def nashModificationMapQuotientπ :
    (pullback (nashModificationToBase ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF)
        (rank_pullback_preimage g F r U hF hr))).obj ((pullback g).obj F) ⟶
      ((FiniteLocallyFreeSheaf.pullback (nashModificationMap g F r U hF hr)).obj
        ((nashModificationToBase F r U hF hr).grassmannianClassifiedQuotient
          (nashModificationι F r U hF hr)
          (nashModificationι_grassmannianToBase F r U hF hr))).obj :=
  (pullbackComp _ g).hom.app F ≫
    (pullbackCongr (nashModificationMap_nashModificationToBase g F r U hF hr).symm).hom.app F ≫
    (pullbackComp (nashModificationMap g F r U hF hr) (nashModificationToBase F r U hF hr)).inv.app
      F ≫
    (pullback (nashModificationMap g F r U hF hr)).map
      ((nashModificationToBase F r U hF hr).grassmannianClassifiedQuotientπ _ _) ≫
    ((FiniteLocallyFreeSheaf.pullbackCompιIso _).app _).inv

private instance epi_nashModificationMapQuotientπ :
    Epi (nashModificationMapQuotientπ g F r U hF hr) := by
  have := (pullbackPushforwardAdjunction (nashModificationMap g F r U hF hr)).isLeftAdjoint
  rw [nashModificationMapQuotientπ]
  infer_instance

/-- The pulled-back quotient is classified by the inclusion of `N(X', g^* F, r, g⁻¹(U))` into the
Grassmannian of `g^* F`: both morphisms lie over the projection to `X'`, so they agree on the
scheme-theoretically dense `g⁻¹(U)`. -/
private theorem grassmannianClassifyingHom_nashModificationMapQuotientπ
    (hk : ∀ x, ((FiniteLocallyFreeSheaf.pullback (nashModificationMap g F r U hF hr)).obj
        ((nashModificationToBase F r U hF hr).grassmannianClassifiedQuotient
          (nashModificationι F r U hF hr)
          (nashModificationι_grassmannianToBase F r U hF hr))).rank x = r) :
    nashModificationι ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF) (rank_pullback_preimage g F r U hF hr) =
      (nashModificationMapQuotientπ g F r U hF hr).grassmannianClassifyingHom hk := by
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant
    (toNashModification ((pullback g).obj F) r (g ⁻¹ᵁ U) _ _)
    (grassmannianToBase ((pullback g).obj F) r) (by simp) ?_
  rw [Scheme.Hom.toImage_imageι]
  exact (eq_nashModificationSection _ _ _ _ _ _ (by simp)).symm

/-- **Compatibility with the universal quotients.** On `N(X', g^* F, r, g⁻¹(U))`, the rank-`r`
quotient of the pullback of `g^* F` classified by the inclusion into the Grassmannian is the
pullback along `nashModificationMap` of the rank-`r` quotient of the pullback of `F` on
`N(X, F, r, U)`. The isomorphism respects the projections
(`grassmannianClassifiedQuotientπ_nashModificationMapQuotientIso_hom`). -/
def nashModificationMapQuotientIso :
    ((nashModificationToBase ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF)
        (rank_pullback_preimage g F r U hF hr)).grassmannianClassifiedQuotient
      (nashModificationι ((pullback g).obj F) r (g ⁻¹ᵁ U) _ _)
      (nashModificationι_grassmannianToBase _ _ _ _ _)).obj ≅
    (pullback (nashModificationMap g F r U hF hr)).obj
      ((nashModificationToBase F r U hF hr).grassmannianClassifiedQuotient
        (nashModificationι F r U hF hr) (nashModificationι_grassmannianToBase F r U hF hr)).obj :=
  (nashModificationMapQuotientπ g F r U hF hr).grassmannianClassifiedQuotientIsoOfEq
      (fun _ ↦ by simp) _ (nashModificationι_grassmannianToBase _ _ _ _ _)
      (grassmannianClassifyingHom_nashModificationMapQuotientπ g F r U hF hr _) ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompιIso _).app _

/-- Under `nashModificationMapQuotientIso`, the projection onto the rank-`r` quotient of `g^* F` on
`N(X', g^* F, r, g⁻¹(U))` is the pullback of the projection onto the rank-`r` quotient of `F` on
`N(X, F, r, U)`. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_nashModificationMapQuotientIso_hom :
    (nashModificationToBase ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF)
        (rank_pullback_preimage g F r U hF hr)).grassmannianClassifiedQuotientπ
          (nashModificationι ((pullback g).obj F) r (g ⁻¹ᵁ U) _ _)
          (nashModificationι_grassmannianToBase _ _ _ _ _) ≫
        (nashModificationMapQuotientIso g F r U hF hr).hom =
      (pullbackComp _ g).hom.app F ≫
        (pullbackCongr (nashModificationMap_nashModificationToBase g F r U hF hr).symm).hom.app F ≫
        (pullbackComp (nashModificationMap g F r U hF hr)
          (nashModificationToBase F r U hF hr)).inv.app F ≫
        (pullback (nashModificationMap g F r U hF hr)).map
          ((nashModificationToBase F r U hF hr).grassmannianClassifiedQuotientπ _ _) := by
  rw [nashModificationMapQuotientIso, Iso.trans_hom,
    Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom_assoc,
    nashModificationMapQuotientπ]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ### Flat base change -/

/-- `σ_U` is quasi-compact when the inclusion of `U` is, for instance when `X` is locally
Noetherian. -/
instance quasiCompact_nashModificationSection [QuasiCompact U.ι] :
    QuasiCompact (nashModificationSection F r U hF hr) :=
  have : QuasiCompact (nashModificationSection F r U hF hr ≫ grassmannianToBase F r) := by
    rwa [nashModificationSection_toBase]
  .of_comp _ (grassmannianToBase F r)

variable [Flat g] [QuasiCompact U.ι]

/-- **Flat base change, for ideal sheaves.** The ideal sheaf of `N(X', g^* F, r, g⁻¹(U))` in the
Grassmannian of `g^* F` is the inverse image of the ideal sheaf of `N(X, F, r, U)` in the
Grassmannian of `F`. -/
theorem ker_nashModificationSection_pullback :
    (nashModificationSection ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF)
        (rank_pullback_preimage g F r U hF hr)).ker =
      (nashModificationSection F r U hF hr).ker.comap (g.pullbackGrassmannianHom F r) :=
  have : Flat (g.pullbackGrassmannianHom F r) :=
    MorphismProperty.of_isPullback (g.isPullback_pullbackGrassmannianHom F r) ‹Flat g›
  Scheme.Hom.ker_eq_comap_of_isPullback_of_flat _ (isPullback_nashModificationSection g F r U hF hr)

/-- **The Nash modification commutes with flat base change.** For flat `g : X' ⟶ X` and `U` with
quasi-compact inclusion into `X`, the Nash modification `N(X', g^* F, r, g⁻¹(U))` is the base change
along `g` of `N(X, F, r, U)`. -/
theorem isPullback_nashModificationMap :
    IsPullback (nashModificationMap g F r U hF hr)
      (nashModificationToBase ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF) (rank_pullback_preimage g F r U hF hr))
      (nashModificationToBase F r U hF hr) g := by
  have H := Scheme.IdealSheafData.isPullback_subschemeMap_of_eq
    (ker_nashModificationSection_pullback g F r U hF hr)
    (g.isPullback_pullbackGrassmannianHom F r).flip
  rw [nashModificationι_grassmannianToBase, nashModificationι_grassmannianToBase] at H
  convert H using 1
  rw [← cancel_mono (nashModificationι F r U hF hr), nashModificationMap_nashModificationι]
  exact (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm

/-- **Flat base change of the Nash modification**, as an isomorphism
`N(X', g^* F, r, g⁻¹(U)) ≅ N(X, F, r, U) ×_X X'`. -/
def nashModificationBaseChangeIso :
    nashModification ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF) (rank_pullback_preimage g F r U hF hr) ≅
      Limits.pullback (nashModificationToBase F r U hF hr) g :=
  (isPullback_nashModificationMap g F r U hF hr).isoPullback

/-- The base change isomorphism followed by the first projection is the morphism of Nash
modifications over `g`. -/
@[reassoc (attr := simp)]
theorem nashModificationBaseChangeIso_hom_fst :
    (nashModificationBaseChangeIso g F r U hF hr).hom ≫ pullback.fst _ _ =
      nashModificationMap g F r U hF hr :=
  (isPullback_nashModificationMap g F r U hF hr).isoPullback_hom_fst

/-- The base change isomorphism lies over `X'`. -/
@[reassoc (attr := simp)]
theorem nashModificationBaseChangeIso_hom_snd :
    (nashModificationBaseChangeIso g F r U hF hr).hom ≫ pullback.snd _ _ =
      nashModificationToBase ((pullback g).obj F) r (g ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage g F U hF) (rank_pullback_preimage g F r U hF hr) :=
  (isPullback_nashModificationMap g F r U hF hr).isoPullback_hom_snd

/-- The base change of the Nash modification along a flat morphism from a reduced scheme is
reduced. -/
theorem isReduced_pullback_nashModificationToBase [IsReduced X'] :
    IsReduced (Limits.pullback (nashModificationToBase F r U hF hr) g) :=
  isReduced_of_isOpenImmersion (nashModificationBaseChangeIso g F r U hF hr).inv

omit [Flat g]

/-! ### Restriction to an open -/

variable (V : X.Opens)

/-- **The Nash modification is local on the base.** For an open `V` of `X`, the Nash modification
`N(V, F|_V, r, U ∩ V)` is the part `π_N⁻¹(V)` of `N(X, F, r, U)` over `V`. -/
def nashModificationRestrictOpenIso :
    nashModification ((pullback V.ι).obj F) r (V.ι ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage V.ι F U hF)
        (rank_pullback_preimage V.ι F r U hF hr) ≅
      (nashModificationToBase F r U hF hr ⁻¹ᵁ V).toScheme :=
  (isPullback_nashModificationMap V.ι F r U hF hr).isoIsPullback _ _
    (isPullback_morphismRestrict (nashModificationToBase F r U hF hr) V).flip

/-- The isomorphism of `N(V, F|_V, r, U ∩ V)` with `π_N⁻¹(V)`, followed by the inclusion of
`π_N⁻¹(V)`, is the morphism of Nash modifications over the inclusion of `V`. -/
@[reassoc (attr := simp)]
theorem nashModificationRestrictOpenIso_hom_ι :
    (nashModificationRestrictOpenIso F r U hF hr V).hom ≫
        (nashModificationToBase F r U hF hr ⁻¹ᵁ V).ι =
      nashModificationMap V.ι F r U hF hr :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The isomorphism of `N(V, F|_V, r, U ∩ V)` with `π_N⁻¹(V)` lies over `V`. -/
@[reassoc (attr := simp)]
theorem nashModificationRestrictOpenIso_hom_morphismRestrict :
    (nashModificationRestrictOpenIso F r U hF hr V).hom ≫ nashModificationToBase F r U hF hr ∣_ V =
      nashModificationToBase ((pullback V.ι).obj F) r (V.ι ⁻¹ᵁ U)
        (isFiniteLocallyFree_pullback_preimage V.ι F U hF)
        (rank_pullback_preimage V.ι F r U hF hr) :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

omit [QuasiCompact U.ι] in
/-- Over an open `V` contained in `U`, the projection of the Nash modification is an
isomorphism. -/
theorem isIso_morphismRestrict_nashModificationToBase_of_le {V : X.Opens} (hVU : V ≤ U) :
    IsIso (nashModificationToBase F r U hF hr ∣_ V) := by
  have HV := (isPullback_morphismRestrict (nashModificationToBase F r U hF hr) V).flip
  rw [← X.homOfLE_ι hVU] at HV
  exact (HV.of_right' (isPullback_morphismRestrict _ U).flip).isIso_snd_of_isIso

omit [QuasiCompact U.ι] in
/-- For the inclusion `g` of `U`, the Nash modification of `F|_U` is `U`. -/
instance isIso_nashModificationToBase_pullback_ι :
    IsIso (nashModificationToBase ((pullback U.ι).obj F) r (U.ι ⁻¹ᵁ U)
      (isFiniteLocallyFree_pullback_preimage U.ι F U hF)
      (rank_pullback_preimage U.ι F r U hF hr)) :=
  isIso_nashModificationToBase_of_eq_top _ _ _ _ _ U.ι_preimage_self

end

end Modules

end AlgebraicGeometry.Scheme
