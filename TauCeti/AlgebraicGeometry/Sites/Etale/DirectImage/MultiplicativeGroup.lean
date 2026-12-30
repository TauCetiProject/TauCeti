/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.MultiplicativeGroup
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import TauCeti.AlgebraicGeometry.Sites.Big.Pushforward

/-!
# Restriction of units and pullback of `𝔾_m` on the small étale site

The big-site adjunction transposes the multiplicative group pullback isomorphism to a map
to the direct image, which then restricts to the small étale site. On units, the étale
base change square identifies the two pullbacks along a morphism of test schemes.

## Pullback of `𝔾_m` and `μ_n`

Let `f : X ⟶ Y` be a morphism of schemes and `f⁻¹` the inverse image of abelian sheaves on the
small étale sites. The restriction of units `𝔾_(m,Y) ⟶ f_* 𝔾_(m,X)`
(`AlgebraicGeometry.Scheme.Hom.gmEtaleRestrict`) is adjoint to the comparison map
`f⁻¹ 𝔾_(m,Y) ⟶ 𝔾_(m,X)` (`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackToGmEtale`). It commutes
with the power maps, so it restricts to the comparison map `f⁻¹ μ_(n,Y) ⟶ μ_(n,X)` on the kernels
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackToMuEtale`), for every `n`. Both are functorial in
`f`: along `𝟙 X` they are the identification `(𝟙 X)⁻¹ ≅ 𝟭`
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackToGmEtale_id`), and along `f ≫ g` they are the
composite of the comparison maps along `g` and `f`
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackComp_hom_app_comp_smallEtalePullbackToGmEtale`).

The pullbacks `f^*` on `Hᵠ(−, 𝔾_m)` and `Hᵠ(−, μ_n)` built from these comparison maps are in
`TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.MultiplicativeGroup`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {R X : Scheme.{u}} (i : R ⟶ X)

/-- Restriction of étale units along a morphism, as a map to the direct image of units. -/
def gmEtaleRestrict : GmEtale X ⟶ (i.smallEtalePushforward AddCommGrpCat).obj (GmEtale R) :=
  -- Both direct images use the same underlying pullbacks of étale test schemes.
  (restrictSmallEtale X).map
    ((i.bigAdjunction fpqcTopology AddCommGrpCat).homEquiv _ _ (GmOverMapPullbackIso i).hom)

/-- Restriction applies the units map of the first pullback projection. -/
@[simp]
theorem gmEtaleRestrict_app_apply (V : X.Etale) (v : Additive Γ(V.left, ⊤)ˣ) :
    i.gmEtaleRestrict.hom.app (op V) v =
      Additive.ofMul (Units.map (pullback.fst V.hom i).appTop.hom.toMonoidHom v.toMul) := by
  rw [gmEtaleRestrict, Adjunction.homEquiv_unit]
  -- The counit at `V` has underlying map `pullback.fst V.hom i`.
  let U := (Etale.forget X).obj V
  let c := (Over.mapPullbackAdj i).counit.app U
  exact (GmOverMapPullbackIso_hom_hom_app_apply i _ ((Gm X).obj.map c.op v)).trans
    (Gm_map_apply X c v)

/-- Pullback of units along the first projection commutes with restriction between étale tests. -/
theorem unitsMap_pullback_fst_naturality {V W : X.Etale} (f : W ⟶ V)
    (a : Γ(V.left, ⊤)ˣ) :
    Units.map (pullback.fst W.hom i).appTop.hom.toMonoidHom
      (Units.map f.left.appTop.hom.toMonoidHom a) =
    Units.map (i.smallEtaleBaseChange.map f).left.appTop.hom.toMonoidHom
      (Units.map (pullback.fst V.hom i).appTop.hom.toMonoidHom a) := by
  apply Units.ext
  -- The base-changed test schemes have the pullbacks as their underlying schemes.
  let p : pullback W.hom i ⟶ pullback V.hom i := (i.smallEtaleBaseChange.map f).left
  change (pullback.fst W.hom i).appTop (f.left.appTop a.val) =
    p.appTop ((pullback.fst V.hom i).appTop a.val)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
  exact congrArg (fun g : pullback W.hom i ⟶ V.left ↦ g.appTop a.val)
    (i.smallEtaleBaseChange_map_left_fst f).symm

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

/-- The comparison map `f⁻¹ 𝔾_(m,Y) ⟶ 𝔾_(m,X)` on the small étale site of `X`: the adjoint of the
restriction of units `𝔾_(m,Y) ⟶ f_* 𝔾_(m,X)`. -/
def smallEtalePullbackToGmEtale :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj (GmEtale Y) ⟶ GmEtale X :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv _ _).symm f.gmEtaleRestrict

/-- The comparison map for `𝔾_m` is adjoint to the restriction of units: the unit of
`f⁻¹ ⊣ f_*` followed by its direct image is `gmEtaleRestrict`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_map_smallEtalePullbackToGmEtale :
    (f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app (GmEtale Y) ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map f.smallEtalePullbackToGmEtale =
      f.gmEtaleRestrict :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

/-- Restriction of units along `𝟙 X` is the identification of the direct image along `𝟙 X` with
the identity. -/
theorem gmEtaleRestrict_id (X : Scheme.{u}) :
    gmEtaleRestrict (𝟙 X) = (smallEtalePushforwardId X AddCommGrpCat.{u}).inv.app (GmEtale X) := by
  ext ⟨V⟩ v
  refine (gmEtaleRestrict_app_apply _ V v).trans ?_
  -- On sections over `V`, the identification restricts along `V ×_X X ⟶ V`, which is
  -- `pullback.fst V.hom (𝟙 X)`.
  have h := GmEtale_map_apply X ((smallEtaleBaseChangeId X).hom.app V) v
  rw [smallEtaleBaseChangeId_hom_app_left] at h
  exact h.symm

/-- **Functoriality of the comparison map for `𝔾_m`, identity.** Along `𝟙 X`, the comparison map
is the identification of `(𝟙 X)⁻¹` with the identity. -/
theorem smallEtalePullbackToGmEtale_id (X : Scheme.{u}) :
    smallEtalePullbackToGmEtale (𝟙 X) =
      (smallEtalePullbackId X AddCommGrpCat.{u}).hom.app (GmEtale X) := by
  apply (smallEtaleAdjunction (𝟙 X) AddCommGrpCat.{u}).homEquiv _ _ |>.injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    unit_app_comp_map_smallEtalePullbackToGmEtale, gmEtaleRestrict_id]
  have h := unit_conjugateEquiv .id (smallEtaleAdjunction (𝟙 X) AddCommGrpCat.{u})
    (smallEtalePullbackId X AddCommGrpCat.{u}).hom (GmEtale X)
  rw [Functor.conjugateEquiv_sheafPullbackId'_hom] at h
  simpa using h

/-- Restriction of units along `f ≫ g` is restriction along `g` followed by the direct image of
restriction along `f`, under the identification `(f ≫ g)_* ≅ g_* f_*`. -/
theorem gmEtaleRestrict_comp (g : Y ⟶ Z) :
    (f ≫ g).gmEtaleRestrict = g.gmEtaleRestrict ≫
      (g.smallEtalePushforward AddCommGrpCat.{u}).map f.gmEtaleRestrict ≫
        (f.smallEtalePushforwardComp g AddCommGrpCat.{u}).inv.app (GmEtale X) := by
  ext ⟨V⟩ v
  -- On sections over `V`, the right side restricts `v` along `(V ×_Z Y) ×_Y X ⟶ V ×_Z Y ⟶ V`
  -- and then along the comparison `c : V ×_Z X ⟶ (V ×_Z Y) ×_Y X`.
  have h₁ := gmEtaleRestrict_app_apply g V v
  have h₂ := gmEtaleRestrict_app_apply f (g.smallEtaleBaseChange.obj V)
    (g.gmEtaleRestrict.hom.app (op V) v)
  have h₃ := GmEtale_map_apply X ((smallEtaleBaseChangeComp f g).hom.app V)
    (f.gmEtaleRestrict.hom.app (op (g.smallEtaleBaseChange.obj V))
      (g.gmEtaleRestrict.hom.app (op V) v))
  let c := ((smallEtaleBaseChangeComp f g).hom.app V).left
  refine (gmEtaleRestrict_app_apply _ V v).trans (Eq.trans ?_ (h₃.trans
    ((congrArg (fun t ↦ Additive.ofMul (Units.map c.appTop.hom.toMonoidHom t.toMul)) h₂).trans
      (congrArg (fun t ↦ Additive.ofMul (Units.map c.appTop.hom.toMonoidHom (Units.map
        (pullback.fst (g.smallEtaleBaseChange.obj V).hom f).appTop.hom.toMonoidHom t.toMul)))
        h₁))).symm)
  apply congrArg Additive.ofMul
  apply Units.ext
  -- The value of `Units.map φ u` is `φ` applied to the value of `u`.
  change (pullback.fst V.hom (f ≫ g)).appTop v.toMul.val =
    c.appTop ((pullback.fst (pullback.snd V.hom g) f).appTop ((pullback.fst V.hom g).appTop
      v.toMul.val))
  have h := congrArg (fun φ : pullback V.hom (f ≫ g) ⟶ V.left ↦ φ.appTop v.toMul.val)
    (smallEtaleBaseChangeComp_hom_app_left_fst_fst f g (f ≫ g) rfl V)
  simp only [Scheme.Hom.comp_appTop] at h
  exact h.symm

/-- **Functoriality of the comparison map for `𝔾_m`, composition.** Along `f ≫ g`, the comparison
map is the comparison map along `g`, pulled back along `f`, followed by the comparison map along
`f`, under the identification `(f ≫ g)⁻¹ ≅ f⁻¹ g⁻¹`. -/
@[reassoc]
theorem smallEtalePullbackComp_hom_app_comp_smallEtalePullbackToGmEtale (g : Y ⟶ Z) :
    (f.smallEtalePullbackComp g AddCommGrpCat.{u}).hom.app (GmEtale Z) ≫
        (f.smallEtalePullback AddCommGrpCat.{u}).map g.smallEtalePullbackToGmEtale ≫
        f.smallEtalePullbackToGmEtale =
      (f ≫ g).smallEtalePullbackToGmEtale := by
  -- Transpose along `(f ≫ g)⁻¹ ⊣ (f ≫ g)_*`: the right side becomes `(f ≫ g).gmEtaleRestrict`,
  -- which is the composite of the restrictions of units along `g` and `f`.
  apply ((f ≫ g).smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv _ _ |>.injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    unit_app_comp_map_smallEtalePullbackToGmEtale, gmEtaleRestrict_comp]
  -- Under `(f ≫ g)⁻¹ ≅ f⁻¹ g⁻¹` and `(f ≫ g)_* ≅ g_* f_*`, the unit of `(f ≫ g)⁻¹ ⊣ (f ≫ g)_*` is
  -- the unit for `g` followed by the direct image along `g` of the unit for `f`.
  have hunit : ((f ≫ g).smallEtaleAdjunction AddCommGrpCat.{u}).unit.app (GmEtale Z) ≫
        ((f ≫ g).smallEtalePushforward AddCommGrpCat.{u}).map
          ((f.smallEtalePullbackComp g AddCommGrpCat.{u}).hom.app (GmEtale Z)) =
      (g.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app (GmEtale Z) ≫
        (g.smallEtalePushforward AddCommGrpCat.{u}).map
          ((f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app
            ((g.smallEtalePullback AddCommGrpCat.{u}).obj (GmEtale Z))) ≫
        (f.smallEtalePushforwardComp g AddCommGrpCat.{u}).inv.app _ := by
    rw [← unit_conjugateEquiv, conjugateEquiv_smallEtalePullbackComp_hom,
      Adjunction.comp_unit_app, Category.assoc]
    simp only [Functor.comp_obj]
  -- The transpose along `f⁻¹ ⊣ f_*` of the comparison map along `g`, pulled back along `f` and
  -- followed by the comparison map along `f`, by naturality of transposition.
  have hf : (f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app
        ((g.smallEtalePullback AddCommGrpCat.{u}).obj (GmEtale Z)) ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map
          ((f.smallEtalePullback AddCommGrpCat.{u}).map g.smallEtalePullbackToGmEtale ≫
            f.smallEtalePullbackToGmEtale) =
      g.smallEtalePullbackToGmEtale ≫ f.gmEtaleRestrict := by
    refine ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv_unit _ _ _).symm.trans ?_
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit,
      unit_app_comp_map_smallEtalePullbackToGmEtale]
  -- Move the identification `(f ≫ g)_* ≅ g_* f_*` to the end by naturality, then apply the
  -- transposes along `f` and `g`.
  have hcomp := (f.smallEtalePushforwardComp g AddCommGrpCat.{u}).inv.naturality
    ((f.smallEtalePullback AddCommGrpCat.{u}).map g.smallEtalePullbackToGmEtale ≫
      f.smallEtalePullbackToGmEtale)
  rw [Functor.map_comp, reassoc_of% hunit, ← hcomp, Functor.comp_map, ← Functor.map_comp_assoc,
    hf, Functor.map_comp_assoc, unit_app_comp_map_smallEtalePullbackToGmEtale_assoc]

/-- The comparison map for `𝔾_m` commutes with the `m`-th power maps. -/
@[reassoc]
theorem map_powHomEtale_comp_smallEtalePullbackToGmEtale (m : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).map (powHomEtale Y m) ≫
        f.smallEtalePullbackToGmEtale =
      f.smallEtalePullbackToGmEtale ≫ powHomEtale X m := by
  rw [powHomEtale_eq_nsmul_id, powHomEtale_eq_nsmul_id, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

/-- The comparison map `f⁻¹ μ_(n,Y) ⟶ μ_(n,X)` on the small étale site of `X`: the restriction of
the comparison map for `𝔾_m` to the kernels of the `n`-th power maps. -/
def smallEtalePullbackToMuEtale (n : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj (muEtale Y n) ⟶ muEtale X n :=
  (isLimitMuEtaleKernelFork X n).lift
    (KernelFork.ofι ((f.smallEtalePullback AddCommGrpCat.{u}).map (muToGmEtale Y n) ≫
      f.smallEtalePullbackToGmEtale) (by
        rw [Category.assoc, ← map_powHomEtale_comp_smallEtalePullbackToGmEtale,
          ← Functor.map_comp_assoc, muToGmEtale_comp_powHomEtale, Functor.map_zero,
          zero_comp]))

/-- The comparison maps for `μ_n` and `𝔾_m` are compatible with the inclusions `μ_n ⟶ 𝔾_m`. -/
@[reassoc (attr := simp)]
theorem smallEtalePullbackToMuEtale_comp_muToGmEtale (n : ℕ) :
    f.smallEtalePullbackToMuEtale n ≫ muToGmEtale X n =
      (f.smallEtalePullback AddCommGrpCat.{u}).map (muToGmEtale Y n) ≫
        f.smallEtalePullbackToGmEtale :=
  Fork.IsLimit.lift_ι _

/-- **Functoriality of the comparison map for `μ_n`, identity.** Along `𝟙 X`, the comparison map
is the identification of `(𝟙 X)⁻¹` with the identity. -/
theorem smallEtalePullbackToMuEtale_id (X : Scheme.{u}) (n : ℕ) :
    smallEtalePullbackToMuEtale (𝟙 X) n =
      (smallEtalePullbackId X AddCommGrpCat.{u}).hom.app (muEtale X n) := by
  apply muEtale_hom_ext
  rw [smallEtalePullbackToMuEtale_comp_muToGmEtale, smallEtalePullbackToGmEtale_id]
  exact (smallEtalePullbackId X AddCommGrpCat.{u}).hom.naturality (muToGmEtale X n)

/-- **Functoriality of the comparison map for `μ_n`, composition.** Along `f ≫ g`, the comparison
map is the comparison map along `g`, pulled back along `f`, followed by the comparison map along
`f`, under the identification `(f ≫ g)⁻¹ ≅ f⁻¹ g⁻¹`. -/
@[reassoc]
theorem smallEtalePullbackComp_hom_app_comp_smallEtalePullbackToMuEtale (g : Y ⟶ Z) (n : ℕ) :
    (f.smallEtalePullbackComp g AddCommGrpCat.{u}).hom.app (muEtale Z n) ≫
        (f.smallEtalePullback AddCommGrpCat.{u}).map (g.smallEtalePullbackToMuEtale n) ≫
        f.smallEtalePullbackToMuEtale n =
      (f ≫ g).smallEtalePullbackToMuEtale n := by
  apply muEtale_hom_ext
  rw [smallEtalePullbackToMuEtale_comp_muToGmEtale,
    ← smallEtalePullbackComp_hom_app_comp_smallEtalePullbackToGmEtale,
    NatTrans.naturality_assoc, Functor.comp_map, Category.assoc, Category.assoc,
    smallEtalePullbackToMuEtale_comp_muToGmEtale, ← Functor.map_comp_assoc,
    smallEtalePullbackToMuEtale_comp_muToGmEtale, Functor.map_comp_assoc]

/-- The comparison maps for `μ_k` and `μ_n` commute with the maps `ζ ↦ ζ ^ m`, for
`k ∣ m * n`. -/
@[reassoc]
theorem map_muPowEtale_comp_smallEtalePullbackToMuEtale {k n : ℕ} (m : ℕ) (h : k ∣ m * n) :
    (f.smallEtalePullback AddCommGrpCat.{u}).map (muPowEtale Y m h) ≫
        f.smallEtalePullbackToMuEtale n =
      f.smallEtalePullbackToMuEtale k ≫ muPowEtale X m h := by
  apply muEtale_hom_ext
  simp only [Category.assoc, smallEtalePullbackToMuEtale_comp_muToGmEtale,
    muPowEtale_comp_muToGmEtale, smallEtalePullbackToMuEtale_comp_muToGmEtale_assoc,
    ← map_powHomEtale_comp_smallEtalePullbackToGmEtale, ← Functor.map_comp_assoc]

/-- The comparison maps for `μ_n` and `μ_k` commute with the inclusions `μ_n ⟶ μ_k`, for
`n ∣ k`. -/
@[reassoc]
theorem map_muInclEtale_comp_smallEtalePullbackToMuEtale {k n : ℕ} (h : n ∣ k) :
    (f.smallEtalePullback AddCommGrpCat.{u}).map (muInclEtale Y h) ≫
        f.smallEtalePullbackToMuEtale k =
      f.smallEtalePullbackToMuEtale n ≫ muInclEtale X h := by
  simpa only [muPowEtale_one] using
    f.map_muPowEtale_comp_smallEtalePullbackToMuEtale 1 (h.trans (one_mul k).symm.dvd)

end AlgebraicGeometry.Scheme.Hom
