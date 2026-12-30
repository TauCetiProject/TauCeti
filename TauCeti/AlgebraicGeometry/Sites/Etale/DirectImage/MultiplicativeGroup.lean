/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.MultiplicativeGroup
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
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

The pullback of étale cohomology along `f` (`CategoryTheory.Sheaf.H.pullback` for the exact functor
`f⁻¹`) followed by these comparison maps is the pullback

`f^* : Hᵠ(Y_ét, 𝔾_m) → Hᵠ(X_ét, 𝔾_m)`, `f^* : Hᵠ(Y_ét, μ_n) → Hᵠ(X_ét, μ_n)`

(`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH`, `AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH`).
It is functorial in `f` (`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH_id`,
`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH_comp_apply` and their `μ_n` versions), and it
commutes with the map induced by `μ_n ⊂ 𝔾_m`, with the maps `ζ ↦ ζ ^ m` and with the inclusions
between the sheaves of roots of unity of different orders
(`AlgebraicGeometry.Scheme.Hom.pullbackGmEtaleH_map_muToGmEtale`,
`AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH_map_muPowEtale`,
`AlgebraicGeometry.Scheme.Hom.pullbackMuEtaleH_map_muInclEtale`).

## References

* [Stacks Project, Remark 21.14.4 (08J6)](https://stacks.math.columbia.edu/tag/08J6), for the
  pullback of cohomology along a morphism of sites.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Sheaf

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

universe u w₁ w₂ w₃

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

section Sheaves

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
  apply ((f ≫ g).smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv _ _ |>.injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    unit_app_comp_map_smallEtalePullbackToGmEtale, gmEtaleRestrict_comp, Functor.map_comp,
    ← Category.assoc, ← unit_conjugateEquiv, conjugateEquiv_smallEtalePullbackComp_hom,
    Category.assoc, ← (f.smallEtalePushforwardComp g AddCommGrpCat.{u}).inv.naturality,
    Adjunction.comp_unit_app, Functor.comp_map, Category.assoc, ← Functor.map_comp_assoc,
    (f.smallEtalePushforward AddCommGrpCat.{u}).map_comp, Adjunction.unit_naturality_assoc,
    unit_app_comp_map_smallEtalePullbackToGmEtale, Functor.map_comp, Category.assoc,
    unit_app_comp_map_smallEtalePullbackToGmEtale_assoc]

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

end Sheaves

section Cohomology

variable [HasExt.{w₁} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]
  [HasExt.{w₂} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]

/-- The pullback `f^* : Hᵠ(Y_ét, 𝔾_m) → Hᵠ(X_ét, 𝔾_m)`: the pullback of cohomology along the
inverse image `f⁻¹`, followed by the comparison map `f⁻¹ 𝔾_m ⟶ 𝔾_m`. -/
def pullbackGmEtaleH (q : ℕ) : (GmEtale Y).H q →+ (GmEtale X).H q :=
  (H.map f.smallEtalePullbackToGmEtale q).comp (H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
    (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
    (GmEtale Y) q)

/-- The pullback on `Hᵠ(−, 𝔾_m)` is the pullback along `f⁻¹` followed by the comparison map. -/
theorem pullbackGmEtaleH_apply (q : ℕ) (x : (GmEtale Y).H q) :
    f.pullbackGmEtaleH q x = H.map f.smallEtalePullbackToGmEtale q
      (H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
        (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
        (GmEtale Y) q x) :=
  (rfl)

/-- The pullback `f^* : Hᵠ(Y_ét, μ_n) → Hᵠ(X_ét, μ_n)`: the pullback of cohomology along the
inverse image `f⁻¹`, followed by the comparison map `f⁻¹ μ_n ⟶ μ_n`. -/
def pullbackMuEtaleH (n q : ℕ) : (muEtale Y n).H q →+ (muEtale X n).H q :=
  (H.map (f.smallEtalePullbackToMuEtale n) q).comp
    (H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
      (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
      (muEtale Y n) q)

/-- The pullback on `Hᵠ(−, μ_n)` is the pullback along `f⁻¹` followed by the comparison map. -/
theorem pullbackMuEtaleH_apply (n q : ℕ) (y : (muEtale Y n).H q) :
    f.pullbackMuEtaleH n q y = H.map (f.smallEtalePullbackToMuEtale n) q
      (H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
        (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
        (muEtale Y n) q y) :=
  (rfl)

/-- In every degree, the pullback commutes with the maps induced by the inclusions
`μ_n ⟶ 𝔾_m`. -/
@[simp]
theorem pullbackGmEtaleH_map_muToGmEtale (n q : ℕ) (y : (muEtale Y n).H q) :
    f.pullbackGmEtaleH q (H.map (muToGmEtale Y n) q y) =
      H.map (muToGmEtale X n) q (f.pullbackMuEtaleH n q y) :=
  H.map_pullback_map _ _ _ _ _ _ (f.smallEtalePullbackToMuEtale_comp_muToGmEtale n).symm y

/-- In every degree, the pullback commutes with the maps `ζ ↦ ζ ^ m` from `μ_k` to `μ_n`, for
`k ∣ m * n`. -/
@[simp]
theorem pullbackMuEtaleH_map_muPowEtale {k n : ℕ} (m : ℕ) (h : k ∣ m * n) (q : ℕ)
    (y : (muEtale Y k).H q) :
    f.pullbackMuEtaleH n q (H.map (muPowEtale Y m h) q y) =
      H.map (muPowEtale X m h) q (f.pullbackMuEtaleH k q y) :=
  H.map_pullback_map _ _ _ _ _ _ (f.map_muPowEtale_comp_smallEtalePullbackToMuEtale m h) y

/-- In every degree, the pullback commutes with the inclusions `μ_n ⟶ μ_k`, for `n ∣ k`. -/
@[simp]
theorem pullbackMuEtaleH_map_muInclEtale {k n : ℕ} (h : n ∣ k) (q : ℕ)
    (y : (muEtale Y n).H q) :
    f.pullbackMuEtaleH k q (H.map (muInclEtale Y h) q y) =
      H.map (muInclEtale X h) q (f.pullbackMuEtaleH n q y) := by
  simpa only [muPowEtale_one] using
    f.pullbackMuEtaleH_map_muPowEtale 1 (h.trans (one_mul k).symm.dvd) q y

end Cohomology

section Functoriality

variable (X) [HasExt.{w₁} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]

/-- **Pullback along the identity on `Hᵠ(−, 𝔾_m)`.** -/
@[simp]
theorem pullbackGmEtaleH_id (q : ℕ) (x : (GmEtale X).H q) : pullbackGmEtaleH (𝟙 X) q x = x := by
  rw [pullbackGmEtaleH_apply, smallEtalePullbackToGmEtale_id]
  exact H.map_sheafPullbackId'_hom_app_pullback (smallEtaleBaseChangeId X) _ q x

/-- **Pullback along the identity on `Hᵠ(−, μ_n)`.** -/
@[simp]
theorem pullbackMuEtaleH_id (n q : ℕ) (y : (muEtale X n).H q) :
    pullbackMuEtaleH (𝟙 X) n q y = y := by
  rw [pullbackMuEtaleH_apply, smallEtalePullbackToMuEtale_id]
  exact H.map_sheafPullbackId'_hom_app_pullback (smallEtaleBaseChangeId X) _ q y

variable {X} (g : Y ⟶ Z) [HasExt.{w₂} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w₃} (Sheaf (smallEtaleTopology Z) AddCommGrpCat.{u})]

/-- Pullback of cohomology along `(f ≫ g)⁻¹`, followed by the identification
`(f ≫ g)⁻¹ ≅ f⁻¹ g⁻¹`, is pullback along `g⁻¹` and then along `f⁻¹`. -/
private theorem map_smallEtalePullbackComp_hom_app_pullback (G : Sheaf (smallEtaleTopology Z)
    AddCommGrpCat.{u}) (q : ℕ) (x : G.H q) :
    H.map ((f.smallEtalePullbackComp g AddCommGrpCat.{u}).hom.app G) q
        (H.pullback ((f ≫ g).smallEtalePullback AddCommGrpCat.{u})
          ((f ≫ g).smallEtalePullbackConstantSheafIso AddCommGrpCat.{u}
            (AddCommGrpCat.of (ULift ℤ))).inv G q x) =
      H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
        (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).inv
        _ q (H.pullback (g.smallEtalePullback AddCommGrpCat.{u})
          (g.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u}
            (AddCommGrpCat.of (ULift ℤ))).inv G q x) := by
  rw [H.map_app_pullback, ← H.pullback_comp_apply, smallEtalePullbackConstantSheafIso_comp]
  -- The two comparisons `ℤ ⟶ f⁻¹ g⁻¹ ℤ` agree by `smallEtalePullbackConstantSheafIso_comp`.
  congr 1
  simp

/-- **Pullback along a composite on `Hᵠ(−, 𝔾_m)`.** -/
theorem pullbackGmEtaleH_comp_apply (q : ℕ) (x : (GmEtale Z).H q) :
    (f ≫ g).pullbackGmEtaleH q x = f.pullbackGmEtaleH q (g.pullbackGmEtaleH q x) := by
  rw [pullbackGmEtaleH_apply, pullbackGmEtaleH_apply, pullbackGmEtaleH_apply,
    ← smallEtalePullbackComp_hom_app_comp_smallEtalePullbackToGmEtale, H.map_comp_apply,
    H.map_comp_apply, map_smallEtalePullbackComp_hom_app_pullback, H.pullback_naturality]

/-- **Pullback along a composite on `Hᵠ(−, μ_n)`.** -/
theorem pullbackMuEtaleH_comp_apply (n q : ℕ) (y : (muEtale Z n).H q) :
    (f ≫ g).pullbackMuEtaleH n q y = f.pullbackMuEtaleH n q (g.pullbackMuEtaleH n q y) := by
  rw [pullbackMuEtaleH_apply, pullbackMuEtaleH_apply, pullbackMuEtaleH_apply,
    ← smallEtalePullbackComp_hom_app_comp_smallEtalePullbackToMuEtale, H.map_comp_apply,
    H.map_comp_apply, map_smallEtalePullbackComp_hom_app_pullback, H.pullback_naturality]

end Functoriality

end AlgebraicGeometry.Scheme.Hom
