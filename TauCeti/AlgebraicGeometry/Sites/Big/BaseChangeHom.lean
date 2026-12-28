/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Module

/-!
# Evaluating morphisms out of a pullback on test schemes

Let `f : S' ⟶ S` be a morphism of schemes, `M` an `𝒪_S`-module and `N` an `𝒪_{S'}`-module. A
morphism `θ : f^* M ⟶ N` induces, for every scheme `q : Y ⟶ S'` over `S'`, a morphism
`(q ≫ f)^* M ⟶ q^* N` (`AlgebraicGeometry.Scheme.Modules.baseChangeHom θ q`), hence a map from
sections of `M` over `Y` to sections of `N` over `Y`. These maps commute with restriction along
morphisms of `S'`-schemes, and for the identity and composition comparisons of pullback they are
the expected ones.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.baseChangeHom`: the morphism `(q ≫ f)^* M ⟶ q^* N` of `θ`.
* `AlgebraicGeometry.Scheme.Modules.bigSectionsRestrictLE_baseChangeHom_app`: compatibility with
  restriction of sections.
* `AlgebraicGeometry.Scheme.Modules.baseChangeHom_pullbackId_hom_app` and
  `AlgebraicGeometry.Scheme.Modules.baseChangeHom_pullbackComp_inv_app_comp`: the values on the
  comparisons `(𝟙 S)^* M ≅ M` and on composites `(f' ≫ f)^* M ≅ f'^* f^* M ⟶ f'^* N ⟶ N'`.
* `AlgebraicGeometry.Scheme.Modules.baseChangeHom_id_pullbackId_hom_app` and
  `AlgebraicGeometry.Scheme.Modules.pullbackId_hom_app_baseChangeHom_app`: over the final
  `S'`-scheme, `baseChangeHom θ` is `θ`, as morphisms and on sections.
* `AlgebraicGeometry.Scheme.Modules.baseChangeHom_pullbackComp_inv_app_comp_eq`: compatibility
  of `baseChangeHom` with composites of section equalities.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {S S' S'' : Scheme.{u}} {f : S' ⟶ S} {f' : S'' ⟶ S'} {M : S.Modules} {N : S'.Modules}
  {N' : S''.Modules}

/-- The morphism `(q ≫ f)^* M ≅ q^* f^* M ⟶ q^* N` induced by `θ : f^* M ⟶ N` over a scheme
`q : Y ⟶ S'` over `S'`. -/
def baseChangeHom (θ : (pullback f).obj M ⟶ N) {Y : Scheme.{u}} (q : Y ⟶ S') :
    (pullback (q ≫ f)).obj M ⟶ (pullback q).obj N :=
  (pullbackComp q f).inv.app M ≫ (pullback q).map θ

lemma baseChangeHom_def (θ : (pullback f).obj M ⟶ N) {Y : Scheme.{u}} (q : Y ⟶ S') :
    baseChangeHom θ q = (pullbackComp q f).inv.app M ≫ (pullback q).map θ :=
  (rfl)

instance (θ : (pullback f).obj M ⟶ N) [IsIso θ] {Y : Scheme.{u}} (q : Y ⟶ S') :
    IsIso (baseChangeHom θ q) := by
  rw [baseChangeHom_def]
  infer_instance

/-- Base change of an epimorphism is an epimorphism. -/
instance epi_baseChangeHom (θ : (pullback f).obj M ⟶ N) [Epi θ] {Y : Scheme.{u}} (q : Y ⟶ S') :
    Epi (baseChangeHom θ q) := by
  rw [baseChangeHom_def]
  infer_instance

/-- Postcomposing `θ` with a morphism `ψ` postcomposes `baseChangeHom θ q` with the pullback of
`ψ`. -/
@[reassoc]
theorem baseChangeHom_comp (θ : (pullback f).obj M ⟶ N) {N₂ : S'.Modules} (ψ : N ⟶ N₂)
    {Y : Scheme.{u}} (q : Y ⟶ S') :
    baseChangeHom (θ ≫ ψ) q = baseChangeHom θ q ≫ (pullback q).map ψ := by
  rw [baseChangeHom_def, baseChangeHom_def, Functor.map_comp, Category.assoc]

/-- The morphisms `baseChangeHom θ q` commute with restriction of sections along a morphism
`b : Y' ⟶ Y` of `S'`-schemes. -/
theorem bigSectionsRestrictLE_baseChangeHom_app (θ : (pullback f).obj M ⟶ N) {Y Y' : Scheme.{u}}
    {q : Y ⟶ S'} {q' : Y' ⟶ S'} (b : Y' ⟶ Y) (w : b ≫ q = q') (U : Y.Opens) (U' : Y'.Opens)
    (hU : U' ≤ b ⁻¹ᵁ U) (x : Γ((pullback (q ≫ f)).obj M, U)) :
    bigSectionsRestrictLE N b w U U' hU ((baseChangeHom θ q).app U x) =
      (baseChangeHom θ q').app U'
        (bigSectionsRestrictLE M b (by rw [← w, Category.assoc]) U U' hU x) := by
  have key : (pullback b).map (baseChangeHom θ q) ≫ (pullbackComp b q).hom.app N ≫
        (pullbackCongr w).hom.app N =
      ((pullbackComp b (q ≫ f)).hom.app M ≫
          (pullbackCongr (by rw [← w, Category.assoc])).hom.app M) ≫
        baseChangeHom θ q' := by
    rw [baseChangeHom_def, baseChangeHom_def, Category.assoc,
      pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app_assoc b q f w]
    subst w
    have h := (pullbackComp b q).hom.naturality θ
    rw [Functor.comp_map] at h
    simp only [pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Functor.map_comp, Category.assoc,
      Category.id_comp, Category.comp_id, h]
  rw [bigSectionsRestrictLE_apply, bigSectionsRestrictLE_apply,
    ← Hom.pullbackSectionsLE_naturality]
  exact congr($(key).app U' (b.pullbackSectionsLE _ U U' hU x))

/-- For the comparison `(𝟙 S)^* M ≅ M`, the morphism `baseChangeHom` is the identification of
the pullbacks along `q ≫ 𝟙 S` and `q`. -/
@[simp]
theorem baseChangeHom_pullbackId_hom_app {Y : Scheme.{u}} (q : Y ⟶ S) :
    baseChangeHom ((pullbackId S).hom.app M) q =
      (pullbackCongr (Category.comp_id q)).hom.app M := by
  rw [baseChangeHom_def, ← pullbackComp_id_hom, Iso.inv_hom_id_app_assoc]

/-- Over the final `S'`-scheme, `baseChangeHom θ` is `θ`, through the identifications
`(𝟙 S' ≫ f)^* M ≅ f^* M` and `(𝟙 S')^* N ≅ N`. -/
@[reassoc]
theorem baseChangeHom_id_pullbackId_hom_app (θ : (pullback f).obj M ⟶ N) :
    baseChangeHom θ (𝟙 S') ≫ (pullbackId S').hom.app N =
      (pullbackCongr (Category.id_comp f)).hom.app M ≫ θ := by
  have h : (pullback (𝟙 S')).map θ ≫ (pullbackId S').hom.app N =
      (pullbackId S').hom.app _ ≫ θ := (pullbackId S').hom.naturality θ
  rw [baseChangeHom_def, Category.assoc, h, ← cancel_epi ((pullbackComp (𝟙 S') f).hom.app M),
    Iso.hom_inv_id_app_assoc]
  simp [pullbackComp_id_left_hom_app, pullbackCongr]

/-- On sections over the final `S'`-scheme, `baseChangeHom θ` is `θ`. -/
theorem pullbackId_hom_app_baseChangeHom_app (θ : (pullback f).obj M ⟶ N) (U : S'.Opens)
    (x : Γ((pullback (𝟙 S' ≫ f)).obj M, U)) :
    ((pullbackId S').hom.app N).app U ((baseChangeHom θ (𝟙 S')).app U x) =
      θ.app U (((pullbackCongr (Category.id_comp f)).hom.app M).app U x) :=
  congr($(baseChangeHom_id_pullbackId_hom_app θ).app U x)

/-- The morphism `baseChangeHom` of a composite `(f' ≫ f)^* M ≅ f'^* f^* M ⟶ f'^* N ⟶ N'` is the
composite of those of `θ` and `θ'`. -/
@[reassoc]
theorem baseChangeHom_pullbackComp_inv_app_comp (θ : (pullback f).obj M ⟶ N)
    (θ' : (pullback f').obj N ⟶ N') {Y : Scheme.{u}} (q : Y ⟶ S'') :
    baseChangeHom ((pullbackComp f' f).inv.app M ≫ (pullback f').map θ ≫ θ') q =
      (pullbackCongr (Category.assoc q f' f).symm).hom.app M ≫ baseChangeHom θ (q ≫ f') ≫
        baseChangeHom θ' q := by
  simp only [baseChangeHom_def, Functor.map_comp, Category.assoc]
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  simp [pullbackCongr]

/-- Compatibility of `baseChangeHom` with a composite of section equalities: the base-change
factor of a composite `(h ≫ k)^* ΩP ≅ h^* k^* ΩP ⟶ h^* ΩN ⟶ ΩM` over `eM` is the composite of
the factors of `h` and `k`. -/
theorem baseChangeHom_pullbackComp_inv_app_comp_eq {S M N P : Scheme.{u}}
    {eM : S ⟶ M} {eN : S ⟶ N} {h : M ⟶ N} {k : N ⟶ P}
    {ΩM : M.Modules} {ΩN : N.Modules} {ΩP : P.Modules}
    (α : (pullback h).obj ΩN ⟶ ΩM)
    (β : (pullback k).obj ΩP ⟶ ΩN)
    {eP : S ⟶ P} (hf : eM ≫ h = eN) (hg : eN ≫ k = eP) :
    (pullbackCongr
        (by rw [← Category.assoc, hf, hg] : eM ≫ (h ≫ k) = eP)).inv.app ΩP ≫
        baseChangeHom ((pullbackComp h k).inv.app ΩP ≫ (pullback h).map β ≫ α) eM =
      ((pullbackCongr hg).inv.app ΩP ≫ baseChangeHom β eN) ≫
        ((pullbackCongr hf).inv.app ΩN ≫ baseChangeHom α eM) := by
  subst hf
  subst hg
  rw [baseChangeHom_pullbackComp_inv_app_comp]
  simp only [pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_refl, Category.assoc]
  simp

end

end AlgebraicGeometry.Scheme.Modules
