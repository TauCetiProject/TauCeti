/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints

/-!
# Global sections of a geometric vector bundle

Sections of the structure morphism `𝕍(E) → X` correspond to global sections of the finite
locally free sheaf `E`, expressed as maps `𝒪_X → E`. A geometric section is a morphism from
`Over.mk (𝟙 X)` in `Over X`, so its defining equation is part of its type. The correspondence
is natural in `E`: a bundle map acts on geometric sections by composition and on sheaf
sections by its underlying morphism of sheaves.

The construction specializes the section-valued universal property of the total space to
`X → X` and removes the identity pullback using `Scheme.Modules.pullbackId`.
The forward and inverse formulas identify this normalization explicitly.

A global section `s ∈ Γ(X, E)` is thus a morphism of schemes `X ⟶ 𝕍(E)` splitting the projection
(`totalSpaceSection`), which determines `s`, and every splitting arises in this way
(`totalSpaceSection_inj`, `exists_totalSpaceSection_eq`). Its restriction along `f : Y ⟶ X` is the
point of `𝕍(E)` given by `f^* s` (`left_eq_comp_totalSpaceSection_iff`). These morphisms are
compatible with base change (`totalSpaceSection_comp_totalSpacePullbackFst_left`) and with bundle
maps (`totalSpaceSection_comp_map_left`).

Here `𝕍(E)` means `Spec_X (Sym E^∨)`, covariantly in the sheaf of sections `E`.
The references instead write `V(F) = Spec_X (Sym F)`, so this is their `V(E^∨)`;
its sections are `E^∨∨ ≅ E`.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.18.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- Sections of `𝕍(E) → X` are global sections `𝒪_X → E`. A section of the scheme morphism
is represented by a morphism in `Over X` from the identity of `X`. -/
def totalSpaceSectionEquiv (E : FiniteLocallyFreeSheaf X) :
    (Over.mk (𝟙 X) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) ≃
        (𝟙_ X.Modules ⟶ E.obj) :=
  (totalSpaceHomEquiv E (Over.mk (𝟙 X))).trans
    ((Iso.refl (𝟙_ X.Modules)).homCongr ((Scheme.Modules.pullbackId X).app E.obj))

/-- The sheaf section of a geometric section is obtained by identifying the identity
pullback of `E` with `E`. -/
theorem totalSpaceSectionEquiv_apply (E : FiniteLocallyFreeSheaf X)
    (s : Over.mk (𝟙 X) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    totalSpaceSectionEquiv E s =
      totalSpaceHomEquiv E (Over.mk (𝟙 X)) s ≫ (Scheme.Modules.pullbackId X).hom.app E.obj := by
  simp only [totalSpaceSectionEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_inv, Category.id_comp, Iso.app_hom]

/-- A global sheaf section gives a point of the total space after transporting it to the
identity pullback of `E`. -/
theorem totalSpaceSectionEquiv_symm_apply (E : FiniteLocallyFreeSheaf X)
    (s : 𝟙_ X.Modules ⟶ E.obj) :
    (totalSpaceSectionEquiv E).symm s =
      (totalSpaceHomEquiv E (Over.mk (𝟙 X))).symm
        (s ≫ (Scheme.Modules.pullbackId X).inv.app E.obj) := by
  simp [totalSpaceSectionEquiv, Iso.homCongr]

-- Not a simp lemma: totalSpaceScheme_map already simplifies the map inside its left-hand side.
/-- A bundle map acts on geometric sections by composition and on sheaf sections by its
underlying morphism of sheaves. -/
theorem totalSpaceSectionEquiv_comp_map {E F : FiniteLocallyFreeSheaf X} (a : E ⟶ F)
    (s : Over.mk (𝟙 X) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    totalSpaceSectionEquiv F (s ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map a)) = totalSpaceSectionEquiv E s ≫ a.hom := by
  rw [totalSpaceSectionEquiv_apply, totalSpaceHomEquiv_comp_map, totalSpaceSectionEquiv_apply]
  exact (Category.assoc _ _ _).trans
    (congrArg (totalSpaceHomEquiv E (Over.mk (𝟙 X)) s ≫ ·)
      ((Scheme.Modules.pullbackId X).hom.naturality a.hom)) |>.trans
        (Category.assoc _ _ _).symm

/-- The geometric section associated to the image of a sheaf section is its composite with
the bundle map. -/
@[simp]
theorem totalSpaceSectionEquiv_symm_comp {E F : FiniteLocallyFreeSheaf X} (a : E ⟶ F)
    (s : 𝟙_ X.Modules ⟶ E.obj) :
    (totalSpaceSectionEquiv F).symm (s ≫ a.hom) =
      (totalSpaceSectionEquiv E).symm s ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map a) := by
  apply (totalSpaceSectionEquiv F).injective
  simp only [Equiv.apply_symm_apply, totalSpaceSectionEquiv_comp_map]

/-! ### Global sections as morphisms of schemes -/

variable {Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)

/-- The morphism `X ⟶ 𝕍(E)` of a global section of `E`. -/
def totalSpaceSection (s : Γ(E.obj, ⊤)) : X ⟶ ((totalSpaceScheme X).obj E).left :=
  ((totalSpaceSectionEquiv E).symm (E.obj.unitHomEquivTop.symm s)).left

/-- `totalSpaceSection E s` is the underlying morphism of the point of `𝕍(E)` which
`totalSpaceSectionEquiv` assigns to the morphism `𝒪_X ⟶ E` of `s`. -/
lemma totalSpaceSection_def (s : Γ(E.obj, ⊤)) :
    totalSpaceSection E s =
      ((totalSpaceSectionEquiv E).symm (E.obj.unitHomEquivTop.symm s)).left :=
  (rfl)

/-- The morphism `X ⟶ 𝕍(E)` of a global section is a section of the projection. -/
@[reassoc (attr := simp)]
lemma totalSpaceSection_comp_totalSpaceProj (s : Γ(E.obj, ⊤)) :
    totalSpaceSection E s ≫ totalSpaceProj E = 𝟙 X :=
  -- `totalSpaceSectionEquiv` gives a morphism from `Over.mk (𝟙 X)` (`Over.mk_hom`).
  Over.w ((totalSpaceSectionEquiv E).symm (E.obj.unitHomEquivTop.symm s))

/-- A point `t : Y ⟶ 𝕍(E)` over `f : Y ⟶ X` is the restriction along `f` of the morphism of a global
section `s` exactly when the section of `f^* E` corresponding to `t` is the pullback of `s`. -/
lemma left_eq_comp_totalSpaceSection_iff (f : Y ⟶ X) (s : Γ(E.obj, ⊤))
    (t : Over.mk f ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    t.left = f ≫ totalSpaceSection E s ↔
      totalSpaceHomEquiv E (Over.mk f) t =
        (Scheme.Modules.unitHomEquivTop _).symm (f.pullbackSections E.obj ⊤ s) := by
  let g : Over.mk f ⟶ Over.mk (𝟙 X) := Over.homMk f
  let v : 𝟙_ X.Modules ⟶ E.obj := E.obj.unitHomEquivTop.symm s
  have hv : (Scheme.Modules.pullback f).map (v ≫ (Scheme.Modules.pullbackId X).inv.app E.obj) ≫
      (Scheme.Modules.pullbackComp f (𝟙 X)).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app E.obj =
      (Scheme.Modules.pullback f).map v := by
    rw [Scheme.Modules.pullbackComp_id_hom, ← Functor.map_comp, Category.assoc,
      Iso.inv_hom_id_app]
    exact congrArg _ (Category.comp_id v)
  have ht : totalSpaceHomEquiv E (Over.mk f) (g ≫ (totalSpaceSectionEquiv E).symm v) =
      (Scheme.Modules.unitHomEquivTop _).symm (f.pullbackSections E.obj ⊤ s) := by
    rw [totalSpaceSectionEquiv_symm_apply, comp_totalSpaceHomEquiv_symm_apply,
      Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_symm_pullbackSections]
    -- `hv` is stated for `f`, which is the underlying morphism of `g` (`Over.homMk_left`).
    exact congrArg (_ ≫ ·) hv
  rw [← ht, (totalSpaceHomEquiv E _).apply_eq_iff_eq, totalSpaceSection_def]
  -- The underlying morphism of `g ≫ _` is `f ≫ _` (`Over.comp_left`).
  exact ⟨fun h ↦ Over.OverMorphism.ext h, fun h ↦ congrArg (·.left) h⟩

/-- A global section of `E` is determined by its morphism `X ⟶ 𝕍(E)`. -/
lemma totalSpaceSection_injective : Function.Injective (totalSpaceSection E) := fun s s' h ↦ by
  rw [totalSpaceSection_def, totalSpaceSection_def] at h
  exact E.obj.unitHomEquivTop.symm.injective
    ((totalSpaceSectionEquiv E).symm.injective (Over.OverMorphism.ext h))

/-- Two global sections of `E` are equal exactly when their morphisms `X ⟶ 𝕍(E)` are. -/
@[simp]
lemma totalSpaceSection_inj {s s' : Γ(E.obj, ⊤)} :
    totalSpaceSection E s = totalSpaceSection E s' ↔ s = s' :=
  (totalSpaceSection_injective E).eq_iff

/-- Every section `X ⟶ 𝕍(E)` of the projection is the morphism of a global section of `E`. -/
lemma exists_totalSpaceSection_eq (t : X ⟶ ((totalSpaceScheme X).obj E).left)
    (ht : t ≫ totalSpaceProj E = 𝟙 X) : ∃ s, totalSpaceSection E s = t := by
  obtain ⟨v, hv⟩ := (totalSpaceSectionEquiv E).symm.surjective (Over.homMk t ht)
  obtain ⟨s, rfl⟩ := E.obj.unitHomEquivTop.symm.surjective v
  -- The underlying morphism of `Over.homMk t ht` is `t` (`Over.homMk_left`).
  exact ⟨s, (totalSpaceSection_def E s).trans (congrArg (·.left) hv)⟩

/-- The section of `(𝟙 Y ≫ f)^* M` which `totalSpaceHomEquiv_map_comp_totalSpacePullbackFst`
attaches to the pullback along `f` of a section `s` of `M` is the pullback of `s`. The equation
`M' = f^* M` is a hypothesis so that it can be eliminated. -/
private lemma unitHomEquivTop_symm_comp_pullbackId_inv_comp (f : Y ⟶ X) (M : X.Modules)
    {M' : Y.Modules} (h : M' = (Scheme.Modules.pullback f).obj M) (s : Γ(M, ⊤)) :
    (M'.unitHomEquivTop.symm ((eqToHom h.symm).app ⊤ (f.pullbackSections M ⊤ s)) ≫
        (Scheme.Modules.pullbackId Y).inv.app M') ≫
      eqToHom (congrArg (Scheme.Modules.pullback (𝟙 Y)).obj h) ≫
        (Scheme.Modules.pullbackComp (𝟙 Y) f).hom.app M =
      (Scheme.Modules.unitHomEquivTop _).symm ((𝟙 Y ≫ f).pullbackSections M ⊤ s) := by
  subst h
  let P := (Scheme.Modules.pullback f).obj M
  have h1 : ((Scheme.Modules.pullbackId Y).inv.app P).app ⊤ (f.pullbackSections M ⊤ s) =
      (𝟙 Y : Y ⟶ Y).pullbackSections P ⊤ (f.pullbackSections M ⊤ s) := by
    conv_lhs => rw [← Scheme.Hom.pullbackSections_id P ⊤ (f.pullbackSections M ⊤ s)]
    exact ((Scheme.Modules.pullbackId Y).app P).modules_hom_inv_id_app_apply ⊤ _
  have h2 : ((Scheme.Modules.pullbackComp (𝟙 Y) f).hom.app M).app ⊤
      ((𝟙 Y : Y ⟶ Y).pullbackSections P ⊤ (f.pullbackSections M ⊤ s)) =
        (𝟙 Y ≫ f).pullbackSections M ⊤ s :=
    (congrArg (fun x ↦ ((Scheme.Modules.pullbackComp (𝟙 Y) f).hom.app M).app ⊤ x)
      (Scheme.Hom.pullbackSections_comp f M ⊤ (𝟙 Y) s)).symm.trans
        (((Scheme.Modules.pullbackComp (𝟙 Y) f).app M).modules_inv_hom_id_app_apply ⊤ _)
  -- `rw` cannot rewrite here: the composites mix the `Y.Modules` and underlying sheaf category
  -- instances, so the remaining steps are applied as terms.
  simp only [eqToHom_refl]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
    ((congrArg (· ≫ _) ((Scheme.Modules.unitHomEquivTop_symm_comp _ _).trans
      (congrArg _ h1))).trans
        ((Scheme.Modules.unitHomEquivTop_symm_comp _ _).trans (congrArg _ h2)))

/-- The base change of total spaces along `f` carries the morphism of the pullback of a global
section `s` to the morphism of `s`. The transport is along
`FiniteLocallyFreeSheaf.pullback_obj_obj`, which identifies the sheaf underlying `f^* E`. -/
@[reassoc]
theorem totalSpaceSection_comp_totalSpacePullbackFst_left (f : Y ⟶ X) (s : Γ(E.obj, ⊤)) :
    totalSpaceSection ((FiniteLocallyFreeSheaf.pullback f).obj E)
        ((eqToHom (pullback_obj_obj f E).symm).app ⊤ (f.pullbackSections E.obj ⊤ s)) ≫
      (totalSpacePullbackFst f E).left = f ≫ totalSpaceSection E s := by
  let F := (FiniteLocallyFreeSheaf.pullback f).obj E
  let t := (totalSpaceSectionEquiv F).symm (F.obj.unitHomEquivTop.symm
    ((eqToHom (pullback_obj_obj f E).symm).app ⊤ (f.pullbackSections E.obj ⊤ s)))
  have ht : totalSpaceHomEquiv F (Over.mk (𝟙 Y)) t = _ :=
    (Equiv.eq_symm_apply _).mp (totalSpaceSectionEquiv_symm_apply F _)
  -- `(Over.map f).obj (Over.mk (𝟙 Y))` is `Over.mk (𝟙 Y ≫ f)`, and `(Over.map f).map t` has the
  -- same underlying morphism as `t` (`Over.map_map_left`).
  have h := (left_eq_comp_totalSpaceSection_iff E (𝟙 Y ≫ f) s
    ((Over.map f).map t ≫ totalSpacePullbackFst f E)).mpr
    ((totalSpaceHomEquiv_map_comp_totalSpacePullbackFst f E t).trans
      ((congrArg (· ≫ _) ht).trans
        (unitHomEquivTop_symm_comp_pullbackId_inv_comp f E.obj (pullback_obj_obj f E) s)))
  exact h.trans (congrArg (· ≫ _) (Category.id_comp f))

/-- The morphism of total spaces induced by `a : E ⟶ F` carries the morphism of a global section `s`
of `E` to the morphism of its image in `F`. -/
-- Not a `simp` lemma: `totalSpaceScheme_map` already simplifies the map in its left-hand side.
@[reassoc]
theorem totalSpaceSection_comp_map_left {E F : FiniteLocallyFreeSheaf X} (a : E ⟶ F)
    (s : Γ(E.obj, ⊤)) :
    totalSpaceSection E s ≫ ((totalSpaceScheme X).map a).left =
      totalSpaceSection F (a.hom.app ⊤ s) := by
  rw [totalSpaceSection_def, totalSpaceSection_def, ← Scheme.Modules.unitHomEquivTop_symm_comp]
  -- The left-hand side is the underlying morphism of a composite in `Over X` (`Over.comp_left`).
  exact congrArg (·.left) (totalSpaceSectionEquiv_symm_comp a (E.obj.unitHomEquivTop.symm s)).symm

end

end TauCeti.AlgebraicGeometry
