/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cover.AffineAtlas
public import TauCeti.AlgebraicGeometry.Modules.Gluing
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward.Basic
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Gluing a sheaf of modules from modules on an atlas of affine opens

Let `X` be a scheme with an affine atlas (`AlgebraicGeometry.Scheme.AffineAtlas`, the namespace of
the names below), a preordered family of affine opens `Uᵢ` covering `X` and locally directed.

A *system of modules* on the atlas (`AlgebraicGeometry.Scheme.AffineAtlas.ModuleSystem`) is a
`Γ(X, Uᵢ)`-module `Mᵢ` for every chart, with maps `Mⱼ → Mᵢ` for `i ≤ j`, linear over the
restriction `Γ(X, Uⱼ) → Γ(X, Uᵢ)` and compatible with composition, each of which induces a bijection
from the sections of the associated sheaf `Mⱼ~` to those of `Mᵢ~` over the opens inside the image
of `Spec Γ(X, Uᵢ)` in `Spec Γ(X, Uⱼ)`. This file glues such a system to a quasi-coherent sheaf of
modules `ℳ.glue` on `X`, whose sections over an open inside `Uᵢ` are those of `Mᵢ~`.

## Main definitions

* `ModuleSystem`: a system of modules on an affine atlas.
* `ModuleSystem.glue`: the glued sheaf of modules.
* `ModuleSystem.glueπ`: its projection to the pushforward of `Mᵢ~` from the chart `Spec Γ(X, Uᵢ)`.
* `ModuleSystem.transition`: the morphism from the pushforward of `Mⱼ~` to that of `Mᵢ~` induced by
  `Mⱼ → Mᵢ`, for `i ≤ j`.
* `ModuleSystem.glueLift`: the morphism into the glued sheaf given by a compatible family of
  morphisms to the pushforwards of the `Mᵢ~`.
* `ModuleSystem.restrictGlueIso`: the glued sheaf restricts to `Mᵢ~` on the chart `Spec Γ(X, Uᵢ)`.

## Main results

* `bijective_tildeToPushforward_app_of_isLocalizedModule`: the bijectivity holds for a localization
  at a function on `Uⱼ` whose basic open contains `Uᵢ`.
* `ModuleSystem.bijective_glueπ_app`: over an open inside `Uᵢ`, the sections of the glued sheaf are
  the sections of `Mᵢ~`.
* `ModuleSystem.glueLift_glueπ` and `ModuleSystem.glue_hom_ext`: the glued sheaf is the limit of
  the pushforwards of the `Mᵢ~` along the transition morphisms.
* `ModuleSystem.isQuasicoherent_glue`: the glued sheaf is quasi-coherent.

## Implementation notes

The glued sheaf is the pushforward, along `colimitIso`, of the glued module of a
`TauCeti.ModulesGlueData` on the spectra of the charts, whose transition morphisms are induced by
the maps `Mⱼ → Mᵢ` (`TauCeti.AlgebraicGeometry.tildeToPushforward`). This datum is not exported: the
glued sheaf is used through its projections and their universal property. It is adapted from
`TauCeti.Toric.Fan.divisorSheafGlueData`, for the sheaf of an invariant divisor on a toric scheme.

## References

* The Stacks Project, Tag 00AK (glueing sheaves) and Tag 009H (bases and sheaves).
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Chapitre 0, 3.3
  (gluing of sheaves), and Chapitre I, 1.3 (the sheaf associated with a module).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.AffineAtlas

open TauCeti.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} (𝒜 : X.AffineAtlas)

/-- A **system of modules** on an affine atlas: a module `Mᵢ` over the functions on every chart
`Uᵢ`, with maps `Mⱼ → Mᵢ` for `i ≤ j`, linear over the restriction of functions and compatible
with composition, each of which induces a bijection from the sections of `Mⱼ~` to those of `Mᵢ~`
over the opens inside the image of `Spec Γ(X, Uᵢ)` in `Spec Γ(X, Uⱼ)`. The map of `i ≤ i` is then
the identity (`AlgebraicGeometry.Scheme.AffineAtlas.ModuleSystem.map_refl`). -/
structure ModuleSystem where
  /-- The module over the functions on a chart. -/
  obj (i : 𝒜.Index) : ModuleCat.{u} Γ(X, 𝒜.chart i)
  /-- The restriction map to the module of a smaller chart. -/
  map {i j : 𝒜.Index} (h : i ≤ j) : obj j ⟶ (ModuleCat.restrictScalars (𝒜.res h).hom).obj (obj i)
  /-- The restriction maps compose. -/
  map_trans {i j k : 𝒜.Index} (h : i ≤ j) (h' : j ≤ k) (m : obj k) :
    map (h.trans h') m = map h (map h' m)
  /-- The morphism from `Mⱼ~` to the pushforward of `Mᵢ~` to `Spec Γ(X, Uⱼ)` induced by the
  restriction map is bijective on sections over the opens inside the image of `Spec Γ(X, Uᵢ)`. -/
  bijective_tildeToPushforward_app {i j : 𝒜.Index} (h : i ≤ j) (V : (Spec Γ(X, 𝒜.chart j)).Opens)
    (hV : V ≤ (Spec.map (𝒜.res h)).opensRange) :
    Function.Bijective ((tildeToPushforward (𝒜.res h) (map h)).app V)

attribute [simp ←] ModuleSystem.map_trans

/-- For `i ≤ j`, if a map `Mⱼ → Mᵢ`, linear over the restriction of functions, is a localization of
`Mⱼ` at a function on `Uⱼ` whose basic open contains `Uᵢ`, then it induces a bijection from the
sections of `Mⱼ~` to those of `Mᵢ~` over the opens inside the image of `Spec Γ(X, Uᵢ)`. -/
theorem bijective_tildeToPushforward_app_of_isLocalizedModule {i j : 𝒜.Index} (h : i ≤ j)
    {M : ModuleCat.{u} Γ(X, 𝒜.chart j)} {N : ModuleCat.{u} Γ(X, 𝒜.chart i)}
    (g : M ⟶ (ModuleCat.restrictScalars (𝒜.res h).hom).obj N) {f : Γ(X, 𝒜.chart j)}
    (hf : 𝒜.chart i ≤ X.basicOpen f) [IsLocalizedModule (.powers f) g.hom]
    {V : (Spec Γ(X, 𝒜.chart j)).Opens} (hV : V ≤ (Spec.map (𝒜.res h)).opensRange) :
    Function.Bijective ((tildeToPushforward (𝒜.res h) g).app V) :=
  bijective_tildeToPushforward_app _ g f fun y hy ↦ by
    obtain ⟨x, rfl⟩ := Scheme.Hom.mem_opensRange.mp (hV hy)
    rw [Spec.map_apply]
    exact (PrimeSpectrum.range_comap_subset_basicOpen_iff (𝒜.res h).hom f).2
      (X.isUnit_res_of_le_basicOpen f hf) ⟨x, rfl⟩

namespace ModuleSystem

open Scheme.Modules

variable {𝒜} (ℳ : 𝒜.ModuleSystem)

/-- The restriction map of a system of modules from a chart to itself is the identity. -/
@[simp]
theorem map_refl (i : 𝒜.Index) (m : ℳ.obj i) : ℳ.map (le_refl i) m = m := by
  have hinj := (ℳ.bijective_tildeToPushforward_app (le_refl i) ⊤
    (by simp [Scheme.Hom.opensRange_of_isIso])).1
  -- The map is injective on global sections, which are the elements of the modules.
  refine (ConcreteCategory.bijective_of_isIso (tilde.toOpen (ℳ.obj i) ⊤)).1 (hinj ?_)
  exact (tildeToPushforward_toOpen _ (ℳ.map (le_refl i)) (ℳ.map (le_refl i) m)).trans <|
    (congrArg (tilde.toOpen (ℳ.obj i) ⊤) (ℳ.map_trans _ _ m).symm).trans
      (tildeToPushforward_toOpen _ (ℳ.map (le_refl i)) m).symm

/-- The gluing datum of the sheaves `Mᵢ~` on the spectra of the charts of an affine atlas, along
the morphisms induced by the restriction maps of a system of modules. -/
private def glueData : TauCeti.ModulesGlueData 𝒜.openCover.functorOfLocallyDirected where
  obj i := tilde (ℳ.obj i)
  map f := tildeToPushforward (𝒜.res (leOfHom f)) (ℳ.map (leOfHom f))
  -- `using!` identifies the transition maps of the cover with the maps of spectra
  -- (`AffineAtlas.openCover_trans`).
  map_id i V s := by
    simpa only [pushforwardCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] using!
      tildeToPushforward_comp_pushforwardCongr_app_apply_of_eq_id (φ := 𝒜.res (le_refl i)) rfl
        (by simp) (ℳ.map (le_refl i)) (ℳ.map_refl i) V s
  map_comp f g V s := by
    simpa only [pushforwardCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] using!
      tildeToPushforward_comp_pushforwardCongr_app_apply_of_eq_comp (φ := 𝒜.res (leOfHom g))
        (ψ := 𝒜.res (leOfHom f)) (χ := 𝒜.res (leOfHom (f ≫ g))) rfl rfl rfl
        (𝒜.specMap_res_trans (leOfHom f) (leOfHom g)) (ℳ.map (leOfHom g)) (ℳ.map (leOfHom f))
        (ℳ.map (leOfHom (f ≫ g))) (ℳ.map_trans (leOfHom f) (leOfHom g)) V s

/-- The **glued sheaf** of a system of modules on an affine atlas of `X`: the sheaf of modules on
`X` whose sections over an open inside a chart `Uᵢ` are the sections of `Mᵢ~`
(`AlgebraicGeometry.Scheme.AffineAtlas.ModuleSystem.bijective_glueπ_app`). -/
def glue : X.Modules := (pushforward 𝒜.colimitIso.hom).obj ℳ.glueData.glued

/-- The morphism between the pushforwards to `X` of the sheaves `Mⱼ~` and `Mᵢ~` on two charts,
`i ≤ j`, induced by the restriction map `Mⱼ → Mᵢ`. -/
def transition {i j : 𝒜.Index} (h : i ≤ j) :
    (pushforward (𝒜.fromSpec j)).obj (tilde (ℳ.obj j)) ⟶
      (pushforward (𝒜.fromSpec i)).obj (tilde (ℳ.obj i)) :=
  (pushforward (𝒜.fromSpec j)).map (tildeToPushforward (𝒜.res h) (ℳ.map h)) ≫
    (pushforwardComp (Spec.map (𝒜.res h)) (𝒜.fromSpec j)).hom.app _ ≫
      (pushforwardCongr (𝒜.specMap_res_fromSpec h)).hom.app _

/-- The transition morphism, as a composite with the comparisons of pushforwards. -/
theorem transition_def {i j : 𝒜.Index} (h : i ≤ j) : ℳ.transition h =
    (pushforward (𝒜.fromSpec j)).map (tildeToPushforward (𝒜.res h) (ℳ.map h)) ≫
      (pushforwardComp (Spec.map (𝒜.res h)) (𝒜.fromSpec j)).hom.app _ ≫
        (pushforwardCongr (𝒜.specMap_res_fromSpec h)).hom.app _ := (rfl)

/-- On sections over an open `V` of `X`, the transition morphism applies the morphism of sheaves
induced by `Mⱼ → Mᵢ` over the preimage of `V` in `Spec Γ(X, Uⱼ)`, and restricts along the equality
of the two descriptions of the preimage of `V` in `Spec Γ(X, Uᵢ)`. -/
theorem transition_app_apply {i j : 𝒜.Index} (h : i ≤ j) (V : X.Opens)
    (s : Γ((pushforward (𝒜.fromSpec j)).obj (tilde (ℳ.obj j)), V)) :
    (ℳ.transition h).app V s = (tilde (ℳ.obj i)).presheaf.map
      (eqToHom ((congrArg (· ⁻¹ᵁ V) (𝒜.specMap_res_fromSpec h)).symm.trans
        (Scheme.Hom.comp_preimage _ _ V))).op
      ((tildeToPushforward (𝒜.res h) (ℳ.map h)).app (𝒜.fromSpec j ⁻¹ᵁ V) s) := by
  rw [transition]
  exact pushforward_composite_app _ _ _ (𝒜.specMap_res_fromSpec h) _ _ _ V s

/-- The transition morphism from a chart to itself is the identity. -/
@[simp]
theorem transition_refl (i : 𝒜.Index) : ℳ.transition (le_refl i) = 𝟙 _ :=
  -- By `AffineAtlas.openCover_trans` this is the identity law of the gluing datum on sections.
  Scheme.Modules.hom_ext _ _ fun V ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    (ℳ.transition_app_apply (le_refl i) V s).trans (ℳ.glueData.map_id i (𝒜.fromSpec i ⁻¹ᵁ V) s)

/-- The transition morphisms between three charts compose. -/
@[reassoc (attr := simp)]
theorem transition_comp {i j k : 𝒜.Index} (h : i ≤ j) (h' : j ≤ k) :
    ℳ.transition h' ≫ ℳ.transition h = ℳ.transition (h.trans h') := by
  rw [transition, transition, transition]
  exact pushforward_compatible _ _ _ _ _ _ (𝒜.specMap_res_trans h h').symm
    (𝒜.specMap_res_fromSpec _) (𝒜.specMap_res_fromSpec h') _ _ _ _ _ _ fun W s ↦
      -- The gluing datum composes up to the restriction along an equality of opens.
      ((tilde (ℳ.obj i)).presheaf.map_inv_apply_eq_iff
        (eqToIso (congrArg (· ⁻¹ᵁ W) (𝒜.specMap_res_trans h h').symm)).op).2
          (ℳ.glueData.map_comp (homOfLE h) (homOfLE h') W s)

/-- The projection from the glued sheaf to the pushforward of `Mᵢ~` from `Spec Γ(X, Uᵢ)`. -/
def glueπ (i : 𝒜.Index) : ℳ.glue ⟶ (pushforward (𝒜.fromSpec i)).obj (tilde (ℳ.obj i)) :=
  ℳ.glueData.pushforwardπ 𝒜.colimitIso.hom i ≫ (pushforwardCongr (𝒜.ι_colimitIso_hom i)).hom.app _

/-- The projections from the glued sheaf are compatible with the transition morphisms. -/
@[reassoc (attr := simp)]
theorem glueπ_transition {i j : 𝒜.Index} (h : i ≤ j) :
    ℳ.glueπ j ≫ ℳ.transition h = ℳ.glueπ i := by
  rw [glueπ, glueπ, transition]
  -- Both are projections of the gluing datum, up to `ιᵢ ≫ (colim ≅ X) = fromSpec i`.
  exact (comp_pushforwardCongr_hom_app_comp_map (𝒜.ι_colimitIso_hom j) (𝒜.ι_colimitIso_hom i)
    (𝒜.specMap_res_fromSpec h) _ _).trans
    (congrArg (· ≫ (pushforwardCongr (𝒜.ι_colimitIso_hom i)).hom.app _)
      (ℳ.glueData.pushforwardπ_map 𝒜.colimitIso.hom (homOfLE h)))

/-- **The sections of the glued sheaf over an open inside a chart `Uᵢ` are those of `Mᵢ~`**: the
projection to the pushforward of `Mᵢ~` is bijective on sections over every open of `X` in `Uᵢ`. -/
theorem bijective_glueπ_app (i : 𝒜.Index) {W : X.Opens} (hW : W ≤ 𝒜.chart i) :
    Function.Bijective ((ℳ.glueπ i).app W) := by
  -- By definition the transition morphisms of the gluing datum are induced by the maps of `ℳ`.
  have h hle := (ConcreteCategory.bijective_of_isIso
    (((pushforwardCongr (𝒜.ι_colimitIso_hom i)).hom.app (ℳ.glueData.obj i)).app W)).comp
    (ℳ.glueData.bijective_pushforwardπ_app 𝒜.colimitIso.hom
      (fun f ↦ ℳ.bijective_tildeToPushforward_app (leOfHom f)) hle)
  simp only [← ConcreteCategory.coe_comp, ← Scheme.Modules.Hom.comp_app] at h
  rw [glueπ]
  refine h <| (𝒜.colimitIso.hom.preimage_mono (hW.trans_eq ?_)).trans_eq
    (𝒜.colimitIso.hom.preimage_image_eq _)
  rw [← Scheme.Hom.opensRange_comp]
  simp only [𝒜.ι_colimitIso_hom i]
  exact (𝒜.isAffineOpen_chart i).opensRange_fromSpec.symm

section Lift

variable {N : X.Modules} (φ : ∀ i, N ⟶ (pushforward (𝒜.fromSpec i)).obj (tilde (ℳ.obj i)))
  (hφ : ∀ {i j : 𝒜.Index} (h : i ≤ j), φ j ≫ ℳ.transition h = φ i)

/-- The morphism into the glued sheaf given by a family of morphisms to the pushforwards of the
sheaves `Mᵢ~`, compatible with the transition morphisms. -/
def glueLift : N ⟶ ℳ.glue :=
  ℳ.glueData.liftPushforward 𝒜.colimitIso.hom
    (fun i ↦ φ i ≫ (pushforwardCongr (𝒜.ι_colimitIso_hom i)).inv.app _)
    -- The transition morphisms of the gluing datum are those of the system over equal triangles.
    fun {i j} f ↦ (Iso.eq_comp_inv ((pushforwardCongr (𝒜.ι_colimitIso_hom i)).app _)).2 <|
      (comp_pushforwardCongr_hom_app_comp_map (𝒜.ι_colimitIso_hom j) (𝒜.ι_colimitIso_hom i)
        (𝒜.specMap_res_fromSpec (leOfHom f)) (ℳ.glueData.map f) _).symm.trans <|
      (congrArg (· ≫ _) <| (Iso.eq_comp_inv
        ((pushforwardCongr (𝒜.ι_colimitIso_hom j)).app _)).1 rfl).trans <|
      (congrArg (φ j ≫ ·) (ℳ.transition_def (leOfHom f)).symm).trans (hφ (leOfHom f))

/-- The projections of the morphism given by a compatible family are the members of the family. -/
@[reassoc (attr := simp)]
theorem glueLift_glueπ (i : 𝒜.Index) : ℳ.glueLift φ hφ ≫ ℳ.glueπ i = φ i := by
  -- The two inverse identifications of pushforwards in the lift and the projection cancel.
  refine Eq.trans ?_ <| (Iso.eq_comp_inv ((pushforwardCongr (𝒜.ι_colimitIso_hom i)).app _)).1 rfl
  rw [glueLift, glueπ]
  -- Name the compatibility proved in the definition of the lift, to pass it to the lemma.
  generalize_proofs
  apply ℳ.glueData.liftPushforward_pushforwardπ_assoc
  assumption

/-- Two morphisms into the glued sheaf are equal if their composites with every projection are. -/
@[ext]
theorem glue_hom_ext {a b : N ⟶ ℳ.glue} (h : ∀ i, a ≫ ℳ.glueπ i = b ≫ ℳ.glueπ i) : a = b := by
  -- The projections are those of the gluing datum followed by isomorphisms.
  simp only [glueπ] at h
  exact ℳ.glueData.pushforward_hom_ext _ fun i ↦
    (cancel_mono_assoc_iff ((pushforwardCongr (𝒜.ι_colimitIso_hom i)).hom.app _)).mp (h i)

end Lift

/-- The morphism from the restriction of the glued sheaf to the chart `Spec Γ(X, Uᵢ)` to `Mᵢ~`
adjoint to the projection is an isomorphism. -/
instance isIso_homEquiv_symm_glueπ (i : 𝒜.Index) :
    IsIso (((restrictAdjunction (𝒜.fromSpec i)).homEquiv _ _).symm (ℳ.glueπ i)) := by
  have h := isIso_pullbackPushforwardAdjunction_homEquiv_symm_of_bijective (𝒜.fromSpec i) _ _
    (ℳ.glueπ i) fun _ hV ↦
      ℳ.bijective_glueπ_app i (hV.trans (𝒜.isAffineOpen_chart i).opensRange_fromSpec.le)
  rwa [← restrictFunctorIsoPullback_inv_app_comp_homEquiv_symm, isIso_comp_left_iff] at h

/-- **The glued sheaf restricts to `Mᵢ~` on the chart `Spec Γ(X, Uᵢ)`**, by the morphism adjoint
to the projection under the adjunction of restriction and pushforward. -/
def restrictGlueIso (i : 𝒜.Index) : ℳ.glue.restrict (𝒜.fromSpec i) ≅ tilde (ℳ.obj i) :=
  asIso (((restrictAdjunction (𝒜.fromSpec i)).homEquiv _ _).symm (ℳ.glueπ i))

/-- The isomorphism of the restriction of the glued sheaf to a chart with `Mᵢ~` is the morphism
adjoint to the projection, under the adjunction of restriction and pushforward. -/
@[simp]
theorem restrictGlueIso_hom (i : 𝒜.Index) :
    (ℳ.restrictGlueIso i).hom =
      ((restrictAdjunction (𝒜.fromSpec i)).homEquiv _ _).symm (ℳ.glueπ i) := (rfl)

/-- The inverse of the isomorphism of the restriction of the glued sheaf to a chart with `Mᵢ~` is
the inverse of the morphism adjoint to the projection. -/
@[simp]
theorem restrictGlueIso_inv (i : 𝒜.Index) :
    (ℳ.restrictGlueIso i).inv =
      inv (((restrictAdjunction (𝒜.fromSpec i)).homEquiv _ _).symm (ℳ.glueπ i)) := (rfl)

/-- The glued sheaf of a system of modules on an affine atlas is quasi-coherent. -/
instance isQuasicoherent_glue : ℳ.glue.IsQuasicoherent :=
  (ℳ.glue.isQuasicoherent_iff_of_openCover 𝒜.openCover).2 fun i ↦
    (SheafOfModules.isQuasicoherent (Spec Γ(X, 𝒜.chart i)).ringCatSheaf).prop_of_iso
      (ℳ.restrictGlueIso i).symm inferInstance

end ModuleSystem

end AlgebraicGeometry.Scheme.AffineAtlas
