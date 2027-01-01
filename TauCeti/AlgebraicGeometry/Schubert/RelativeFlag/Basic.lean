/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.BaseChange

import TauCeti.AlgebraicGeometry.Gluing.Relative

/-!
# The flag bundle of a quasi-coherent sheaf

Let `E` be a quasi-coherent `𝒪_X`-module on a scheme `X` and `q : Fin n → ℕ` a list of quotient
ranks. This file glues the flag schemes `TauCeti.AlgebraicGeometry.flagScheme Γ(X, U) Γ(E, U) q`
over `Spec Γ(X, U)`, for `U` ranging over the affine opens of `X`, into the **flag bundle**
`AlgebraicGeometry.Scheme.Modules.flagBundle E q`, a scheme over `X` whose part over each affine
open `U` is the flag scheme of `Γ(E, U)`
(`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleι_fromSpec`). As for the flag scheme of a
module, `q i` is the rank of the `i`th quotient and the kernels increase with `i`; for `E` finite
locally free of rank `N`, the kernels have ranks `N - q i`. The construction applies to every
quasi-coherent `E`. For a fixed morphism `T ⟶ X`, the file
`TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Classified` describes the morphisms
`T ⟶ flagBundle E q` over `X` by nested families of quotients of the pullback of `E` to `T`.

The construction is that of the relative Grassmannian
`AlgebraicGeometry.Scheme.Modules.grassmannian`. For affine opens `V ≤ U`, restriction of sections
exhibits `Γ(E, V)` as the base change of `Γ(E, U)` along `Γ(X, U) → Γ(X, V)`, so the flag scheme of
`Γ(E, V)` is the fibre product of `Spec Γ(X, V)` with the flag scheme of `Γ(E, U)` over
`Spec Γ(X, U)` (`IsBaseChange.isPullback_flagSchemeHom`). These comparison morphisms
`AlgebraicGeometry.Scheme.Modules.flagBundleChartMap` compose, so they form a relative gluing datum
over the directed cover of `X` by all of its affine opens, and no choice of cover or of
trivialisations enters the construction. Over an affine scheme `X` the flag bundle is the flag
scheme of `Γ(E, ⊤)` (`AlgebraicGeometry.Scheme.Modules.isIso_flagBundleι_top`).

On each affine open, the projections of the flag scheme to the Grassmannians of its steps commute
with the comparison morphisms. They glue to the projections
`AlgebraicGeometry.Scheme.Modules.flagBundleπ` of the flag bundle to the relative Grassmannians.
For the empty list of ranks the flag bundle is `X`, and for a single rank it is the relative
Grassmannian.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.flagBundleChart E q U`: the flag scheme of `Γ(E, U)` with
  quotient ranks `q`, for an affine open `U`.
* `AlgebraicGeometry.Scheme.Modules.flagBundleChartMap E q h`: for affine opens `V ≤ U`, the
  morphism from the flag scheme of `Γ(E, V)` to that of `Γ(E, U)` over
  `Spec Γ(X, V) ⟶ Spec Γ(X, U)`.
* `AlgebraicGeometry.Scheme.Modules.flagBundle E q`: the flag bundle.
* `AlgebraicGeometry.Scheme.Modules.flagBundleToBase E q`: its structure morphism to `X`.
* `AlgebraicGeometry.Scheme.Modules.flagBundleι E q U`: the inclusion of the flag scheme of
  `Γ(E, U)` as the part over the affine open `U`.
* `AlgebraicGeometry.Scheme.Modules.flagBundleOpenCover E q`: the open cover by these parts,
  locally directed along `flagBundleChartMap`.
* `AlgebraicGeometry.Scheme.Modules.flagBundleπ E q i`: the projection to the relative
  Grassmannian `E.grassmannian (q i)` of the `i`th step.
* `AlgebraicGeometry.Scheme.Modules.flagBundleIsoGrassmannian E q h i hd`: for a list of length one,
  the isomorphism over `X` from the flag bundle to the relative Grassmannian of its step.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleChartMap`: for affine opens `V ≤ U`, the
  flag scheme of `Γ(E, V)` is the part of the flag scheme of `Γ(E, U)` over `V`.
* `AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleι_fromSpec`: over an affine open `U`, the
  flag bundle is the flag scheme of `Γ(E, U)` over `Spec Γ(X, U)`.
* `AlgebraicGeometry.Scheme.Modules.flagBundleToBase_preimage`: the preimage of an affine
  open is the image of its chart.
* `AlgebraicGeometry.Scheme.Modules.isIso_flagBundleι_top`: over an affine scheme the part over
  `⊤` is the whole flag bundle.
* `AlgebraicGeometry.Scheme.Hom.flagBundle_hom_ext_of_affinePairs`: for `f : Y ⟶ X`, it
  suffices to test equality on the parts over affine opens of `Y` mapping into affine opens of `X`.
* `AlgebraicGeometry.Scheme.Modules.flagBundle_hom_ext` and
  `AlgebraicGeometry.Scheme.Modules.flagBundleι_glueMorphismsOfLocallyDirected`: morphisms out of
  the flag bundle are determined by, and glued from, their restrictions to the parts over the
  affine opens.
* `AlgebraicGeometry.Scheme.Modules.flagBundleToBase_iff`: a property local on the target holds for
  `flagBundle E q ⟶ X` exactly when it holds over every affine open.
* `AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleToBase_iff`: a square with the structure
  morphism as its left side is Cartesian exactly when it is Cartesian over every affine open.
* `AlgebraicGeometry.Scheme.Modules.flagBundleι_flagBundleπ`,
  `AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleπ` and
  `AlgebraicGeometry.Scheme.Modules.flagBundleπ_toBase`: over an affine open `U`, the projection is
  that of the flag scheme of `Γ(E, U)`, and the projections lie over `X`.
* `AlgebraicGeometry.Scheme.Modules.isIso_flagBundleToBase_empty` and
  `AlgebraicGeometry.Scheme.Modules.isIso_flagBundleπ_singleton`: the flag bundle of the empty list
  is `X`, and that of a single rank is the relative Grassmannian. Use
  `AlgebraicGeometry.Scheme.Modules.isIso_flagBundleπ_of_eq_one` for a list whose length is only
  provably one.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.9, for
  flag bundles.
* [The Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH), for relative
  gluing.

## Source

The construction is adapted from `Grassmannians.Refinement.relativeFlag` in Richard Eager's
unpublished Lean formalization of Grassmannians. The affine pullback criterion adapts the
descent step of his `Grassmannians.Refinement.GapAtlas.isPullback_toFlag` and follows
`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHom` for the comparison of
the charts over affine opens with the pullbacks. The isomorphism
`AlgebraicGeometry.Scheme.Modules.flagBundleIsoGrassmannian` is adapted from
`relativeSingleRankIso` in his `Grassmannians.Refinement.RelativeEnds`.
-/

public section

universe u

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {n : ℕ} (q : Fin n → ℕ)

/-- The flag scheme of the sections of `E` over an affine open `U`, with quotient ranks `q`: a
scheme over `Spec Γ(X, U)`. -/
noncomputable abbrev flagBundleChart (U : X.affineOpens) : Scheme.{u} :=
  (flagScheme Γ(X, U.val) Γ(E, U.val) q).left

/-- For affine opens `V ≤ U`, the morphism from the flag scheme of `Γ(E, V)` to the flag scheme of
`Γ(E, U)` over the restriction `Spec Γ(X, V) ⟶ Spec Γ(X, U)`: `Γ(E, V)` is the base change of
`Γ(E, U)` along restriction of functions, and this is `IsBaseChange.flagSchemeHom` for that base
change. It identifies the flag scheme of `Γ(E, V)` with the part of the flag scheme of `Γ(E, U)`
over `V` (`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleChartMap`). -/
noncomputable def flagBundleChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    flagBundleChart E q V ⟶ flagBundleChart E q U :=
  letI := restrictionAlgebra h
  letI := restrictionModule E h
  haveI := isScalarTower_restriction E h
  (E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h fun _ ↦ rfl).flagSchemeHom q

/-- `flagBundleChartMap` is `IsBaseChange.flagSchemeHom` for the base change of sections along
restriction of functions
(`AlgebraicGeometry.Scheme.Modules.isBaseChange_sectionsRestrictionLinearMap`), so the lemmas about
`IsBaseChange.flagSchemeHom` compute it. -/
theorem flagBundleChartMap_eq {U V : X.affineOpens} (h : V.val ≤ U.val) :
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    flagBundleChartMap E q h =
      (E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).flagSchemeHom q :=
  (rfl)

/-- **The flag scheme over a smaller affine open.** For affine opens `V ≤ U`, the flag scheme of
`Γ(E, V)` is the fibre product of `Spec Γ(X, V)` with the flag scheme of `Γ(E, U)` over
`Spec Γ(X, U)`, with projections `flagBundleChartMap` and the structure morphism. -/
theorem isPullback_flagBundleChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    IsPullback (flagBundleChartMap E q h) (flagScheme Γ(X, V.val) Γ(E, V.val) q).hom
      (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom (Spec.map (X.presheaf.map (homOfLE h).op)) := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  have hres : Spec.algebraMap Γ(X, U.val) Γ(X, V.val) =
      Spec.map (X.presheaf.map (homOfLE h).op) := by
    rw [Spec.algebraMap, algebraMap_restrictionAlgebra, CommRingCat.ofHom_hom]
  rw [flagBundleChartMap_eq, ← hres]
  exact IsBaseChange.isPullback_flagSchemeHom _ q

/-- `flagBundleChartMap` lies over the restriction `Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
@[reassoc (attr := simp)]
theorem flagBundleChartMap_toSpec {U V : X.affineOpens} (h : V.val ≤ U.val) :
    flagBundleChartMap E q h ≫ (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom =
      (flagScheme Γ(X, V.val) Γ(E, V.val) q).hom ≫ Spec.map (X.presheaf.map (homOfLE h).op) :=
  (isPullback_flagBundleChartMap E q h).w

/-- On the `i`th step, `flagBundleChartMap` is the comparison morphism `grassmannianChartMap` of
the Grassmannians of the sections. -/
@[reassoc (attr := simp)]
theorem flagBundleChartMap_flagSchemeπ {U V : X.affineOpens} (h : V.val ≤ U.val) (i : Fin n) :
    flagBundleChartMap E q h ≫ flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i =
      flagSchemeπ Γ(X, V.val) Γ(E, V.val) q i ≫ grassmannianChartMap E (q i) h := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  rw [flagBundleChartMap_eq, grassmannianChartMap_eq, IsBaseChange.flagSchemeHom_π]

/-- For affine opens `V ≤ U`, `flagBundleChartMap` is an open immersion, as the base change of the
open immersion `Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
instance isOpenImmersion_flagBundleChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    IsOpenImmersion (flagBundleChartMap E q h) :=
  haveI := U.property.isOpenImmersion_SpecMap_presheaf_map V.property (homOfLE h).op
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_flagBundleChartMap E q h).flip inferInstance

/-- **The comparison morphisms compose.** For affine opens `W ≤ V ≤ U`, the comparison morphisms
for `W ≤ V` and `V ≤ U` compose to the comparison morphism for `W ≤ U`. -/
@[reassoc (attr := simp)]
theorem flagBundleChartMap_comp {U V W : X.affineOpens} (hWV : W.val ≤ V.val)
    (hVU : V.val ≤ U.val) :
    flagBundleChartMap E q hWV ≫ flagBundleChartMap E q hVU =
      flagBundleChartMap E q (hWV.trans hVU) := by
  apply flagScheme_hom_ext
  · rw [Category.assoc, flagBundleChartMap_toSpec, flagBundleChartMap_toSpec_assoc,
      flagBundleChartMap_toSpec, ← Spec.map_comp, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  · intro i
    rw [Category.assoc, flagBundleChartMap_flagSchemeπ, flagBundleChartMap_flagSchemeπ_assoc,
      grassmannianChartMap_comp, flagBundleChartMap_flagSchemeπ]

/-- For an affine open `U`, the comparison morphism of the flag scheme of `Γ(E, U)` with itself is
the identity. -/
@[simp]
theorem flagBundleChartMap_self (U : X.affineOpens) :
    flagBundleChartMap E q (le_refl U.val) = 𝟙 _ :=
  (cancel_mono_id (flagBundleChartMap E q (le_refl U.val))).mp
    (flagBundleChartMap_comp E q (le_refl U.val) (le_refl U.val))

-- Over a transition of the directed affine cover, the chart over the smaller open is the
-- pullback of the chart over the larger open.
private lemma isPullback_flagBundleChartMap_isoSpec_inv {U V : X.affineOpens} (h : V ⟶ U) :
    IsPullback (flagBundleChartMap E q (leOfHom h))
      ((flagScheme Γ(X, V.val) Γ(E, V.val) q).hom ≫ V.property.isoSpec.inv)
      ((flagScheme Γ(X, U.val) Γ(E, U.val) q).hom ≫ U.property.isoSpec.inv)
      (X.directedAffineCover.functorOfLocallyDirected.map h) := by
  have hmap : X.directedAffineCover.functorOfLocallyDirected.map h = X.homOfLE (leOfHom h) := by
    refine (Scheme.Cover.functorOfLocallyDirected_map X.directedAffineCover h).trans ?_
    exact (congrArg (fun f : V ⟶ U ↦ X.directedAffineCover.trans f) (homOfLE_leOfHom h)).symm.trans
      (Scheme.directedAffineCover_trans (leOfHom h))
  rw [hmap]
  exact (isPullback_flagBundleChartMap E q (leOfHom h)).paste_vert
    (IsAffineOpen.isPullback_SpecMap_presheaf_map_isoSpec_inv U.property V.property (leOfHom h))

-- The relative gluing datum of the flag bundle: the flag schemes of the sections over the affine
-- opens `U ≅ Spec Γ(X, U)` of `X`, with the comparison morphisms for `V ≤ U`, which identify the
-- flag scheme of `Γ(E, V)` with the part of the flag scheme of `Γ(E, U)` over `V`.
private noncomputable def flagBundleGluingData : X.directedAffineCover.RelativeGluingData where
  functor :=
    { obj U := flagBundleChart E q U
      map h := flagBundleChartMap E q (leOfHom h)
      map_id U := flagBundleChartMap_self E q U
      map_comp h h' := (flagBundleChartMap_comp E q (leOfHom h) (leOfHom h')).symm }
  natTrans :=
    { app (U : X.affineOpens) :=
        (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom ≫ U.property.isoSpec.inv
      naturality _ _ h := (isPullback_flagBundleChartMap_isoSpec_inv E q h).w }
  equifibered _ _ h := isPullback_flagBundleChartMap_isoSpec_inv E q h

/-- The **flag bundle** of a quasi-coherent `𝒪_X`-module `E` with quotient ranks `q`: the scheme
over `X` glued from the flag schemes of the sections `Γ(E, U)` over the affine opens
`U ≅ Spec Γ(X, U)` of `X`. Its part over an affine open `U` is the flag scheme of `Γ(E, U)`
(`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleι_fromSpec`). -/
noncomputable def flagBundle : Scheme.{u} :=
  (flagBundleGluingData E q).glued

/-- The structure morphism of the flag bundle to `X`. -/
noncomputable def flagBundleToBase : flagBundle E q ⟶ X :=
  (flagBundleGluingData E q).toBase

/-- The inclusion of the flag scheme of the sections over an affine open `U` into the flag bundle,
as the part over `U`. -/
noncomputable def flagBundleι (U : X.affineOpens) : flagBundleChart E q U ⟶ flagBundle E q :=
  colimit.ι (flagBundleGluingData E q).functor U

/-- For affine opens `V ≤ U`, the inclusion of the part over `V` factors through the inclusion of
the part over `U`. -/
@[reassoc (attr := simp)]
theorem flagBundleChartMap_flagBundleι {U V : X.affineOpens} (h : V.val ≤ U.val) :
    flagBundleChartMap E q h ≫ flagBundleι E q U = flagBundleι E q V :=
  colimit.w (flagBundleGluingData E q).functor (homOfLE h)

/-- **The flag bundle over an affine open.** For an affine open `U` of `X`, the part of the flag
bundle over `U` is the flag scheme of `Γ(E, U)`: the square formed by the inclusion of
`U ≅ Spec Γ(X, U)` and the structure morphisms is a pullback square. -/
theorem isPullback_flagBundleι (U : X.affineOpens) :
    IsPullback ((flagScheme Γ(X, U.val) Γ(E, U.val) q).hom ≫ U.property.isoSpec.inv)
      (flagBundleι E q U) U.val.ι (flagBundleToBase E q) :=
  (flagBundleGluingData E q).isPullback_natTrans_ι_toBase U

/-- The inclusion `flagBundleι E q U` of the part of the flag bundle over an affine open `U` is an
open immersion, as the base change of the open immersion `U ⟶ X`. -/
instance isOpenImmersion_flagBundleι (U : X.affineOpens) :
    IsOpenImmersion (flagBundleι E q U) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_flagBundleι E q U)
    inferInstance

/-- **The flag bundle over an affine open**, with base `Spec Γ(X, U)`: the square formed by
`Spec Γ(X, U) ⟶ X` and the structure morphisms is a pullback square. -/
theorem isPullback_flagBundleι_fromSpec (U : X.affineOpens) :
    IsPullback (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom (flagBundleι E q U) U.property.fromSpec
      (flagBundleToBase E q) :=
  (isPullback_flagBundleι E q U).of_iso (Iso.refl _) U.property.isoSpec (Iso.refl _) (Iso.refl _)
    (by simp) (by simp)
    (by rw [Iso.refl_hom, Category.comp_id]; exact (IsAffineOpen.isoSpec_hom_fromSpec _).symm)
    (by simp)

/-- On the part over an affine open `U`, the structure morphism of the flag bundle is the structure
morphism of the flag scheme of `Γ(E, U)` followed by `Spec Γ(X, U) ⟶ X`. -/
@[reassoc (attr := simp)]
theorem flagBundleι_toBase (U : X.affineOpens) :
    flagBundleι E q U ≫ flagBundleToBase E q =
      (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom ≫ U.property.fromSpec :=
  (isPullback_flagBundleι_fromSpec E q U).w.symm

/-- The preimage of an affine open under the structure morphism is the image of the
corresponding chart. -/
theorem flagBundleToBase_preimage (U : X.affineOpens) :
    flagBundleToBase E q ⁻¹ᵁ U.val = (flagBundleι E q U).opensRange := by
  rw [← U.val.opensRange_ι, Scheme.preimage_opensRange_of_isPullback (isPullback_flagBundleι E q U)]

/-- Over an affine scheme `X`, the part of the flag bundle over the affine open `⊤` is all of it,
because `Spec Γ(X, ⊤) ⟶ X` is an isomorphism. -/
instance isIso_flagBundleι_top [IsAffine X] :
    IsIso (flagBundleι E q ⟨⊤, isAffineOpen_top X⟩) := by
  have : IsIso (isAffineOpen_top X).fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  exact (isPullback_flagBundleι_fromSpec E q ⟨⊤, isAffineOpen_top X⟩).isIso_snd_of_isIso

/-- The open cover of the flag bundle by the flag schemes of the sections over the affine opens `U`
of `X`, with members `flagBundleChart E q U`
(`AlgebraicGeometry.Scheme.Modules.flagBundleOpenCover_X`), inclusions `flagBundleι E q U`
(`AlgebraicGeometry.Scheme.Modules.flagBundleOpenCover_f`) and transition maps
`flagBundleChartMap` (`AlgebraicGeometry.Scheme.Modules.flagBundleOpenCover_trans`). Morphisms out
of the flag bundle are glued along it with
`AlgebraicGeometry.Scheme.OpenCover.glueMorphismsOfLocallyDirected`
(`AlgebraicGeometry.Scheme.Modules.flagBundleι_glueMorphismsOfLocallyDirected`).
The equality `⨆ U : X.affineOpens, (flagBundleι E q U).opensRange = ⊤` is
`(flagBundleOpenCover E q).iSup_opensRange`. -/
@[expose] noncomputable def flagBundleOpenCover : (flagBundle E q).OpenCover where
  I₀ := X.directedAffineCover.I₀
  X := flagBundleChart E q
  f := flagBundleι E q
  -- `I₀`, `X` and `f` are spelled out so that they compute for consumers; the covering property
  -- is that of Mathlib's cover of the glued scheme, read off the private gluing datum by a proof
  -- term, which is elaborated privately
  mem₀ := by exact (flagBundleGluingData E q).cover.mem₀

instance : Category (flagBundleOpenCover E q).I₀ :=
  inferInstanceAs (Category X.directedAffineCover.I₀)

instance : Quiver.IsThin (flagBundleOpenCover E q).I₀ :=
  inferInstanceAs (Quiver.IsThin X.directedAffineCover.I₀)

instance : Small.{u} (flagBundleOpenCover E q).I₀ :=
  inferInstanceAs (Small.{u} X.affineOpens)

noncomputable instance : (flagBundleOpenCover E q).LocallyDirected where
  trans h := flagBundleChartMap E q (leOfHom h)
  trans_id U := flagBundleChartMap_self E q U
  trans_comp h h' := (flagBundleChartMap_comp E q (leOfHom h) (leOfHom h')).symm
  w h := flagBundleChartMap_flagBundleι E q (leOfHom h)
  -- local directedness is that of Mathlib's cover of the glued scheme
  directed := by exact (flagBundleGluingData E q).cover.exists_lift_trans_eq
  property_trans h := isOpenImmersion_flagBundleChartMap E q (leOfHom h)

/-- The member of `flagBundleOpenCover` at an affine open `U` is the flag scheme of `Γ(E, U)`. -/
theorem flagBundleOpenCover_X (U : X.affineOpens) :
    (flagBundleOpenCover E q).X U = flagBundleChart E q U :=
  (rfl)

/-- The inclusion of the member of `flagBundleOpenCover` at an affine open `U` is
`flagBundleι E q U`. -/
@[simp]
theorem flagBundleOpenCover_f (U : X.affineOpens) :
    (flagBundleOpenCover E q).f U = flagBundleι E q U :=
  (rfl)

/-- The transition map of `flagBundleOpenCover` for affine opens `V ≤ U` is
`flagBundleChartMap`. -/
@[simp]
theorem flagBundleOpenCover_trans {U V : X.affineOpens} (h : V ⟶ U) :
    (flagBundleOpenCover E q).trans h = flagBundleChartMap E q (leOfHom h) :=
  (rfl)

/-- **Gluing morphisms out of the flag bundle.** Morphisms `g U` out of the flag schemes of the
sections over the affine opens `U` that are compatible with the comparison morphisms
`flagBundleChartMap` glue along `flagBundleOpenCover` to a morphism out of the flag bundle, which
restricts to `g U` on the part over `U`. -/
@[reassoc (attr := simp)]
theorem flagBundleι_glueMorphismsOfLocallyDirected {Y : Scheme.{u}}
    (g : ∀ U : X.affineOpens, flagBundleChart E q U ⟶ Y)
    (h : ∀ {U V : X.affineOpens} (hVU : V.val ≤ U.val), flagBundleChartMap E q hVU ≫ g U = g V)
    (U : X.affineOpens) :
    flagBundleι E q U ≫
        (flagBundleOpenCover E q).glueMorphismsOfLocallyDirected g (fun hVU ↦ h (leOfHom hVU)) =
      g U :=
  -- the members, inclusions and transition maps of `flagBundleOpenCover` are `flagBundleChart`,
  -- `flagBundleι` and `flagBundleChartMap`, by the definition of `flagBundleOpenCover`
  (flagBundleOpenCover E q).map_glueMorphismsOfLocallyDirected g _ U

variable {E q} in
/-- Two morphisms out of the flag bundle agree as soon as they agree on the parts over all affine
opens. -/
theorem flagBundle_hom_ext {Y : Scheme.{u}} {f g : flagBundle E q ⟶ Y}
    (h : ∀ U : X.affineOpens, flagBundleι E q U ≫ f = flagBundleι E q U ≫ g) : f = g :=
  -- the members of `flagBundleOpenCover` are included by `flagBundleι`, by the definition of
  -- `flagBundleOpenCover`
  (flagBundleOpenCover E q).hom_ext f g h

/-- **Locality on the base.** A property of morphisms local on the target holds for the structure
morphism `flagBundle E q ⟶ X` exactly when it holds for the structure morphisms of the flag
schemes of the sections over the affine opens `U` of `X`. -/
theorem flagBundleToBase_iff (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] :
    P (flagBundleToBase E q) ↔
      ∀ U : X.affineOpens, P (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom := by
  refine ⟨fun h U ↦ ?_, fun h ↦ ?_⟩
  · have := U.property.isOpenImmersion_fromSpec
    exact IsZariskiLocalAtTarget.of_isPullback (isPullback_flagBundleι_fromSpec E q U).flip h
  -- `flagBundleToBase` is the structure morphism of the glued scheme, whose piece over `U` maps
  -- to `U` by the structure morphism of the flag scheme of `Γ(E, U)` followed by
  -- `Spec Γ(X, U) ≅ U`
  exact (flagBundleGluingData E q).toBase_mem P fun U ↦
    (P.cancel_right_of_respectsIso _ U.property.isoSpec.inv).mpr (h U)

variable {E q} in
/-- A square with the structure morphism of the flag bundle on the left is Cartesian if and only
if the corresponding square for the flag scheme of sections over every affine open is Cartesian.
In particular, this tests whether a flag bundle represents the pullback of a morphism `p` along
a family `f`. -/
theorem isPullback_flagBundleToBase_iff {Y Z : Scheme.{u}} {g : flagBundle E q ⟶ Y}
    {p : Y ⟶ Z} {f : X ⟶ Z} :
    IsPullback g (flagBundleToBase E q) p f ↔
      ∀ U : X.affineOpens, IsPullback (flagBundleι E q U ≫ g)
        (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom p (U.property.fromSpec ≫ f) := by
  constructor
  · exact fun H U ↦ (isPullback_flagBundleι_fromSpec E q U).flip.paste_horiz H
  intro H
  let 𝒰 := AffineOpenCover.ofIsOpenCover _ (iSup_affineOpens_eq_top X) fun U ↦ U.property
  refine IsPullback.flip (Scheme.isPullback_of_openCover _ _ _ _ 𝒰.openCover fun U ↦ ?_)
  have hc := (isPullback_flagBundleι_fromSpec E q U).flip
  -- The cover uses the chosen pullback of the structure map along `Spec Γ(X, U) ⟶ X`.
  -- Identify it with the flag scheme of the sections using both projections.
  dsimp only [Scheme.Cover.pullbackHom, Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover,
    PreZeroHypercover.pullback₁_f, 𝒰, AffineOpenCover.openCover_f,
    AffineOpenCover.ofIsOpenCover_f]
  exact (H U).flip.of_iso hc.isoPullback (.refl _) (.refl _) (.refl _)
    ((Category.comp_id _).trans hc.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans (hc.isoPullback_hom_fst_assoc _).symm)
    (Category.id_comp _).symm (by simp)

/-- **The flag bundle of the empty list is the base.** For the empty list of ranks,
`flagBundle E q ⟶ X` is an isomorphism. -/
instance isIso_flagBundleToBase_empty (q : Fin 0 → ℕ) : IsIso (flagBundleToBase E q) :=
  (flagBundleToBase_iff E q (MorphismProperty.isomorphisms _)).mpr fun _ ↦
    (MorphismProperty.isomorphisms.iff _).mpr inferInstance

/-! ### Projections to the relative Grassmannians -/

-- On the flag schemes of the sections, the projections to the parts of the relative Grassmannian
-- of the `i`th step are compatible with the comparison morphisms.
private lemma flagBundleChartMap_flagSchemeπ_grassmannianι (i : Fin n) {U V : X.affineOpens}
    (h : V.val ≤ U.val) :
    flagBundleChartMap E q h ≫ flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i ≫ E.grassmannianι (q i) U =
      flagSchemeπ Γ(X, V.val) Γ(E, V.val) q i ≫ E.grassmannianι (q i) V := by
  rw [flagBundleChartMap_flagSchemeπ_assoc, grassmannianChartMap_grassmannianι]

/-- The projection of the flag bundle to the relative Grassmannian of its `i`th step. Over an
affine open `U` it is the projection of the flag scheme of `Γ(E, U)` to the Grassmannian of
`Γ(E, U)` of quotients of rank `q i` (`AlgebraicGeometry.Scheme.Modules.flagBundleι_flagBundleπ`).
-/
noncomputable def flagBundleπ (i : Fin n) : flagBundle E q ⟶ E.grassmannian (q i) :=
  (flagBundleOpenCover E q).glueMorphismsOfLocallyDirected
    (fun U : X.affineOpens ↦ flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i ≫ E.grassmannianι (q i) U)
    fun h ↦ flagBundleChartMap_flagSchemeπ_grassmannianι E q i (leOfHom h)

/-- Over an affine open `U`, the projection to the relative Grassmannian of the `i`th step is the
projection of the flag scheme of `Γ(E, U)` to the Grassmannian of `Γ(E, U)`. -/
@[reassoc (attr := simp)]
theorem flagBundleι_flagBundleπ (U : X.affineOpens) (i : Fin n) :
    flagBundleι E q U ≫ flagBundleπ E q i =
      flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i ≫ E.grassmannianι (q i) U :=
  flagBundleι_glueMorphismsOfLocallyDirected E q _
    (flagBundleChartMap_flagSchemeπ_grassmannianι E q i) U

/-- The projections to the relative Grassmannians lie over `X`. -/
@[reassoc (attr := simp)]
theorem flagBundleπ_toBase (i : Fin n) :
    flagBundleπ E q i ≫ E.grassmannianToBase (q i) = flagBundleToBase E q :=
  flagBundle_hom_ext fun U ↦ by
    rw [flagBundleι_flagBundleπ_assoc, grassmannianι_toBase, flagSchemeπ_toSpec_assoc,
      flagBundleι_toBase]

variable {E q} in
/-- The `i`th step of a morphism `F` to the flag bundle over `g` is a morphism to the relative
Grassmannian over `g`. -/
theorem comp_flagBundleπ_toBase {T : Scheme.{u}} {g : T ⟶ X} {F : T ⟶ E.flagBundle q}
    (hF : F ≫ E.flagBundleToBase q = g) (i : Fin n) :
    (F ≫ E.flagBundleπ q i) ≫ E.grassmannianToBase (q i) = g := by
  rw [Category.assoc, flagBundleπ_toBase, hF]

/-- **The projection over an affine open.** For an affine open `U` of `X`, the part of the flag
bundle over the part of the relative Grassmannian of the `i`th step over `U` is the flag scheme of
`Γ(E, U)`, mapping to the Grassmannian of `Γ(E, U)` by `flagSchemeπ`. -/
theorem isPullback_flagBundleπ (U : X.affineOpens) (i : Fin n) :
    IsPullback (flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i) (flagBundleι E q U)
      (E.grassmannianι (q i) U) (flagBundleπ E q i) := by
  have H := isPullback_flagBundleι E q U
  rw [← flagSchemeπ_toSpec_assoc Γ(X, U.val) Γ(E, U.val) q i, ← flagBundleπ_toBase E q i] at H
  exact IsPullback.of_right H (flagBundleι_flagBundleπ E q U i).symm
    (isPullback_grassmannianι E (q i) U)

/-- **The flag bundle of a single rank is the relative Grassmannian.** For a list of one quotient
rank, the projection to the relative Grassmannian of its step is an isomorphism. -/
instance isIso_flagBundleπ_singleton (q : Fin 1 → ℕ) : IsIso (flagBundleπ E q 0) :=
  (MorphismProperty.isomorphisms.iff _).mp <|
    -- the members of `grassmannianOpenCover` are included by `grassmannianι`, by the definition of
    -- `grassmannianOpenCover`
    (E.grassmannianOpenCover (q 0)).of_forall_isPullback (MorphismProperty.isomorphisms _)
      fun U ↦ ⟨_, _, _, (isPullback_flagBundleπ E q U 0).flip,
        (MorphismProperty.isomorphisms.iff _).mpr (isIso_flagSchemeπ_singleton _ _ q)⟩

/-- For a list whose length `n` is equal to one, the projection to its only step is an
isomorphism. Use this when `n` is not literally `1`. -/
theorem isIso_flagBundleπ_of_eq_one (h : n = 1) (i : Fin n) : IsIso (flagBundleπ E q i) := by
  subst h
  obtain rfl := Fin.eq_zero i
  infer_instance

/-- **One-step flags are points of a Grassmannian.** The isomorphism over `X` from the flag bundle
of a list of length one to the relative Grassmannian of its only rank `d`. Both the length and the
rank are given by equations, since they may be known only by a computation. -/
noncomputable def flagBundleIsoGrassmannian (h : n = 1) (i : Fin n) {d : ℕ} (hd : q i = d) :
    Over.mk (flagBundleToBase E q) ≅ Over.mk (E.grassmannianToBase d) :=
  have := isIso_flagBundleπ_of_eq_one E q h i
  Over.isoMk (asIso (flagBundleπ E q i) ≪≫ eqToIso (congrArg E.grassmannian hd))
    (by subst hd; simp)

variable {d : ℕ}

/-- The isomorphism of a one-step flag bundle with the Grassmannian is the projection to its
step. -/
theorem flagBundleIsoGrassmannian_hom_left (h : n = 1) (i : Fin n) (hd : q i = d) :
    (flagBundleIsoGrassmannian E q h i hd).hom.left =
      flagBundleπ E q i ≫ eqToHom (congrArg E.grassmannian hd) := by
  simp [flagBundleIsoGrassmannian]

/-- The step of the flag given by a point of the Grassmannian is that point. -/
@[reassoc (attr := simp)]
theorem flagBundleIsoGrassmannian_inv_left_flagBundleπ (h : n = 1) (i : Fin n) (hd : q i = d) :
    (flagBundleIsoGrassmannian E q h i hd).inv.left ≫ flagBundleπ E q i =
      eqToHom (congrArg E.grassmannian hd.symm) := by
  rw [← cancel_mono (eqToHom (congrArg E.grassmannian hd)), Category.assoc,
    ← flagBundleIsoGrassmannian_hom_left E q h i hd, Over.inv_left_hom_left, eqToHom_trans,
    eqToHom_refl]

/-- The isomorphism of a one-step flag bundle with the Grassmannian lies over `X`. -/
@[reassoc (attr := simp)]
theorem flagBundleIsoGrassmannian_hom_left_toBase (h : n = 1) (i : Fin n) (hd : q i = d) :
    (flagBundleIsoGrassmannian E q h i hd).hom.left ≫ E.grassmannianToBase d =
      flagBundleToBase E q :=
  Over.w (flagBundleIsoGrassmannian E q h i hd).hom

/-- The inverse isomorphism lies over `X`. -/
@[reassoc (attr := simp)]
theorem flagBundleIsoGrassmannian_inv_left_toBase (h : n = 1) (i : Fin n) (hd : q i = d) :
    (flagBundleIsoGrassmannian E q h i hd).inv.left ≫ flagBundleToBase E q =
      E.grassmannianToBase d :=
  Over.w (flagBundleIsoGrassmannian E q h i hd).inv

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

/-- For a morphism `f : Y ⟶ X`, two maps out of the flag bundle over `Y` agree
if they agree on the charts over affine opens `V` contained in the preimage of some affine
open `U` of `X`. -/
theorem flagBundle_hom_ext_of_affinePairs {X Y : Scheme.{u}} (f : Y ⟶ X)
    {n : ℕ} {q : Fin n → ℕ} {F : Y.Modules} [F.IsQuasicoherent]
    {Z : Scheme.{u}} {a b : F.flagBundle q ⟶ Z}
    (h : ∀ (V : Y.affineOpens) (U : X.affineOpens), V.val ≤ f ⁻¹ᵁ U.val →
      F.flagBundleι q V ≫ a = F.flagBundleι q V ≫ b) : a = b :=
  (Modules.flagBundleGluingData F q).hom_ext_of_affinePairs f h

end AlgebraicGeometry.Scheme.Hom
