/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.RingTheory.Grassmannian.RestrictScalars

import TauCeti.AlgebraicGeometry.Gluing.Relative
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski

/-!
# The Grassmannian of a quasi-coherent sheaf over an arbitrary base

Let `E` be a quasi-coherent `𝒪_X`-module on a scheme `X` and `k` a natural number. This file glues
the Grassmannian schemes `G(k, Γ(E, U))` over `Spec Γ(X, U)`, for `U` ranging over the affine opens
of `X`, into the **relative Grassmannian** `AlgebraicGeometry.Scheme.Modules.grassmannian E k`, a
scheme over `X` whose part over each affine open `U` is `G(k, Γ(E, U))`
(`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianι_fromSpec`).

The gluing uses all affine opens of `X` at once, so no choice of cover or of trivialisations
enters the construction. For affine opens `V ≤ U`, restriction of sections exhibits `Γ(E, V)` as
the base change of `Γ(E, U)` along `Γ(X, U) → Γ(X, V)`
(`AlgebraicGeometry.Scheme.Modules.isBaseChange_sectionsRestrictionLinearMap`), so the
Grassmannian of `Γ(E, V)` is the fibre product `Spec Γ(X, V) ×_{Spec Γ(X, U)} G(k, Γ(E, U))`
(`IsBaseChange.isPullback_grassmannianSchemeHom`). These comparison morphisms
`AlgebraicGeometry.Scheme.Modules.grassmannianChartMap` compose, so they form a relative gluing
datum over the directed cover of `X` by its affine opens
(`AlgebraicGeometry.Scheme.Cover.RelativeGluingData`), whose glued scheme is the relative
Grassmannian.

The construction applies to every quasi-coherent `E`. For a finite locally free `E` each `Γ(E, U)`
is finite projective; the universal quotient over the glued scheme and its universal property
over arbitrary `X`-schemes are not treated here.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.grassmannianChartMap E k h`: for affine opens `V ≤ U`, the
  morphism `G(k, Γ(E, V)) ⟶ G(k, Γ(E, U))` over the restriction `Spec Γ(X, V) ⟶ Spec Γ(X, U)`.
* `AlgebraicGeometry.Scheme.Modules.grassmannian E k`: the relative Grassmannian.
* `AlgebraicGeometry.Scheme.Modules.grassmannianToBase E k`: its structure morphism to `X`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianOver X E k`: for `X` over a scheme `S`, the
  relative Grassmannian as a scheme over `S`, with projection
  `AlgebraicGeometry.Scheme.Modules.grassmannianOverToBase X E k` to `X`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianι E k U`: the inclusion of `G(k, Γ(E, U))` as the
  part over the affine open `U`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianOpenCover E k`: its open cover by the
  `G(k, Γ(E, U))`, locally directed along `grassmannianChartMap`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianCocone E k` and
  `AlgebraicGeometry.Scheme.Modules.isColimitGrassmannianCocone E k`: the relative Grassmannian as
  the colimit of the `G(k, Γ(E, U))`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianChartMap`: for affine opens `V ≤ U`,
  `G(k, Γ(E, V))` is the part of `G(k, Γ(E, U))` over `V`; in particular `grassmannianChartMap`
  is an open immersion.
* `AlgebraicGeometry.Scheme.Modules.exists_toSchemeHom_comp_grassmannianChartMap_eq`: the
  description of `grassmannianChartMap` on points, by kernels of quotients.
* `AlgebraicGeometry.Scheme.Modules.grassmannianChartMap_comp`: the comparison morphisms compose.
* `AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianι_fromSpec`: over an affine open `U`,
  the relative Grassmannian is `G(k, Γ(E, U))` over `Spec Γ(X, U)`.
* `AlgebraicGeometry.Scheme.Modules.exists_toSchemeHom_grassmannianι_eq`: a morphism to the
  relative Grassmannian, restricted to an affine scheme over an affine open `U`, classifies a point
  of the Grassmannian of `Γ(E, U)`.
* `AlgebraicGeometry.Scheme.Modules.opensRange_grassmannianι`: the part over an affine open `U` is
  the inverse image of `U`.
* `AlgebraicGeometry.Scheme.Modules.iSup_opensRange_grassmannianι_eq_top`: the parts over the
  affine opens cover the relative Grassmannian.
* `AlgebraicGeometry.Scheme.Hom.grassmannian_hom_ext_of_affinePairs`: for `f : Y ⟶ X`, it
  suffices to test equality on the parts over affine opens of `Y` mapping into affine opens of `X`.
  `AlgebraicGeometry.Scheme.Hom.grassmannian_hom_ext_of_affineTriples` is the analogue for two
  composable morphisms.
* `AlgebraicGeometry.Scheme.Modules.grassmannian_hom_ext`: morphisms out of the relative
  Grassmannian are determined by their restrictions to the parts over the affine opens.
* `AlgebraicGeometry.Scheme.Modules.isIso_grassmannianι_top`: over an affine scheme `X`, the part
  over `⊤` is the whole relative Grassmannian.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* [The Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH), for relative
  gluing.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct Module.Grassmannian

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules)

variable [E.IsQuasicoherent] (k : ℕ)

/-- The Grassmannian `G(k, Γ(E, U))` of the sections of `E` over an affine open `U`, a scheme over
`Spec Γ(X, U)`. -/
noncomputable abbrev grassmannianChart (U : X.affineOpens) : Scheme.{u} :=
  Module.Grassmannian.scheme Γ(X, U.val) Γ(E, U.val) k

variable {E} in
-- For affine opens `V ≤ U`, restriction of sections is a base change along restriction of
-- functions.
private lemma isBaseChange_restriction {U V : X.affineOpens} (h : V.val ≤ U.val) :
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    IsBaseChange Γ(X, V.val) (E.sectionsRestrictionLinearMap h fun _ ↦ rfl) :=
  letI := restrictionAlgebra h
  letI := restrictionModule E h
  haveI := isScalarTower_restriction E h
  E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h _

/-- For affine opens `V ≤ U`, the morphism `G(k, Γ(E, V)) ⟶ G(k, Γ(E, U))` over the restriction
`Spec Γ(X, V) ⟶ Spec Γ(X, U)`: `Γ(E, V)` is the base change of `Γ(E, U)` along restriction of
functions, and this is `IsBaseChange.grassmannianSchemeHom` for that base change. It identifies
`G(k, Γ(E, V))` with the part of `G(k, Γ(E, U))` over `V`
(`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianChartMap`). -/
noncomputable def grassmannianChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    grassmannianChart E k V ⟶ grassmannianChart E k U :=
  letI := restrictionAlgebra h
  letI := restrictionModule E h
  haveI := isScalarTower_restriction E h
  (isBaseChange_restriction h).grassmannianSchemeHom k

/-- `grassmannianChartMap` is `IsBaseChange.grassmannianSchemeHom` for the base change of sections
along restriction of functions
(`AlgebraicGeometry.Scheme.Modules.isBaseChange_sectionsRestrictionLinearMap`), so
`IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom` computes it on points. -/
theorem grassmannianChartMap_eq {U V : X.affineOpens} (h : V.val ≤ U.val) :
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    grassmannianChartMap E k h =
      (E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).grassmannianSchemeHom k :=
  (rfl)

variable {E k} in
/-- Let `V ≤ U` be affine opens. A quotient `N` of `T ⊗ Γ(E, V)` gives a quotient `N'` of
`T ⊗ Γ(E, U)`, whose kernel is the preimage of the kernel of `N`, and `grassmannianChartMap` sends
the point of `G(k, Γ(E, V))` defined by `N` to the point of `G(k, Γ(E, U))` defined by `N'`. -/
theorem exists_toSchemeHom_comp_grassmannianChartMap_eq {U V : X.affineOpens} (h : V.val ≤ U.val)
    (T : CommAlgCat.{u} Γ(X, V.val)) (N : G(k, T ⊗[Γ(X, V.val)] Γ(E, V.val); T)) :
    letI := ((CommAlgCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom).obj T).algebra
    ∃ N' : G(k, T ⊗[Γ(X, U.val)] Γ(E, U.val); T),
      (∀ z, z ∈ N'.toSubmodule ↔
        LinearMap.restrictScalarsTensorMap (σ := (X.presheaf.map (homOfLE h).op).hom)
          (E.val.restrictₛₗ (homOfLE h).op) T z ∈ N.toSubmodule) ∧
      Module.Grassmannian.toSchemeHom N ≫ grassmannianChartMap E k h =
        Module.Grassmannian.toSchemeHom N' := by
  let := Scheme.restrictionAlgebra h
  let := E.restrictionModule h
  have := E.isScalarTower_restriction h
  let := ((CommAlgCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom).obj T).algebra
  have : IsScalarTower Γ(X, U.val) Γ(X, V.val) T := .of_algebraMap_eq' rfl
  have hf := E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h fun _ ↦ rfl
  have hs : (E.sectionsRestrictionLinearMap h fun _ ↦ rfl).toSemilinearMapOfCompHom
      (fun a m ↦ (algebraMap_smul Γ(X, V.val) a m).symm) =
        E.val.restrictₛₗ (homOfLE h).op :=
    LinearMap.ext fun s ↦ (congrFun (LinearMap.coe_toSemilinearMapOfCompHom _ _) s).trans <|
      (sectionsRestrictionLinearMap_apply ..).trans <|
        (E.val.presheaf_map_apply_coe (homOfLE h).op s).trans
          (E.val.restrictₛₗ_apply (homOfLE h).op s).symm
  refine ⟨(hf.grassmannianFunctorIso k).inv.app T N,
    fun _ ↦ hs ▸ hf.mem_grassmannianFunctorIso_inv_iff, ?_⟩
  rw [grassmannianChartMap_eq]
  exact (IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom hf N).trans
    (congrArg _ (hf.grassmannianFunctorIso_inv_app_apply N).symm)

/-- `grassmannianChartMap` lies over the restriction `Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
@[reassoc (attr := simp)]
theorem grassmannianChartMap_toSpec {U V : X.affineOpens} (h : V.val ≤ U.val) :
    grassmannianChartMap E k h ≫ Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k =
      Module.Grassmannian.toSpec Γ(X, V.val) Γ(E, V.val) k ≫
        Spec.map (X.presheaf.map (homOfLE h).op) := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  rw [grassmannianChartMap_eq, IsBaseChange.grassmannianSchemeHom_toSpec,
    algebraMap_restrictionAlgebra, CommRingCat.ofHom_hom]

/-- **The Grassmannian over a smaller affine open.** For affine opens `V ≤ U`, the Grassmannian
`G(k, Γ(E, V))` is the fibre product `Spec Γ(X, V) ×_{Spec Γ(X, U)} G(k, Γ(E, U))`, with
projections `grassmannianChartMap` and the structure morphism. -/
theorem isPullback_grassmannianChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    IsPullback (grassmannianChartMap E k h) (Module.Grassmannian.toSpec Γ(X, V.val) Γ(E, V.val) k)
      (Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k)
      (Spec.map (X.presheaf.map (homOfLE h).op)) := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  have hres : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.val) Γ(X, V.val))) =
      Spec.map (X.presheaf.map (homOfLE h).op) := by
    rw [algebraMap_restrictionAlgebra, CommRingCat.ofHom_hom]
  rw [grassmannianChartMap_eq, ← hres]
  exact IsBaseChange.isPullback_grassmannianSchemeHom _ k

/-- For affine opens `V ≤ U`, the comparison morphism `G(k, Γ(E, V)) ⟶ G(k, Γ(E, U))` is an open
immersion, as the base change of the open immersion `Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
instance isOpenImmersion_grassmannianChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    IsOpenImmersion (grassmannianChartMap E k h) :=
  haveI := U.property.isOpenImmersion_SpecMap_presheaf_map V.property (homOfLE h).op
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_grassmannianChartMap E k h).flip inferInstance

/-- **The comparison morphisms compose.** For affine opens `W ≤ V ≤ U`, the morphisms
`G(k, Γ(E, W)) ⟶ G(k, Γ(E, V)) ⟶ G(k, Γ(E, U))` compose to the morphism for `W ≤ U`. -/
@[reassoc (attr := simp)]
theorem grassmannianChartMap_comp {U V W : X.affineOpens} (hWV : W.val ≤ V.val)
    (hVU : V.val ≤ U.val) :
    grassmannianChartMap E k hWV ≫ grassmannianChartMap E k hVU =
      grassmannianChartMap E k (hWV.trans hVU) := by
  let _ := restrictionAlgebra hVU
  let _ := restrictionAlgebra hWV
  let _ := restrictionAlgebra (hWV.trans hVU)
  let _ := restrictionModule E hVU
  let _ := restrictionModule E hWV
  let _ := restrictionModule E (hWV.trans hVU)
  have _ := isScalarTower_restriction E hVU
  have _ := isScalarTower_restriction E hWV
  have _ := isScalarTower_restriction E (hWV.trans hVU)
  -- restriction of functions from `U` to `W` factors through `V`
  have hres (r : Γ(X, U.val)) :
      X.presheaf.map (homOfLE hWV).op (X.presheaf.map (homOfLE hVU).op r) =
        X.presheaf.map (homOfLE (hWV.trans hVU)).op r := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have _ : IsScalarTower Γ(X, U.val) Γ(X, V.val) Γ(X, W.val) := .of_algebraMap_eq fun r ↦ by
    rw [algebraMap_restrictionAlgebra hVU, algebraMap_restrictionAlgebra hWV,
      algebraMap_restrictionAlgebra (hWV.trans hVU), hres]
  have _ : IsScalarTower Γ(X, U.val) Γ(X, V.val) Γ(E, W.val) := .of_algebraMap_smul fun r m ↦ by
    rw [smul_restrictionModule E hWV, smul_restrictionModule E (hWV.trans hVU),
      algebraMap_restrictionAlgebra hVU, hres]
  have hf := isBaseChange_restriction (E := E) hVU
  have hg := isBaseChange_restriction (E := E) hWV
  rw [grassmannianChartMap_eq, grassmannianChartMap_eq, grassmannianChartMap_eq,
    IsBaseChange.grassmannianSchemeHom_comp hf hg]
  refine IsBaseChange.grassmannianSchemeHom_congr _ k _ (LinearMap.ext fun s ↦ ?_)
  simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
    sectionsRestrictionLinearMap_apply]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- For an affine open `U`, the comparison morphism of `G(k, Γ(E, U))` with itself is the
identity. -/
@[simp]
theorem grassmannianChartMap_self (U : X.affineOpens) :
    grassmannianChartMap E k (le_refl U.val) = 𝟙 _ := by
  -- the morphism is an idempotent isomorphism, as the base change of the identity
  have : IsIso (Spec.map (X.presheaf.map (homOfLE (le_refl U.val)).op)) := by
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id]
    infer_instance
  have := (isPullback_grassmannianChartMap E k (le_refl U.val)).isIso_fst_of_isIso
  rw [← cancel_mono (grassmannianChartMap E k (le_refl U.val)), grassmannianChartMap_comp,
    Category.id_comp]

/-- The Grassmannians `G(k, Γ(E, U))` of the sections of `E` over the affine opens `U` of `X`, as
a functor on the directed cover of `X` by its affine opens. -/
noncomputable def grassmannianFunctor : X.directedAffineCover.I₀ ⥤ Scheme.{u} where
  obj U := grassmannianChart E k U
  map h := grassmannianChartMap E k (leOfHom h)
  map_id U := grassmannianChartMap_self E k U
  map_comp h h' := (grassmannianChartMap_comp E k (leOfHom h) (leOfHom h')).symm

/-- The value of `grassmannianFunctor` at an affine open `U` is `G(k, Γ(E, U))`. -/
theorem grassmannianFunctor_obj (U : X.directedAffineCover.I₀) :
    (grassmannianFunctor E k).obj U = grassmannianChart E k U :=
  (rfl)

/-- The value of `grassmannianFunctor` on `V ≤ U` is `grassmannianChartMap`, up to the
identification `grassmannianFunctor_obj` of its values. -/
theorem grassmannianFunctor_map {U V : X.directedAffineCover.I₀} (h : U ⟶ V) :
    (grassmannianFunctor E k).map h = eqToHom (grassmannianFunctor_obj E k U) ≫
      grassmannianChartMap E k (leOfHom h) ≫ eqToHom (grassmannianFunctor_obj E k V).symm := by
  -- by definition `grassmannianFunctor` sends `h` to `grassmannianChartMap`, and the two
  -- `eqToHom` are identities because `grassmannianFunctor_obj` holds by definition
  change grassmannianChartMap E k (leOfHom h) = 𝟙 _ ≫ grassmannianChartMap E k (leOfHom h) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

-- The naturality square of the structure morphisms `G(k, Γ(E, U)) ⟶ U`.
private lemma grassmannianChartMap_toSpec_isoSpec_inv {U V : X.affineOpens} (h : V.val ≤ U.val) :
    grassmannianChartMap E k h ≫ Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k ≫
        U.property.isoSpec.inv =
      (Module.Grassmannian.toSpec Γ(X, V.val) Γ(E, V.val) k ≫ V.property.isoSpec.inv) ≫
        X.homOfLE h := by
  rw [grassmannianChartMap_toSpec_assoc,
    IsAffineOpen.SpecMap_presheaf_map_comp_isoSpec_inv U.property V.property h, Category.assoc]

-- The relative gluing datum of the Grassmannian: the Grassmannians `G(k, Γ(E, U))` over the
-- affine opens `U ≅ Spec Γ(X, U)` of `X`, with the comparison morphisms for `V ≤ U`, which identify
-- `G(k, Γ(E, V))` with the part of `G(k, Γ(E, U))` over `V`.
private noncomputable def grassmannianGluingData : X.directedAffineCover.RelativeGluingData where
  functor := grassmannianFunctor E k
  natTrans :=
    { app (U : X.affineOpens) :=
        Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k ≫ U.property.isoSpec.inv
      naturality _ _ h := grassmannianChartMap_toSpec_isoSpec_inv E k (leOfHom h) }
  equifibered V U h :=
    (isPullback_grassmannianChartMap E k (leOfHom h)).paste_vert
      (IsAffineOpen.isPullback_SpecMap_presheaf_map_isoSpec_inv U.property V.property (leOfHom h))

/-- The **relative Grassmannian** of a quasi-coherent `𝒪_X`-module `E`: the scheme over `X` glued
from the Grassmannians `G(k, Γ(E, U))` over the affine opens `U ≅ Spec Γ(X, U)` of `X`. Its part
over an affine open `U` is `G(k, Γ(E, U))`
(`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianι_fromSpec`). -/
noncomputable def grassmannian : Scheme.{u} :=
  (grassmannianGluingData E k).glued

/-- The structure morphism of the relative Grassmannian to `X`. -/
noncomputable def grassmannianToBase : grassmannian E k ⟶ X :=
  (grassmannianGluingData E k).toBase

section Over

variable {S : Scheme.{u}} (X : Over S) (E : X.left.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- The relative Grassmannian `G(k, E)` of a quasi-coherent module `E` on a scheme `X` over `S`, as
a scheme over `S`. -/
noncomputable abbrev grassmannianOver : Over S :=
  Over.mk (grassmannianToBase E k ≫ X.hom)

/-- The projection of the relative Grassmannian `G(k, E)` to `X`, as a morphism over `S`. -/
noncomputable abbrev grassmannianOverToBase : grassmannianOver X E k ⟶ X :=
  Over.homMk (grassmannianToBase E k)

end Over

/-- The inclusion of the Grassmannian `G(k, Γ(E, U))` of the sections over an affine open `U` into
the relative Grassmannian, as the part over `U`. -/
noncomputable def grassmannianι (U : X.affineOpens) :
    grassmannianChart E k U ⟶ grassmannian E k :=
  colimit.ι (grassmannianGluingData E k).functor U

/-- On the part over an affine open `U`, the structure morphism of the relative Grassmannian is the
structure morphism of `G(k, Γ(E, U))` followed by `Spec Γ(X, U) ≅ U ⟶ X`. -/
@[reassoc (attr := simp)]
theorem grassmannianι_toBase (U : X.affineOpens) :
    grassmannianι E k U ≫ grassmannianToBase E k =
      Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k ≫ U.property.fromSpec := by
  exact ((grassmannianGluingData E k).ι_toBase U).trans (Category.assoc _ _ _)

/-- The point of the relative Grassmannian defined by a quotient `N` of `T ⊗ Γ(E, U)` lies over the
point `Spec T ⟶ Spec Γ(X, U) ⟶ X` of `X`. -/
theorem toSchemeHom_comp_grassmannianι_toBase (U : X.affineOpens) {T : Type u} [CommRing T]
    [Algebra Γ(X, U.val) T] (N : G(k, T ⊗[Γ(X, U.val)] Γ(E, U.val); T)) :
    (Module.Grassmannian.toSchemeHom N ≫ grassmannianι E k U) ≫ grassmannianToBase E k =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.val) T)) ≫ U.property.fromSpec := by
  rw [Category.assoc, grassmannianι_toBase, Module.Grassmannian.toSchemeHom_toSpec_assoc]

/-- For affine opens `V ≤ U`, the inclusion of the part over `V` factors through the inclusion of
the part over `U`. -/
@[reassoc (attr := simp)]
theorem grassmannianChartMap_grassmannianι {U V : X.affineOpens} (h : V.val ≤ U.val) :
    grassmannianChartMap E k h ≫ grassmannianι E k U = grassmannianι E k V :=
  colimit.w (grassmannianGluingData E k).functor (homOfLE h)

/-- The relative Grassmannian as the colimit of the Grassmannians `G(k, Γ(E, U))` over the affine
opens `U` of `X`: the colimit cocone of `grassmannianFunctor`, with vertex `grassmannian E k`
(`AlgebraicGeometry.Scheme.Modules.grassmannianCocone_pt`) and legs `grassmannianι E k U`
(`AlgebraicGeometry.Scheme.Modules.grassmannianCocone_ι_app`). -/
noncomputable def grassmannianCocone : Cocone (grassmannianFunctor E k) :=
  colimit.cocone (grassmannianGluingData E k).functor

/-- `grassmannianCocone` is a colimit cocone: morphisms out of the relative Grassmannian are
determined by, and can be assembled from, compatible morphisms out of the `G(k, Γ(E, U))`. -/
noncomputable def isColimitGrassmannianCocone : IsColimit (grassmannianCocone E k) :=
  colimit.isColimit (grassmannianGluingData E k).functor

/-- The vertex of `grassmannianCocone` is the relative Grassmannian. -/
theorem grassmannianCocone_pt : (grassmannianCocone E k).pt = grassmannian E k :=
  (rfl)

/-- The legs of `grassmannianCocone` are the inclusions `grassmannianι`, up to the
identifications `grassmannianFunctor_obj` and `grassmannianCocone_pt`. -/
theorem grassmannianCocone_ι_app (U : X.directedAffineCover.I₀) :
    (grassmannianCocone E k).ι.app U = eqToHom (grassmannianFunctor_obj E k U) ≫
      grassmannianι E k U ≫ eqToHom (grassmannianCocone_pt E k).symm := by
  -- by definition the legs of the colimit cocone are the inclusions `grassmannianι`, and the two
  -- `eqToHom` are identities because both identifications hold by definition
  change grassmannianι E k U = 𝟙 _ ≫ grassmannianι E k U ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

variable {E k} in
/-- Two morphisms out of the relative Grassmannian agree as soon as they agree on the parts over
all affine opens. -/
theorem grassmannian_hom_ext {Y : Scheme.{u}} {f g : grassmannian E k ⟶ Y}
    (h : ∀ U : X.affineOpens, grassmannianι E k U ≫ f = grassmannianι E k U ≫ g) :
    f = g := by
  have := (isColimitGrassmannianCocone E k).hom_ext
    (f := eqToHom (grassmannianCocone_pt E k) ≫ f)
    (f' := eqToHom (grassmannianCocone_pt E k) ≫ g)
    fun U ↦ by simp [grassmannianCocone_ι_app, h U]
  rwa [cancel_epi] at this

/-- **The relative Grassmannian over an affine open.** For an affine open `U` of `X`, the part of
the relative Grassmannian over `U` is `G(k, Γ(E, U))`: the square formed by the inclusion of
`U ≅ Spec Γ(X, U)` and the structure morphisms is a pullback square. -/
theorem isPullback_grassmannianι (U : X.affineOpens) :
    IsPullback (Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k ≫ U.property.isoSpec.inv)
      (grassmannianι E k U) U.val.ι (grassmannianToBase E k) :=
  (grassmannianGluingData E k).isPullback_natTrans_ι_toBase U

/-- The inclusion `grassmannianι E k U` of the part of the relative Grassmannian over an affine
open `U` is an open immersion, as the base change of the open immersion `U ⟶ X`. -/
instance isOpenImmersion_grassmannianι (U : X.affineOpens) :
    IsOpenImmersion (grassmannianι E k U) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_grassmannianι E k U)
    inferInstance

/-- The part of the relative Grassmannian over an affine open `U` is the inverse image of `U` under
the structure morphism. -/
theorem opensRange_grassmannianι (U : X.affineOpens) :
    (grassmannianι E k U).opensRange = grassmannianToBase E k ⁻¹ᵁ U.val := by
  rw [← U.val.opensRange_ι,
    Scheme.preimage_opensRange_of_isPullback (isPullback_grassmannianι E k U)]

/-- The parts of the relative Grassmannian over the affine opens cover it. -/
theorem iSup_opensRange_grassmannianι_eq_top :
    ⨆ U : X.affineOpens, (grassmannianι E k U).opensRange = ⊤ :=
  (grassmannianGluingData E k).cover.iSup_opensRange

/-- The open cover of the relative Grassmannian by the Grassmannians `G(k, Γ(E, U))` of the sections
over the affine opens `U` of `X`, with members `grassmannianChart E k U`
(`AlgebraicGeometry.Scheme.Modules.grassmannianOpenCover_X`), inclusions `grassmannianι E k U`
(`AlgebraicGeometry.Scheme.Modules.grassmannianOpenCover_f`), and transition maps
`grassmannianChartMap` (`AlgebraicGeometry.Scheme.Modules.grassmannianOpenCover_trans`). Data on
the relative Grassmannian, such as ideal sheaves, can be glued along it. -/
@[expose] noncomputable def grassmannianOpenCover : (grassmannian E k).OpenCover where
  I₀ := X.directedAffineCover.I₀
  X := grassmannianChart E k
  f := grassmannianι E k
  -- `I₀`, `X` and `f` are spelled out so that they compute for consumers; the covering property
  -- is that of Mathlib's cover of the glued scheme, read off the private gluing datum by a proof
  -- term, which is elaborated privately
  mem₀ := by exact (grassmannianGluingData E k).cover.mem₀

instance : Category (grassmannianOpenCover E k).I₀ :=
  inferInstanceAs (Category X.directedAffineCover.I₀)

instance : Quiver.IsThin (grassmannianOpenCover E k).I₀ :=
  inferInstanceAs (Quiver.IsThin X.directedAffineCover.I₀)

instance : Small.{u} (grassmannianOpenCover E k).I₀ :=
  inferInstanceAs (Small.{u} X.affineOpens)

noncomputable instance : (grassmannianOpenCover E k).LocallyDirected where
  trans h := grassmannianChartMap E k (leOfHom h)
  trans_id U := grassmannianChartMap_self E k U
  trans_comp h h' := (grassmannianChartMap_comp E k (leOfHom h) (leOfHom h')).symm
  w h := grassmannianChartMap_grassmannianι E k (leOfHom h)
  -- local directedness is that of Mathlib's cover of the glued scheme
  directed := by exact (grassmannianGluingData E k).cover.exists_lift_trans_eq
  property_trans h := isOpenImmersion_grassmannianChartMap E k (leOfHom h)

/-- The member of `grassmannianOpenCover` at an affine open `U` is `G(k, Γ(E, U))`. -/
theorem grassmannianOpenCover_X (U : X.affineOpens) :
    (grassmannianOpenCover E k).X U = grassmannianChart E k U :=
  (rfl)

/-- The inclusion of the member of `grassmannianOpenCover` at an affine open `U` is
`grassmannianι E k U`. -/
@[simp]
theorem grassmannianOpenCover_f (U : X.affineOpens) :
    (grassmannianOpenCover E k).f U = grassmannianι E k U :=
  (rfl)

/-- The transition map of `grassmannianOpenCover` for affine opens `V ≤ U` is
`grassmannianChartMap`. -/
@[simp]
theorem grassmannianOpenCover_trans {U V : X.affineOpens} (h : V ⟶ U) :
    (grassmannianOpenCover E k).trans h = grassmannianChartMap E k (leOfHom h) :=
  (rfl)

/-- **The relative Grassmannian over an affine open**, with base `Spec Γ(X, U)`: the square formed
by `Spec Γ(X, U) ⟶ X` and the structure morphisms is a pullback square. -/
theorem isPullback_grassmannianι_fromSpec (U : X.affineOpens) :
    IsPullback (Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k) (grassmannianι E k U)
      U.property.fromSpec (grassmannianToBase E k) :=
  (isPullback_grassmannianι E k U).of_iso (Iso.refl _) U.property.isoSpec (Iso.refl _) (Iso.refl _)
    (by simp) (by simp)
    (by rw [Iso.refl_hom, Category.comp_id]; exact (IsAffineOpen.isoSpec_hom_fromSpec _).symm)
    (by simp)

open Module.Grassmannian TensorProduct in
variable {E k} in
/-- **Points of the relative Grassmannian over an affine open.** Let `U` be an affine open of `X`
and `a : Spec A ⟶ T` a morphism lying over `Spec Γ(X, U)`. A morphism `c : T ⟶ G(k, E)` over
`g : T ⟶ X`, restricted along `a`, factors through the part over `U`, as the morphism classifying
a point of `G(k, A ⊗[Γ(X, U)] Γ(E, U); A)`. -/
theorem exists_toSchemeHom_grassmannianι_eq (U : X.affineOpens) {A : Type u} [CommRing A]
    [Algebra Γ(X, U.val) A] {T : Scheme.{u}} {g : T ⟶ X} (a : Spec (.of A) ⟶ T)
    (ha : a ≫ g = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.val) A)) ≫ U.property.fromSpec)
    (c : T ⟶ grassmannian E k) (hc : c ≫ grassmannianToBase E k = g) :
    ∃ N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A), toSchemeHom N ≫ grassmannianι E k U = a ≫ c := by
  have hpb := isPullback_grassmannianι_fromSpec E k U
  obtain ⟨N, hN⟩ := exists_toSchemeHom_eq (hpb.lift _ (a ≫ c)
    (by rw [Category.assoc, hc, ha])) (hpb.lift_fst _ _ _)
  exact ⟨N, by rw [hN, hpb.lift_snd]⟩

/-- Over an affine scheme `X`, the part of the relative Grassmannian over the affine open `⊤` is
all of it, because `Spec Γ(X, ⊤) ⟶ X` is an isomorphism. -/
instance isIso_grassmannianι_top [IsAffine X] :
    IsIso (grassmannianι E k ⟨⊤, isAffineOpen_top X⟩) := by
  have : IsIso (isAffineOpen_top X).fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  exact (isPullback_grassmannianι_fromSpec E k ⟨⊤, isAffineOpen_top X⟩).isIso_snd_of_isIso

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

/-- For a morphism `f : Y ⟶ X`, two maps out of the relative Grassmannian over `Y` agree
if they agree on the charts over affine opens `V` contained in the preimage of some affine
open `U` of `X`. -/
theorem grassmannian_hom_ext_of_affinePairs {X Y : Scheme.{u}} (f : Y ⟶ X)
    {F : Y.Modules} [F.IsQuasicoherent] {d : ℕ}
    {Z : Scheme.{u}} {a b : F.grassmannian d ⟶ Z}
    (h : ∀ (V : Y.affineOpens) (U : X.affineOpens), V.val ≤ f ⁻¹ᵁ U.val →
      F.grassmannianι d V ≫ a = F.grassmannianι d V ≫ b) : a = b :=
  (Modules.grassmannianGluingData F d).hom_ext_of_affinePairs f h

/-- For morphisms `h : T ⟶ Y` and `f : Y ⟶ X`, two maps out of the relative Grassmannian over `T`
agree if they agree on the charts over affine opens `V'` contained in the preimage of some affine
open `V` of `Y`, which is itself contained in the preimage of some affine open `U` of `X`. -/
theorem grassmannian_hom_ext_of_affineTriples {T X Y : Scheme.{u}} (h : T ⟶ Y) (f : Y ⟶ X)
    {F : T.Modules} [F.IsQuasicoherent] {d : ℕ} {Z : Scheme.{u}} {a b : F.grassmannian d ⟶ Z}
    (hab : ∀ (V' : T.affineOpens) (V : Y.affineOpens) (U : X.affineOpens),
      V'.val ≤ h ⁻¹ᵁ V.val → V.val ≤ f ⁻¹ᵁ U.val →
        F.grassmannianι d V' ≫ a = F.grassmannianι d V' ≫ b) : a = b :=
  (Modules.grassmannianGluingData F d).hom_ext_of_isOpenCover (h.isOpenCover_affineTriple f)
    fun p ↦ hab _ _ _ p.property.1 p.property.2

end AlgebraicGeometry.Scheme.Hom
