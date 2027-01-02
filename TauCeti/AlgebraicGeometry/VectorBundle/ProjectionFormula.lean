/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.CategoryTheory.Monoidal.Rigid.ProjectionFormula

/-!
# The projection formula for finite locally free sheaves

Let `f : X ⟶ Y` be a morphism of schemes and `E` a finite locally free sheaf on `Y`. The
projection formula identifies, naturally in the sheaf of modules `N` on `X`,

`E ⊗ f_* N ≅ f_* (f^* E ⊗ N)`.

No hypothesis on `f` is needed. It is the tensor identity
`CategoryTheory.Adjunction.tensorIdentityIso` for the adjunction between pullback and direct image
and the exact pairing of `E` with its dual, and its forward map is the canonical projection
morphism.

For the closed subscheme `ι : Z ⟶ X` cut out by an ideal sheaf, the case `N = 𝒪_Z` identifies
`E ⊗ ι_* 𝒪_Z`, the restriction of `E` to `Z` seen on `X`, with the direct image of the pullback
`ι^* E` (`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.tensorPushforwardUnitIso`). When `f`
induces isomorphisms on functions over every open of `Y`, the unit map identifies `𝒪_Y` with
`f_* 𝒪_X`, giving `E ≅ f_* (f^* E)`
(`AlgebraicGeometry.Scheme.Hom.pushforwardPullbackIsoOfIsIsoApp`). This isomorphism is the unit
`E ⟶ f_* f^* E` of the adjunction between pullback and direct image
(`AlgebraicGeometry.Scheme.Hom.pushforwardPullbackIsoOfIsIsoApp_hom`), which is therefore
invertible (`AlgebraicGeometry.Scheme.Hom.isIso_unit_app_of_isIso_app`).

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.1(d) (the projection formula for a locally
  free sheaf of finite rank).
* The canonical comparison follows
  [QPainleve's projection formula](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/VectorBundle/ProjectionFormula.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y)

open Scheme.Modules

/-- **The projection formula.** For a finite locally free sheaf `E` on `Y` and any morphism
`f : X ⟶ Y`, tensoring a direct image with `E` is the direct image of the tensor product with
`f^* E`: `E ⊗ f_* N ≅ f_* (f^* E ⊗ N)`, naturally in the sheaf of modules `N` on `X`. -/
def pushforwardTensorLeftIso :
    pushforward f ⋙ tensorLeft E.obj ≅
      tensorLeft ((pullback f).obj E).obj ⋙ pushforward f :=
  letI := exactPairingObjDual E
  (pullbackPushforwardAdjunction f).tensorIdentityIso E.obj (dual E).obj ≪≫
    eqToIso (congrArg (fun M ↦ tensorLeft M ⋙ pushforward f) (pullback_obj_obj f E).symm)

/-- The finite locally free projection isomorphism has the canonical projection morphism
as its forward component, after identifying the underlying pullback. -/
@[simp]
theorem pushforwardTensorLeftIso_hom_app (N : X.Modules) :
    (pushforwardTensorLeftIso f E).hom.app N =
      f.tensorPushforwardHom E.obj N ≫ eqToHom (congrArg (fun M ↦ (pushforward f).obj (M ⊗ N))
        (pullback_obj_obj f E).symm) := by
  let := exactPairingObjDual E
  let adj := pullbackPushforwardAdjunction f
  rw [pushforwardTensorLeftIso, Iso.trans_hom, NatTrans.comp_app,
    adj.tensorIdentityIso_hom_app, Scheme.Hom.tensorPushforwardHom_def, eqToIso.hom, eqToHom_app]

/-- The canonical projection morphism is invertible for a finite locally free first factor. -/
instance _root_.AlgebraicGeometry.Scheme.Hom.isIso_tensorPushforwardHom
    (N : X.Modules) : IsIso (f.tensorPushforwardHom E.obj N) := by
  let e := eqToHom (congrArg (fun M ↦ (pushforward f).obj (M ⊗ N))
    (pullback_obj_obj f E).symm)
  have : IsIso (f.tensorPushforwardHom E.obj N ≫ e) := by
    rw [← pushforwardTensorLeftIso_hom_app]
    infer_instance
  exact IsIso.of_isIso_comp_right _ e

/-- The projection formula for the direct image of the structure sheaf:
`E ⊗ f_* 𝒪_X ≅ f_* (f^* E)`. For a closed immersion `f` this identifies the restriction of `E` to
the closed subscheme, seen on `Y`, with the direct image of the pullback of `E`. -/
def tensorPushforwardUnitIso :
    E.obj ⊗ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) ≅
      (Scheme.Modules.pushforward f).obj ((pullback f).obj E).obj :=
  letI := exactPairingObjDual E
  (pullbackPushforwardAdjunction f).tensorUnitComparisonIso E.obj (dual E).obj ≪≫
    eqToIso (congrArg (pushforward f).obj (pullback_obj_obj f E).symm)

/-- The structure-sheaf projection isomorphism is the canonical projection morphism
followed by the right unitor, after identifying the underlying pullback. -/
@[simp]
theorem tensorPushforwardUnitIso_hom :
    (tensorPushforwardUnitIso f E).hom =
      f.tensorPushforwardHom E.obj (𝟙_ X.Modules) ≫
        (pushforward f).map (ρ_ ((Scheme.Modules.pullback f).obj E.obj)).hom ≫
          eqToHom (congrArg (pushforward f).obj (pullback_obj_obj f E).symm) := by
  let := exactPairingObjDual E
  let adj := pullbackPushforwardAdjunction f
  rw [tensorPushforwardUnitIso, Iso.trans_hom, adj.tensorUnitComparisonIso_hom,
    adj.tensorUnitComparison_def, Functor.rightUnitAction_def,
    Scheme.Hom.tensorPushforwardHom_def, eqToIso.hom]
  simp only [Category.assoc, adj]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Hom

open BraidedCategory TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The projection formula for a finite locally free sheaf `E` tensored on the right:
`(f_* F) ⊗ E ≅ f_* (F ⊗ f^* E)` for any morphism of schemes `f`. -/
def pushforwardTensorPullbackIso (F : X.Modules) (E : FiniteLocallyFreeSheaf Y) :
    (Scheme.Modules.pushforward f).obj F ⊗ E.obj ≅
      (Scheme.Modules.pushforward f).obj (F ⊗ (Scheme.Modules.pullback f).obj E.obj) :=
  β_ _ _ ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f E).app F ≪≫
    (Scheme.Modules.pushforward f).mapIso
      (whiskerRightIso ((FiniteLocallyFreeSheaf.pullbackCompιIso f).app E) F ≪≫ β_ _ F)

/-- If `f` induces isomorphisms on functions over every open of `Y`, a finite locally free sheaf
`E` on `Y` is the direct image of its pullback: `E ≅ E ⊗ f_* 𝒪_X ≅ f_* f^* E` by the projection
formula. Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/Modules/Pullback/FiniteLocallyFree.lean`. -/
def pushforwardPullbackIsoOfIsIsoApp (hf : ∀ U, IsIso (f.app U))
    (E : FiniteLocallyFreeSheaf Y) :
    E.obj ≅ (Scheme.Modules.pushforward f).obj ((FiniteLocallyFreeSheaf.pullback f).obj E).obj :=
  (ρ_ E.obj).symm ≪≫
    whiskerLeftIso E.obj (@asIso _ _ _ _ (SheafOfModules.unitToPushforwardObjUnit
      f.toRingCatSheafHom) (f.isIso_unitToPushforwardObjUnit_of_isIso_app hf)) ≪≫
    FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E

open Scheme.Modules in
/-- The isomorphism `E ≅ f_* f^* E` is the unit of the adjunction between pullback and direct
image, up to the identification of the underlying module of `f^* E`. -/
@[simp]
theorem pushforwardPullbackIsoOfIsIsoApp_hom (hf : ∀ U, IsIso (f.app U))
    (E : FiniteLocallyFreeSheaf Y) :
    (f.pushforwardPullbackIsoOfIsIsoApp hf E).hom =
      (pullbackPushforwardAdjunction f).unit.app E.obj ≫
        eqToHom (congrArg (pushforward f).obj
          (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm) := by
  have h : (f.pushforwardPullbackIsoOfIsIsoApp hf E).hom =
      (ρ_ E.obj).inv ≫ E.obj ◁ Functor.LaxMonoidal.ε (pushforward f) ≫
        (FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E).hom := by
    rw [pushforward_ε]
    -- This is the definition: `𝒪_Y ⟶ f_* 𝒪_X` is stated there in `SheafOfModules`, not `Y.Modules`.
    rfl
  rw [h, FiniteLocallyFreeSheaf.tensorPushforwardUnitIso_hom,
    pullbackPushforwardAdjunction_unit_app_eq]
  simp only [Category.assoc]

open Scheme.Modules in
/-- If `f` induces isomorphisms on functions over every open of `Y`, the unit `E ⟶ f_* f^* E` is an
isomorphism for every finite locally free sheaf `E` on `Y`. -/
theorem isIso_unit_app_of_isIso_app (hf : ∀ U, IsIso (f.app U)) {E : Y.Modules}
    (hE : isFiniteLocallyFree Y E) : IsIso ((pullbackPushforwardAdjunction f).unit.app E) := by
  have h := f.pushforwardPullbackIsoOfIsIsoApp_hom hf ⟨E, hE⟩
  exact .of_isIso_fac_right h.symm

open Scheme.Modules in
/-- Transport an isomorphism of pulled-back line bundles through the adjunction unit. -/
theorem exists_iso_comp_eq_of_pullback_comp_eq {X T : Scheme.{u}}
    (q : X ⟶ T) (hq : ∀ U, IsIso (q.app U)) (N N' : InvertibleSheaf T) (B : X.Modules)
    (a : (Scheme.Modules.pullback q).obj N.obj ⟶ B)
    (a' : (Scheme.Modules.pullback q).obj N'.obj ⟶ B)
    (j : (Scheme.Modules.pullback q).obj N.obj ≅ (Scheme.Modules.pullback q).obj N'.obj)
    (hj : j.hom ≫ a' = a) :
    ∃ t : N.obj ≅ N'.obj, t.hom ≫ (pullbackPushforwardAdjunction q).homEquiv _ _ a' =
      (pullbackPushforwardAdjunction q).homEquiv _ _ a := by
  let adj := pullbackPushforwardAdjunction q
  have : IsIso (adj.unit.app N.obj) := q.isIso_unit_app_of_isIso_app hq
    ((InvertibleSheaf.toFiniteLocallyFree T).obj N).property
  have : IsIso (adj.unit.app N'.obj) := q.isIso_unit_app_of_isIso_app hq
    ((InvertibleSheaf.toFiniteLocallyFree T).obj N').property
  let t := asIso (adj.unit.app N.obj) ≪≫ (pushforward q).mapIso j ≪≫
    (asIso (adj.unit.app N'.obj)).symm
  refine ⟨t, ?_⟩
  rw [adj.homEquiv_unit, adj.homEquiv_unit, ← hj]
  have hc := (asIso (adj.unit.app N'.obj)).inv_hom_id_assoc ((pushforward q).map a')
  simp only [asIso_hom] at hc
  simp only [t, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc,
    Functor.map_comp]
  rw [hc]

end

end AlgebraicGeometry.Scheme.Hom
