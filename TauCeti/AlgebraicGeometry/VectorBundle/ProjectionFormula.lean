/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.CategoryTheory.Monoidal.Rigid.ProjectionFormula
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit

/-!
# The projection formula for finite locally free sheaves

Let `f : X ⟶ Y` be a morphism of schemes and `E` a finite locally free sheaf on `Y`. The
projection formula identifies, naturally in the sheaf of modules `N` on `X`,

`E ⊗ f_* N ≅ f_* (f^* E ⊗ N)`.

No hypothesis on `f` is needed. The shared monoidal-left-adjoint projection formula applies
to pullback and the exact pairing of `E` with its dual. Its canonical transpose formula
identifies the forward component with the scheme projection morphism.

For the closed subscheme `ι : Z ⟶ X` cut out by an ideal sheaf, the case `N = 𝒪_Z` identifies
`E ⊗ ι_* 𝒪_Z`, the restriction of `E` to `Z` seen on `X`, with the direct image of the pullback
`ι^* E` (`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.tensorPushforwardUnitIso`). When `f`
induces isomorphisms on functions over every open of `Y`, the unit map identifies `𝒪_Y` with
`f_* 𝒪_X`, giving `E ≅ f_* (f^* E)`
(`AlgebraicGeometry.Scheme.Hom.pushforwardPullbackIsoOfIsIsoApp`).

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.1(d) (the projection formula for a locally
  free sheaf of finite rank).
* The canonical comparison follows
  [QPainleve's projection formula](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/VectorBundle/ProjectionFormula.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.OplaxMonoidal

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
  (pullbackPushforwardAdjunction f).projectionIso E.obj (dual E).obj ≪≫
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
  have h : (adj.projectionIso E.obj (dual E).obj).hom.app N =
      f.tensorPushforwardHom E.obj N := by
    rw [Adjunction.projectionIso_hom_app_eq_homEquiv]
    apply (adj.homEquiv _ _).symm.injective
    simpa only [Functor.id_obj, Equiv.symm_apply_apply] using
      (Scheme.Hom.homEquiv_symm_tensorPushforwardHom f E.obj N).symm
  simp only [pushforwardTensorLeftIso, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app]
  change (adj.projectionIso E.obj (dual E).obj).hom.app N ≫ _ = _
  rw [h]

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
  (pullbackPushforwardAdjunction f).projectionTensorUnitIso E.obj (dual E).obj ≪≫
    (Scheme.Modules.pushforward f).mapIso (eqToIso (pullback_obj_obj f E).symm)

/-- The structure-sheaf projection isomorphism is the canonical projection morphism
followed by the right unitor, after identifying the underlying pullback. -/
@[simp]
theorem tensorPushforwardUnitIso_hom :
    (tensorPushforwardUnitIso f E).hom =
      f.tensorPushforwardHom E.obj (𝟙_ X.Modules) ≫
        (pushforward f).map (ρ_ ((Scheme.Modules.pullback f).obj E.obj)).hom ≫
          eqToHom (congrArg (pushforward f).obj (pullback_obj_obj f E).symm) := by
  let := exactPairingObjDual E
  simp only [tensorPushforwardUnitIso, Iso.trans_hom, Functor.mapIso_hom,
    Adjunction.projectionTensorUnitIso_hom, eqToIso.hom, eqToHom_map]
  rw [← Scheme.Hom.homEquiv_symm_tensorPushforwardHom]
  simp only [Functor.id_obj, Equiv.apply_symm_apply, Category.assoc]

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

end

end AlgebraicGeometry.Scheme.Hom
