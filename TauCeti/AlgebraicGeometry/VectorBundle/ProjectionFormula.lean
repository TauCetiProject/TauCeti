/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit

/-!
# The projection formula for finite locally free sheaves

Let `f : X ⟶ Y` be a morphism of schemes and `E` a finite locally free sheaf on `Y`. The
projection formula identifies, naturally in the sheaf of modules `N` on `X`,

`E ⊗ f_* N ≅ f_* (f^* E ⊗ N)`.

No hypothesis on `f` is needed. Both functors are right adjoint to pulling back after tensoring
with the dual of `E`. Pullback carries the exact pairing of `E` with its dual to an exact pairing,
so the uniqueness isomorphism has the canonical projection morphism as its forward map.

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

/-- Pullback after tensoring with the dual of `E` is left adjoint to tensoring with `f^* E`
and then pushing forward, by transport of the exact pairing. -/
private def projectionAdjunction :
    tensorLeft (dual E).obj ⋙ Scheme.Modules.pullback f ⊣
      tensorLeft ((Scheme.Modules.pullback f).obj E.obj) ⋙ pushforward f :=
  let F := Scheme.Modules.pullback f
  letI := exactPairingObjDual E
  letI := F.mapExactPairing E.obj (dual E).obj
  ((pullbackPushforwardAdjunction f).comp
    (tensorLeftAdjunction (F.obj E.obj) (F.obj (dual E).obj))).ofNatIsoLeft
      (commTensorLeft F (dual E).obj)

/-- The canonical projection morphism has the counit as transpose under the two adjunctions
used for the finite locally free projection formula. -/
private theorem projectionAdjunction_homEquiv_symm (N : X.Modules) :
    letI := exactPairingObjDual E
    ((projectionAdjunction f E).homEquiv _ _).symm (f.tensorPushforwardHom E.obj N) =
      ((tensorLeftAdjunction E.obj (dual E).obj).comp
        (pullbackPushforwardAdjunction f)).counit.app N := by
  let F := Scheme.Modules.pullback f
  let G := pushforward f
  let adj := pullbackPushforwardAdjunction f
  let D := (dual E).obj
  let := exactPairingObjDual E
  let := F.mapExactPairing E.obj D
  let t := tensorLeftAdjunction (F.obj E.obj) (F.obj D)
  rw [projectionAdjunction, Adjunction.homEquiv_ofNatIsoLeft_symm_apply,
    Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Adjunction.comp_counit_app]
  -- The inverse tensor comparison is the component of `commTensorLeft`. Display it and the
  -- objects of the composite functors in the forms used by the projection-morphism lemma.
  change δ F D (E.obj ⊗ G.obj N) ≫
      (t.homEquiv (F.obj (E.obj ⊗ G.obj N)) N).symm
        ((adj.homEquiv (E.obj ⊗ G.obj N) (F.obj E.obj ⊗ N)).symm
          (f.tensorPushforwardHom E.obj N)) =
    F.map ((tensorLeftAdjunction E.obj D).counit.app (G.obj N)) ≫ adj.counit.app N
  rw [Scheme.Hom.homEquiv_symm_tensorPushforwardHom, Adjunction.homEquiv_counit]
  -- The adjunction's left functor maps morphisms by whiskering with the pulled-back dual.
  change δ F D (E.obj ⊗ G.obj N) ≫
      (F.obj D ◁ (δ F E.obj (G.obj N) ≫ F.obj E.obj ◁ adj.counit.app N)) ≫ t.counit.app N =
    F.map ((tensorLeftAdjunction E.obj D).counit.app (G.obj N)) ≫ adj.counit.app N
  have h := t.counit.naturality (adj.counit.app N)
  -- Write the composite tensor functor's map as two whiskerings and the identity functor's
  -- map as the counit of `adj`, so naturality applies after `whiskerLeft_comp`.
  change F.obj D ◁ (F.obj E.obj ◁ adj.counit.app N) ≫ t.counit.app N =
    t.counit.app (F.obj (G.obj N)) ≫ adj.counit.app N at h
  rw [whiskerLeft_comp, Category.assoc, h]
  exact ((reassoc_of% F.map_tensorLeftAdjunction_counit_app E.obj D (G.obj N)) _).symm

/-- **The projection formula.** For a finite locally free sheaf `E` on `Y` and any morphism
`f : X ⟶ Y`, tensoring a direct image with `E` is the direct image of the tensor product with
`f^* E`: `E ⊗ f_* N ≅ f_* (f^* E ⊗ N)`, naturally in the sheaf of modules `N` on `X`. -/
def pushforwardTensorLeftIso :
    pushforward f ⋙ tensorLeft E.obj ≅
      tensorLeft ((pullback f).obj E).obj ⋙ pushforward f :=
  letI := exactPairingObjDual E
  let a := (tensorLeftAdjunction E.obj (dual E).obj).comp (pullbackPushforwardAdjunction f)
  a.rightAdjointUniq (projectionAdjunction f E) ≪≫
      eqToIso (congrArg (fun M ↦ tensorLeft M ⋙ pushforward f) (pullback_obj_obj f E).symm)

/-- The finite locally free projection isomorphism has the canonical projection morphism
as its forward component, after identifying the underlying pullback. -/
@[simp]
theorem pushforwardTensorLeftIso_hom_app (N : X.Modules) :
    (pushforwardTensorLeftIso f E).hom.app N =
      f.tensorPushforwardHom E.obj N ≫ eqToHom (congrArg (fun M ↦ (pushforward f).obj (M ⊗ N))
        (pullback_obj_obj f E).symm) := by
  let := exactPairingObjDual E
  let a := (tensorLeftAdjunction E.obj (dual E).obj).comp (pullbackPushforwardAdjunction f)
  let b := projectionAdjunction f E
  have h : (a.rightAdjointUniq b).hom.app N = f.tensorPushforwardHom E.obj N :=
    (b.homEquiv _ _).symm.injective
      ((a.homEquiv_symm_rightAdjointUniq_hom_app b N).trans
        (projectionAdjunction_homEquiv_symm f E N).symm)
  simp only [pushforwardTensorLeftIso, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app]
  -- Fold the two adjunctions back into `a` and `b` to match their uniqueness component in `h`.
  change (a.rightAdjointUniq b).hom.app N ≫ _ = _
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
  (pushforwardTensorLeftIso f E).app (𝟙_ X.Modules) ≪≫
    (Scheme.Modules.pushforward f).mapIso (ρ_ _)

/-- The structure-sheaf projection isomorphism is the canonical projection morphism
followed by the right unitor, after identifying the underlying pullback. -/
@[simp]
theorem tensorPushforwardUnitIso_hom :
    (tensorPushforwardUnitIso f E).hom =
      f.tensorPushforwardHom E.obj (𝟙_ X.Modules) ≫
        (pushforward f).map (ρ_ ((Scheme.Modules.pullback f).obj E.obj)).hom ≫
          eqToHom (congrArg (pushforward f).obj (pullback_obj_obj f E).symm) := by
  simp only [tensorPushforwardUnitIso, Iso.trans_hom, Iso.app_hom,
    pushforwardTensorLeftIso_hom_app, CategoryTheory.Functor.mapIso_hom, Category.assoc]
  have h := rightUnitor_naturality (eqToHom (pullback_obj_obj f E).symm)
  rw [eqToHom_whiskerRight] at h
  have hm := congrArg (pushforward f).map h
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hm
  exact congrArg (f.tensorPushforwardHom E.obj (𝟙_ X.Modules) ≫ ·) hm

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
