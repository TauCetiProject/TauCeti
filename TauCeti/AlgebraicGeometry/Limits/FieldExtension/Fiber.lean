/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.Fibers.FieldTower
public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Basic
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.CategoryTheory.Comma.Over

/-!
# The fibre over an algebraic extension as a limit of fibres over finite extensions

Let `f : X ⟶ S` be a morphism of schemes and `g : Spec k ⟶ S` a point of `S` with values in a
field `k`. For a field extension `K / k`, write `X_K = Spec K ×_S X` for the fibre of `f` over
`Spec K ⟶ Spec k ⟶ S`. If `K / k` is algebraic, then `X_K` is the limit of the fibres `X_F` over
the finite subextensions `F` of `K / k` (`TauCeti.AlgebraicGeometry.isLimitFiberCone`). When the
fibre of `f` over `g` is quasi-compact and quasi-separated, the limit theorems for schemes apply to
this diagram. In particular a morphism over `S` from `X_K` to a scheme locally of finite
presentation over `S` factors through some `X_F`
(`TauCeti.AlgebraicGeometry.exists_fiberTowerMap_comp_eq`).

## References

* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC).
-/

public section

open CategoryTheory Limits Opposite TauCeti.IntermediateField

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)
  (K : Type u) [Field K] [Algebra k K]

/-- The diagram of the fibres `X_F = Spec F ×_S X` over the finite subextensions `F` of `K / k`. -/
abbrev fiberDiagram : (FiniteSubextension k K)ᵒᵖ ⥤ Scheme.{u} :=
  finiteSubextensionSpecOverDiagram k K g ⋙ Over.pullback f ⋙ Over.forget X

/-- The cone of the fibre `X_K` over the fibres `X_F`. -/
abbrev fiberCone : Cone (fiberDiagram f g K) :=
  (Over.pullback f ⋙ Over.forget X).mapCone (finiteSubextensionSpecOverCone k K g)

/-- The fibre `X_K` over an algebraic extension `K / k` is the limit of the fibres `X_F` over its
finite subextensions `F`. -/
def isLimitFiberCone [Algebra.IsAlgebraic k K] : IsLimit (fiberCone f g K) :=
  have : IsConnected (FiniteSubextension k K)ᵒᵖ := IsCofiltered.isConnected _
  isLimitOfPreserves (Over.pullback f ⋙ Over.forget X) (isLimitFiniteSubextensionSpecOverCone k K g)

instance {i j : (FiniteSubextension k K)ᵒᵖ} (t : i ⟶ j) :
    IsAffineHom ((fiberDiagram f g K).map t) :=
  MorphismProperty.of_isPullback
    (Over.isPullback_pullback_map_left f ((finiteSubextensionSpecOverDiagram k K g).map t)).flip
    (isAffineHom_of_isAffine ((finiteSubextensionSpecOverDiagram k K g).map t).left)

instance [QuasiCompact (pullback.fst g f)] (i : (FiniteSubextension k K)ᵒᵖ) :
    CompactSpace ((fiberDiagram f g K).obj i) :=
  have : QuasiCompact (pullback.fst ((finiteSubextensionSpecOverDiagram k K g).obj i).hom f) := by
    rw [finiteSubextensionSpecOverDiagram_obj_hom]
    exact MorphismProperty.pullback_fst_comp (P := @QuasiCompact) f g _ ‹_›
  QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst ((finiteSubextensionSpecOverDiagram k K g).obj i).hom f)

instance [QuasiSeparated (pullback.fst g f)] (i : (FiniteSubextension k K)ᵒᵖ) :
    QuasiSeparatedSpace ((fiberDiagram f g K).obj i) :=
  have : QuasiSeparated (pullback.fst ((finiteSubextensionSpecOverDiagram k K g).obj i).hom f) := by
    rw [finiteSubextensionSpecOverDiagram_obj_hom]
    exact MorphismProperty.pullback_fst_comp (P := @QuasiSeparated) f g _ ‹_›
  quasiSeparatedSpace_of_quasiSeparated
    (pullback.fst ((finiteSubextensionSpecOverDiagram k K g).obj i).hom f)

/-- The identification of the fibre `X_F` with the stage of `fiberDiagram` at `F`. -/
def fiberDiagramObjIso (F : FiniteSubextension k K) :
    (fiberDiagram f g K).obj (op F) ≅ pullback (Spec.algebraMap k F.val ≫ g) f :=
  (Over.pullback f ⋙ Over.forget X).mapIso (finiteSubextensionSpecOverDiagramObjIso k K g F)

/-- The inverse of `fiberDiagramObjIso` is the base change along `f` of the inverse of
`finiteSubextensionSpecOverDiagramObjIso`. -/
theorem fiberDiagramObjIso_inv (F : FiniteSubextension k K) :
    (fiberDiagramObjIso f g K F).inv =
      ((Over.pullback f).map (finiteSubextensionSpecOverDiagramObjIso k K g F).inv).left := (rfl)

/-- The identification of `X_F` with the stage at `F` lies over `X`. -/
@[reassoc]
theorem fiberDiagramObjIso_inv_snd (F : FiniteSubextension k K) :
    (fiberDiagramObjIso f g K F).inv ≫ pullback.snd _ f = pullback.snd _ f := by
  simp [fiberDiagramObjIso_inv]

/-- Up to `fiberDiagramObjIso`, the projections of `fiberCone` are the morphisms `X_K ⟶ X_F`. -/
theorem fiberTowerMap_comp_fiberDiagramObjIso_inv (F : FiniteSubextension k K) :
    fiberTowerMap f g F.val K ≫ (fiberDiagramObjIso f g K F).inv =
      (fiberCone f g K).π.app (op F) := by
  have key : specTowerOverHom g F.val K ≫ (finiteSubextensionSpecOverDiagramObjIso k K g F).inv =
      (finiteSubextensionSpecOverCone k K g).π.app (op F) := by
    ext
    simp
  rw [← pullback_map_specTowerOverHom_left, fiberDiagramObjIso_inv, ← Over.comp_left,
    ← Functor.map_comp, key]
  -- `fiberCone` is the image of `finiteSubextensionSpecOverCone`, by definition.
  rfl

variable {K}

/-- **Morphisms from `X_K` factor through a finite subextension.** Let `f : X ⟶ S` have
quasi-compact and quasi-separated fibre over `g : Spec k ⟶ S`, let `K / k` be algebraic and let
`h : Y ⟶ S` be locally of finite presentation. Every morphism `X_K ⟶ Y` over `S` factors through a
morphism `X_F ⟶ Y` over `S` for some finite subextension `F` of `K / k`. -/
theorem exists_fiberTowerMap_comp_eq [Algebra.IsAlgebraic k K] [QuasiCompact (pullback.fst g f)]
    [QuasiSeparated (pullback.fst g f)] {Y : Scheme.{u}} (h : Y ⟶ S) [LocallyOfFinitePresentation h]
    (u : pullback (Spec.algebraMap k K ≫ g) f ⟶ Y) (hu : u ≫ h = pullback.snd _ f ≫ f) :
    ∃ (F : IntermediateField k K) (_ : FiniteDimensional k F)
      (v : pullback (Spec.algebraMap k F ≫ g) f ⟶ Y),
      fiberTowerMap f g F K ≫ v = u ∧ v ≫ h = pullback.snd _ f ≫ f := by
  let t : fiberDiagram f g K ⟶ (Functor.const _).obj S :=
    { app i := pullback.snd _ f ≫ f
      naturality i j a := by simp }
  obtain ⟨⟨F⟩, v, hv, hvh⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (fiberDiagram f g K) t h (fiberCone f g K) (isLimitFiberCone f g K) u (by
      ext i : 2
      refine Eq.trans ?_ hu.symm
      simp only [t, NatTrans.comp_app, Functor.mapCone_π_app, Functor.comp_map, Over.forget_map,
        Over.pullback_map_left, pullback.lift_snd_assoc]
      -- The cone point of `fiberCone` is the fibre `X_K`, by definition.
      rfl)
  refine ⟨F.val, F.property, (fiberDiagramObjIso f g K F).inv ≫ v, ?_, ?_⟩
  · rw [reassoc_of% fiberTowerMap_comp_fiberDiagramObjIso_inv]
    exact hv
  · rw [Category.assoc, hvh]
    exact fiberDiagramObjIso_inv_snd_assoc f g K F f

end

end TauCeti.AlgebraicGeometry
