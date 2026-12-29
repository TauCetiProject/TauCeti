/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.FieldTower
public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# The fibre over an algebraic extension as a limit of fibres over finite extensions

Let `f : X ⟶ S` be a morphism of schemes and `g : Spec k ⟶ S` a point of `S` with values in a
field `k`. For a field extension `K / k`, write `X_K = Spec K ×_S X` for the fibre of `f` over
`Spec K ⟶ Spec k ⟶ S`. If `K / k` is algebraic, then `X_K` is the limit of the fibres `X_F` over
the finite subextensions `F` of `K / k` (`TauCeti.AlgebraicGeometry.isLimitFiberCone`). When the
fibre of `f` over `g` is quasi-compact and quasi-separated, the limit theorems for schemes apply to
this diagram. In particular a morphism over `S` from `X_K` to a scheme `Y` whose fibre over `g` is
locally of finite type factors through some `X_F`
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

/-- `fiberDiagramObjIso` is the base change along `f` of
`finiteSubextensionSpecOverDiagramObjIso`. -/
theorem fiberDiagramObjIso_hom (F : FiniteSubextension k K) :
    (fiberDiagramObjIso f g K F).hom =
      ((Over.pullback f).map (finiteSubextensionSpecOverDiagramObjIso k K g F).hom).left := (rfl)

/-- The inverse of `fiberDiagramObjIso` is the base change along `f` of the inverse of
`finiteSubextensionSpecOverDiagramObjIso`. -/
theorem fiberDiagramObjIso_inv (F : FiniteSubextension k K) :
    (fiberDiagramObjIso f g K F).inv =
      ((Over.pullback f).map (finiteSubextensionSpecOverDiagramObjIso k K g F).inv).left := (rfl)

/-- The identification of the stage at `F` with `X_F` lies over `X`. -/
@[reassoc]
theorem fiberDiagramObjIso_hom_snd (F : FiniteSubextension k K) :
    (fiberDiagramObjIso f g K F).hom ≫ pullback.snd _ f = pullback.snd _ f := by
  simp [fiberDiagramObjIso_hom]

/-- The identification of `X_F` with the stage at `F` lies over `X`. -/
@[reassoc]
theorem fiberDiagramObjIso_inv_snd (F : FiniteSubextension k K) :
    (fiberDiagramObjIso f g K F).inv ≫ pullback.snd _ f = pullback.snd _ f := by
  simp [fiberDiagramObjIso_inv]

/-- For finite subextensions `F ⊆ E` of `K / k`, the transition map of `fiberDiagram` from the stage
at `E` to the stage at `F` is the morphism `X_E ⟶ X_F`, up to `fiberDiagramObjIso`. The algebra
structure of `E` over `F` is that of the inclusion, because it is compatible with `K`. -/
@[reassoc]
theorem fiberDiagram_map_comp_fiberDiagramObjIso_hom {E F : FiniteSubextension k K}
    [Algebra F.val E.val] [IsScalarTower k F.val E.val] [IsScalarTower F.val E.val K]
    (t : op E ⟶ op F) :
    (fiberDiagram f g K).map t ≫ (fiberDiagramObjIso f g K F).hom =
      (fiberDiagramObjIso f g K E).hom ≫ fiberTowerMap f g F.val E.val := by
  have key : (finiteSubextensionSpecOverDiagram k K g).map t ≫
      (finiteSubextensionSpecOverDiagramObjIso k K g F).hom =
        (finiteSubextensionSpecOverDiagramObjIso k K g E).hom ≫ specTowerOverHom g F.val E.val := by
    have h : Spec.map (CommRingCat.ofHom
        (_root_.IntermediateField.inclusion (leOfHom t.unop)).toRingHom) =
          Spec.algebraMap F.val E.val :=
      congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun x ↦
        Subtype.ext (IsScalarTower.algebraMap_apply F.val E.val K x))
    ext1
    simpa [← h] using finiteSubextensionDiagram_op_comp_Spec_map k K t
  rw [← pullback_map_specTowerOverHom_left, fiberDiagramObjIso_hom, fiberDiagramObjIso_hom,
    ← Over.comp_left, ← Functor.map_comp, ← key, Functor.map_comp, Over.comp_left,
    Functor.comp_map, Functor.comp_map, Over.forget_map]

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
`h : Y ⟶ S` have fibre over `g` locally of finite type. Every morphism `X_K ⟶ Y` over `S` factors
through a morphism `X_F ⟶ Y` over `S` for some finite subextension `F` of `K / k`. -/
theorem exists_fiberTowerMap_comp_eq [Algebra.IsAlgebraic k K] [QuasiCompact (pullback.fst g f)]
    [QuasiSeparated (pullback.fst g f)] {Y : Scheme.{u}} (h : Y ⟶ S)
    [LocallyOfFiniteType (pullback.fst g h)]
    (u : pullback (Spec.algebraMap k K ≫ g) f ⟶ Y) (hu : u ≫ h = pullback.snd _ f ≫ f) :
    ∃ (F : IntermediateField k K) (_ : FiniteDimensional k F)
      (v : pullback (Spec.algebraMap k F ≫ g) f ⟶ Y),
      fiberTowerMap f g F K ≫ v = u ∧ v ≫ h = pullback.snd _ f ≫ f := by
  have : LocallyOfFinitePresentation (pullback.fst g h) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  -- The structure morphisms of the stages over `Spec k`.
  let t : fiberDiagram f g K ⟶ (Functor.const _).obj (Spec (.of k)) :=
    { app i := pullback.fst ((finiteSubextensionSpecOverDiagram k K g).obj i).hom f ≫
        (finiteSubextensionSpecToBase k K).app i
      naturality i j a := by
        simpa using! congrArg (pullback.fst _ f ≫ ·)
          ((finiteSubextensionSpecToBase k K).naturality a) }
  -- Descend the morphism from `X_K` to the fibre of `h` over `g`.
  let u' : pullback (Spec.algebraMap k K ≫ g) f ⟶ pullback g h :=
    pullback.lift (pullback.fst _ f ≫ Spec.algebraMap k K) u (by
      rw [hu, Category.assoc, pullback.condition])
  obtain ⟨⟨F⟩, v, hv, hvt⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (fiberDiagram f g K) t (pullback.fst g h) (fiberCone f g K) (isLimitFiberCone f g K) u' (by
      ext i : 2
      refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      -- The projection of `fiberCone` is the base change of that of the cone of spectra.
      exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (pullback.fst _ f ≫ ·)
          (finiteSubextensionSpecOverCone_π_app_left_comp_toBase_app k K g i))))
  -- Below, the cone point of `fiberCone` is `X_K` and `t.app` is a composite, by definition.
  refine ⟨F.val, F.property, (fiberDiagramObjIso f g K F).inv ≫ v ≫ pullback.snd g h, ?_, ?_⟩
  · rw [reassoc_of% fiberTowerMap_comp_fiberDiagramObjIso_inv]
    exact (congrArg (· ≫ pullback.snd g h) hv).trans (pullback.lift_snd _ _ _)
  · have ht : t.app (op F) ≫ g = pullback.snd _ f ≫ f :=
      (Category.assoc _ _ _).trans pullback.condition
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hvt, ht,
      fiberDiagramObjIso_inv_snd_assoc]

end

end TauCeti.AlgebraicGeometry
