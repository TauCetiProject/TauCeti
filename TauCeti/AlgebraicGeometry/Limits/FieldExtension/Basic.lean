/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Descent
public import TauCeti.FieldTheory.IntermediateField.TensorSquare
import TauCeti.AlgebraicGeometry.Limits.FieldExtension.DirectedUnion
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Finite stages of algebraic field extensions

The spectra of the finite intermediate fields and of the corresponding
tensor squares both have limit the spectrum of the ambient field.
Finitely presented schemes over the extension therefore have a model at
a finite stage. The transition maps of the diagram of spectra of finite
intermediate fields are induced by the inclusions, over the spectrum of the
base field (`AlgebraicGeometry.finiteSubextensionDiagram_op_comp_Spec_map`).

The first limit also holds over any base `S` through a point `g : Spec K ⟶ S`
(`AlgebraicGeometry.isLimitFiniteSubextensionSpecOverCone`): `Spec L` over `S`
is the limit in `Over S` of the spectra `Spec E` of the finite intermediate
fields, each over `S` through `Spec E ⟶ Spec K ⟶ S`.
-/

public section

open CategoryTheory Limits Opposite TensorProduct
open TauCeti.IntermediateField

namespace AlgebraicGeometry

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The cone of the spectrum of `L` over the spectra of its finite
intermediate fields over `K`. -/
noncomputable def finiteSubextensionSpecCone :
    Cone ((finiteSubextensionDiagram K L).op ⋙ Scheme.Spec) :=
  (Scheme.Spec.mapCone (finiteSubextensionCocone K L).op).extend
    (eqToHom (congrArg Spec (finiteSubextensionCocone_pt K L)).symm)

/-- The cone point is the spectrum of the ambient field. -/
@[simp]
theorem finiteSubextensionSpecCone_pt : (finiteSubextensionSpecCone K L).pt = Spec (.of L) := (rfl)

/-- The cone projection is induced by the inclusion of the finite intermediate field. -/
@[simp]
theorem finiteSubextensionSpecCone_π_app (E : FiniteSubextension K L) :
    eqToHom (finiteSubextensionSpecCone_pt K L).symm ≫
      (finiteSubextensionSpecCone K L).π.app (op E) ≫
      eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L E)) = Spec.algebraMap E.val L := by
  -- The cone projection applies `Spec` to the opposite cocone leg.
  change eqToHom (congrArg Spec (finiteSubextensionCocone_pt K L)).symm ≫
    Scheme.Spec.map ((finiteSubextensionCocone K L).ι.app E).op ≫
    eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L E)) = _
  simpa only [op_comp, Functor.map_comp, eqToHom_op, eqToHom_map, Category.assoc]
    using! congrArg (fun v ↦ Scheme.Spec.map v.op) (finiteSubextensionCocone_ι_app K L E)

/-- The transition maps of the diagram of spectra of finite intermediate fields are induced by
the inclusions of intermediate fields. -/
theorem finiteSubextensionDiagram_op_comp_Spec_map {E F : FiniteSubextension K L}
    (g : op E ⟶ op F) :
    ((finiteSubextensionDiagram K L).op ⋙ Scheme.Spec).map g ≫
        eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L F)) =
      eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L E)) ≫
        Spec.map (CommRingCat.ofHom
          (_root_.IntermediateField.inclusion (leOfHom g.unop)).toRingHom) := by
  have h := congrArg Spec.map (finiteSubextensionDiagram_map K L g.unop)
  rw [Spec.map_comp, Spec.map_comp, Spec.map_eqToHom, Spec.map_eqToHom, Category.assoc] at h
  rw [← h]
  simp

/-- The transition maps of the diagram of spectra of finite intermediate fields lie over
`Spec K`. -/
theorem finiteSubextensionDiagram_op_comp_Spec_map_comp_algebraMap
    {E F : FiniteSubextension K L} (g : op E ⟶ op F) :
    ((finiteSubextensionDiagram K L).op ⋙ Scheme.Spec).map g ≫
        eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L F)) ≫ Spec.algebraMap K F.val =
      eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L E)) ≫
        Spec.algebraMap K E.val := by
  rw [← Category.assoc, finiteSubextensionDiagram_op_comp_Spec_map, Category.assoc]
  exact congrArg _ (Spec.map_algHom_comp_map_algebraMap
    (_root_.IntermediateField.inclusion (leOfHom g.unop)))

/-- The spectrum of the bottom intermediate field is the spectrum of the base field. -/
instance : IsIso (Spec.algebraMap K (⊥ : IntermediateField K L)) := by
  have : IsIso (CommRingCat.ofHom (algebraMap K (⊥ : IntermediateField K L))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (IntermediateField.botEquiv K L).symm.bijective
  infer_instance

/-- The diagram of spectra of the tensor squares, written with explicit stage objects. -/
@[implicit_reducible, expose]
noncomputable def tensorSquareSpecDiagram : (FiniteSubextension K L)ᵒᵖ ⥤ Scheme.{u} :=
  let stage (E : (FiniteSubextension K L)ᵒᵖ) := Spec (.of (L ⊗[E.unop.val] L))
  let D := ((tensorSquareDiagram K L).op ⋙ Scheme.Spec).copyObj stage
    (fun E ↦ eqToIso (congrArg Spec (tensorSquareDiagram_obj K L E.unop)))
  { obj := stage, map := D.map, map_id := D.map_id, map_comp := D.map_comp }

/-- The object at a finite stage is the spectrum of its tensor square. -/
@[simp]
theorem tensorSquareSpecDiagram_obj (E : (FiniteSubextension K L)ᵒᵖ) :
    (tensorSquareSpecDiagram K L).obj E = Spec (.of (L ⊗[E.unop.val] L)) := (rfl)

instance (E : (FiniteSubextension K L)ᵒᵖ) : IsAffine ((tensorSquareSpecDiagram K L).obj E) :=
  inferInstanceAs (IsAffine (Spec (.of (L ⊗[E.unop.val] L))))

/-- The spectrum diagram with explicit stage objects is isomorphic to the original diagram. -/
noncomputable def tensorSquareSpecDiagramIso :
    (tensorSquareDiagram K L).op ⋙ Scheme.Spec ≅ tensorSquareSpecDiagram K L :=
  Functor.isoCopyObj _ _ _

/-- The forward component identifies the original spectrum with the explicit stage. -/
@[simp]
theorem tensorSquareSpecDiagramIso_hom_app (E : (FiniteSubextension K L)ᵒᵖ) :
    (tensorSquareSpecDiagramIso K L).hom.app E =
      eqToHom (congrArg Spec (tensorSquareDiagram_obj K L E.unop)) := (rfl)

/-- The inverse component transports the explicit stage back to the original spectrum. -/
@[simp]
theorem tensorSquareSpecDiagramIso_inv_app (E : (FiniteSubextension K L)ᵒᵖ) :
    (tensorSquareSpecDiagramIso K L).inv.app E =
      eqToHom (congrArg Spec (tensorSquareDiagram_obj K L E.unop)).symm := (rfl)

/-- A transition of the diagram is the spectrum of the transported tensor-square map. -/
theorem tensorSquareSpecDiagram_map {E F : (FiniteSubextension K L)ᵒᵖ} (t : E ⟶ F) :
    (tensorSquareSpecDiagram K L).map t =
      Spec.map (eqToHom (tensorSquareDiagram_obj K L F.unop).symm ≫
        (tensorSquareDiagram K L).map t.unop ≫
          eqToHom (tensorSquareDiagram_obj K L E.unop)) := by
  -- The copied diagram transports both ends of the map of spectra to the explicit stages.
  change eqToHom (congrArg Spec (tensorSquareDiagram_obj K L E.unop)).symm ≫
    Scheme.Spec.map ((tensorSquareDiagram K L).map t.unop).op ≫
    eqToHom (congrArg Spec (tensorSquareDiagram_obj K L F.unop)) =
      Scheme.Spec.map (eqToHom (tensorSquareDiagram_obj K L F.unop).symm ≫
        (tensorSquareDiagram K L).map t.unop ≫
          eqToHom (tensorSquareDiagram_obj K L E.unop)).op
  simp only [op_comp, Functor.map_comp, eqToHom_op, eqToHom_map, Category.assoc]

instance {E F : (FiniteSubextension K L)ᵒᵖ} (t : E ⟶ F) :
    IsAffineHom ((tensorSquareSpecDiagram K L).map t) :=
  isAffineHom_of_isAffine _

/-- The cone of the diagonal of the spectrum of `L` over the spectra of
its tensor squares over finite intermediate fields. -/
@[implicit_reducible, expose]
noncomputable def tensorDiagonalSpecCone :
    Cone (tensorSquareSpecDiagram K L) :=
  let c := ((Cone.postcompose (tensorSquareSpecDiagramIso K L).hom).obj
    (Scheme.Spec.mapCone (tensorDiagonalCocone K L).op)).extend
      (eqToHom (congrArg Spec (tensorDiagonalCocone_pt K L)).symm)
  { pt := Spec (.of L), π := c.π }

/-- The diagonal cone has the spectrum of the ambient field as its point. -/
@[simp]
theorem tensorDiagonalSpecCone_pt : (tensorDiagonalSpecCone K L).pt = Spec (.of L) := (rfl)

/-- The cone projection is the diagonal corresponding to multiplication. -/
@[simp]
theorem tensorDiagonalSpecCone_π_app (E : FiniteSubextension K L) :
    (tensorDiagonalSpecCone K L).π.app (op E) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' E.val (S := L)).toRingHom) := by
  -- The extended cone transports the apex and each stage of the spectrum cone.
  change eqToHom (congrArg Spec (tensorDiagonalCocone_pt K L)).symm ≫
    Scheme.Spec.map ((tensorDiagonalCocone K L).ι.app E).op ≫
    eqToHom (congrArg Spec (tensorSquareDiagram_obj K L E)) = _
  simpa only [op_comp, Functor.map_comp, eqToHom_op, eqToHom_map, Category.assoc]
    using! congrArg (fun v ↦ Scheme.Spec.map v.op) (tensorDiagonalCocone_ι_app K L E)

section Over

variable {S : Scheme.{u}} (g : Spec (.of K) ⟶ S)

/-- The structure morphisms `Spec E ⟶ Spec K` of the stages of the diagram of spectra of the
finite intermediate fields `E` of `L / K`. -/
noncomputable def finiteSubextensionSpecToBase :
    (finiteSubextensionDiagram K L).op ⋙ Scheme.Spec ⟶
      (Functor.const (FiniteSubextension K L)ᵒᵖ).obj (Spec (.of K)) where
  app E := Spec.map (CommRingCat.ofHom (algebraMap K E.unop.val) ≫
    eqToHom (finiteSubextensionDiagram_obj K L E.unop).symm)
  naturality E F t := by
    -- Transport the transition map to the explicit inclusion of intermediate fields.
    have h : (finiteSubextensionDiagram K L).map t.unop =
        eqToHom (finiteSubextensionDiagram_obj K L F.unop) ≫
          (eqToHom (finiteSubextensionDiagram_obj K L F.unop).symm ≫
            (finiteSubextensionDiagram K L).map t.unop ≫
              eqToHom (finiteSubextensionDiagram_obj K L E.unop)) ≫
            eqToHom (finiteSubextensionDiagram_obj K L E.unop).symm := by
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    rw [finiteSubextensionDiagram_map] at h
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, Functor.comp_map,
      Functor.op_map, Scheme.Spec_map, Quiver.Hom.unop_op, ← Spec.map_comp, h]
    congr 1
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    -- The inclusion of intermediate fields commutes with the structure maps from `K`.
    rfl

/-- The component of `finiteSubextensionSpecToBase` at `E` is `Spec E ⟶ Spec K`, transported
along the identification of the stage of the diagram with `E`. -/
@[simp]
theorem finiteSubextensionSpecToBase_app (E : (FiniteSubextension K L)ᵒᵖ) :
    (finiteSubextensionSpecToBase K L).app E =
      Spec.map (CommRingCat.ofHom (algebraMap K E.unop.val) ≫
        eqToHom (finiteSubextensionDiagram_obj K L E.unop).symm) := (rfl)

/-- The diagram of spectra of the finite intermediate fields `E` of `L / K`, as schemes over `S`
through `Spec E ⟶ Spec K ⟶ S`. -/
noncomputable abbrev finiteSubextensionSpecOverDiagram :
    (FiniteSubextension K L)ᵒᵖ ⥤ Over S :=
  Over.lift ((finiteSubextensionDiagram K L).op ⋙ Scheme.Spec)
    (finiteSubextensionSpecToBase K L ≫ (Functor.const _).map g)

/-- The structure morphism of the stage of `finiteSubextensionSpecOverDiagram` at `E` is
`Spec E ⟶ Spec K ⟶ S`. -/
theorem finiteSubextensionSpecOverDiagram_obj_hom (E : (FiniteSubextension K L)ᵒᵖ) :
    ((finiteSubextensionSpecOverDiagram K L g).obj E).hom =
      (finiteSubextensionSpecToBase K L).app E ≫ g := (rfl)

/-- Each finite stage over `S` has affine underlying scheme. -/
instance (i : (FiniteSubextension K L)ᵒᵖ) :
    IsAffine ((finiteSubextensionSpecOverDiagram K L g).obj i).left :=
  -- `Over.lift` leaves the underlying object of the diagram of spectra unchanged by definition.
  inferInstanceAs (IsAffine (Spec _))

variable {X : Scheme.{u}} (f : X ⟶ S)

/-- If the fibre over `g` is quasi-compact, its base change to each finite stage is compact. -/
instance [QuasiCompact (pullback.fst g f)] (i : (FiniteSubextension K L)ᵒᵖ) :
    CompactSpace (((finiteSubextensionSpecOverDiagram K L g) ⋙ Over.pullback f ⋙
      Over.forget X).obj i) := by
  have : QuasiCompact (pullback.fst ((finiteSubextensionSpecOverDiagram K L g).obj i).hom f) := by
    rw [finiteSubextensionSpecOverDiagram_obj_hom]
    exact MorphismProperty.pullback_fst_comp (P := @QuasiCompact) f g _ ‹_›
  exact QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst ((finiteSubextensionSpecOverDiagram K L g).obj i).hom f)

/-- If the fibre over `g` is quasi-separated, so is its base change to each finite stage. -/
instance [QuasiSeparated (pullback.fst g f)] (i : (FiniteSubextension K L)ᵒᵖ) :
    QuasiSeparatedSpace (((finiteSubextensionSpecOverDiagram K L g) ⋙ Over.pullback f ⋙
      Over.forget X).obj i) := by
  have : QuasiSeparated (pullback.fst ((finiteSubextensionSpecOverDiagram K L g).obj i).hom f) := by
    rw [finiteSubextensionSpecOverDiagram_obj_hom]
    exact MorphismProperty.pullback_fst_comp (P := @QuasiSeparated) f g _ ‹_›
  exact quasiSeparatedSpace_of_quasiSeparated
    (pullback.fst ((finiteSubextensionSpecOverDiagram K L g).obj i).hom f)

/-- The stage of `finiteSubextensionSpecOverDiagram` at `E` is `Spec E` over `S`. -/
noncomputable def finiteSubextensionSpecOverDiagramObjIso (E : FiniteSubextension K L) :
    (finiteSubextensionSpecOverDiagram K L g).obj (op E) ≅ Over.mk (Spec.algebraMap K E.val ≫ g) :=
  Over.isoMk (eqToIso (congrArg Spec (finiteSubextensionDiagram_obj K L E))) (by
    simp [finiteSubextensionSpecToBase_app, Spec.map_comp, Spec.map_eqToHom])

/-- The scheme morphism underlying `finiteSubextensionSpecOverDiagramObjIso` is the identification
of the stage of the diagram with `Spec E`. -/
@[simp]
theorem finiteSubextensionSpecOverDiagramObjIso_hom_left (E : FiniteSubextension K L) :
    (finiteSubextensionSpecOverDiagramObjIso K L g E).hom.left =
      eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L E)) := (rfl)

/-- The scheme morphism underlying the inverse of `finiteSubextensionSpecOverDiagramObjIso` is the
identification of `Spec E` with the stage of the diagram. -/
@[simp]
theorem finiteSubextensionSpecOverDiagramObjIso_inv_left (E : FiniteSubextension K L) :
    (finiteSubextensionSpecOverDiagramObjIso K L g E).inv.left =
      eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L E)).symm := (rfl)

/-- The cone of `Spec L` over the spectra of the finite intermediate fields of `L / K`, as schemes
over `S`. Its body is exposed so that its cone point is `Over.mk (Spec.algebraMap K L ≫ g)` by
definition, also in other modules (`finiteSubextensionSpecOverCone_pt`). -/
@[expose]
noncomputable def finiteSubextensionSpecOverCone : Cone (finiteSubextensionSpecOverDiagram K L g) :=
  Over.liftCone _ _
    ((finiteSubextensionSpecCone K L).extend (eqToHom (finiteSubextensionSpecCone_pt K L).symm))
    (Spec.algebraMap K L ≫ g) fun E ↦ by
      have h := finiteSubextensionSpecCone_π_app K L E.unop
      simp only [op_unop] at h
      simp only [Cone.extend_π, NatTrans.comp_app, Functor.const_map_app,
        finiteSubextensionSpecToBase_app, Spec.map_comp, Category.assoc]
      rw [Spec.map_eqToHom, reassoc_of% h, Spec.algebraMap_comp_algebraMap_assoc]

/-- The cone point of `finiteSubextensionSpecOverCone` is `Spec L` over `S`. -/
@[simp]
theorem finiteSubextensionSpecOverCone_pt :
    (finiteSubextensionSpecOverCone K L g).pt = Over.mk (Spec.algebraMap K L ≫ g) := (rfl)

/-- The projections of `finiteSubextensionSpecOverCone` are the morphisms `Spec L ⟶ Spec E`,
followed by the identification of `Spec E` with the stage of the diagram. -/
@[simp]
theorem finiteSubextensionSpecOverCone_π_app_left (E : FiniteSubextension K L) :
    ((finiteSubextensionSpecOverCone K L g).π.app (op E)).left =
      Spec.algebraMap E.val L ≫
        eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L E)).symm := by
  simp only [finiteSubextensionSpecOverCone, Over.liftCone_π_app, Over.homMk_left, Cone.extend_π,
    NatTrans.comp_app, Functor.const_map_app]
  -- The projection of `finiteSubextensionSpecCone`, between explicit spectra, is `Spec L ⟶ Spec E`.
  rw [← finiteSubextensionSpecCone_π_app K L E, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

/-- The projections of `finiteSubextensionSpecOverCone` are morphisms over `Spec K`. -/
@[reassoc]
theorem finiteSubextensionSpecOverCone_π_app_left_comp_toBase_app
    (E : (FiniteSubextension K L)ᵒᵖ) :
    ((finiteSubextensionSpecOverCone K L g).π.app E).left ≫
      (finiteSubextensionSpecToBase K L).app E = Spec.algebraMap K L := by
  obtain ⟨E⟩ := E
  have h : Spec.algebraMap E.val L ≫
      eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L E)).symm ≫
        (finiteSubextensionSpecToBase K L).app (op E) = Spec.algebraMap K L := by
    simp [Spec.map_comp, Spec.map_eqToHom]
  -- The source and target of the projection are `Spec L` and the spectrum of the stage at `E` only
  -- by definition, so `Category.assoc` cannot be used as a rewrite here.
  exact (congrArg (· ≫ _) (finiteSubextensionSpecOverCone_π_app_left K L g E)).trans
    ((Category.assoc _ _ _).trans h)

end Over

variable [Algebra.IsAlgebraic K L]

/-- The spectrum of an algebraic extension is the inverse limit of
the spectra of its finite intermediate fields. -/
noncomputable def isLimitFiniteSubextensionSpecCone :
    IsLimit (finiteSubextensionSpecCone K L) :=
  (isLimitOfPreserves Scheme.Spec (isColimitFiniteSubextensionCocone K L).op).ofIsoLimit
    ((Scheme.Spec.mapCone (finiteSubextensionCocone K L).op).extendIso
      (eqToIso (congrArg Spec (finiteSubextensionCocone_pt K L))))

/-- The spectrum of an algebraic extension is the inverse limit of
the spectra of its tensor squares over finite intermediate fields. -/
noncomputable def isLimitTensorDiagonalSpecCone : IsLimit (tensorDiagonalSpecCone K L) :=
  let c := Scheme.Spec.mapCone (tensorDiagonalCocone K L).op
  let e := tensorSquareSpecDiagramIso K L
  let hc := isLimitOfPreserves Scheme.Spec (isColimitTensorDiagonalCocone (K := K) (L := L)).op
  ((IsLimit.postcomposeHomEquiv e c).symm hc).ofIsoLimit
    (((Cone.postcompose e.hom).obj c).extendIso
      (eqToIso (congrArg Spec (tensorDiagonalCocone_pt K L))))


/-- The spectrum of an algebraic extension `L / K`, as a scheme over `S`, is the inverse limit of
the spectra of its finite intermediate fields. -/
noncomputable def isLimitFiniteSubextensionSpecOverCone {S : Scheme.{u}} (g : Spec (.of K) ⟶ S) :
    IsLimit (finiteSubextensionSpecOverCone K L g) :=
  have : Nonempty (FiniteSubextension K L)ᵒᵖ := ⟨op ⟨⊥, inferInstance⟩⟩
  Over.isLimitLiftCone _ _ _ _ _ ((isLimitFiniteSubextensionSpecCone K L).ofIsoLimit
    ((finiteSubextensionSpecCone K L).extendIso (eqToIso (finiteSubextensionSpecCone_pt K L))))

/-- A quasi-compact scheme locally of finite type over an algebraic field extension is
the base change of a finitely presented scheme over a finite
intermediate field. -/
theorem Scheme.Hom.exists_isPullback_finiteSubextension {X : Scheme.{u}}
    (f : X ⟶ Spec (.of L)) [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (E : FiniteSubextension K L) (Y : Scheme.{u}) (g : Y ⟶ Spec (.of E.val))
      (_ : LocallyOfFinitePresentation g) (_ : QuasiCompact g) (_ : QuasiSeparated g)
      (a : X ⟶ Y), IsPullback a f g (Spec.algebraMap E.val L) := by
  -- A finitely generated intermediate field of an algebraic extension is finite.
  obtain ⟨E, ⟨s, rfl⟩, h⟩ := Scheme.Hom.exists_fg_isPullback (K := K) f
  exact ⟨⟨IntermediateField.adjoin K (s : Set L), inferInstance⟩, h⟩

end AlgebraicGeometry
