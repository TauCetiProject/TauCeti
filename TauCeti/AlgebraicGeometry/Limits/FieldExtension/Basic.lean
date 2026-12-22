/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Descent
public import TauCeti.FieldTheory.IntermediateField.TensorSquare
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Finite stages of algebraic field extensions

The spectra of the finite intermediate fields and of the corresponding
tensor squares both have limit the spectrum of the ambient field.
Finitely presented schemes over the extension therefore have a model at
a finite stage. The transition maps of the diagram of spectra of finite
intermediate fields are induced by the inclusions, over the spectrum of the
base field (`AlgebraicGeometry.finiteSubextensionDiagram_op_comp_Spec_map`).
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
  have hSpec {R R' : CommRingCat.{u}} (h : R = R') :
      Spec.map (eqToHom h) = eqToHom (congrArg Spec h.symm) := by
    subst h
    simp
  have h := congrArg Spec.map (finiteSubextensionDiagram_map K L g.unop)
  rw [Spec.map_comp, Spec.map_comp, hSpec, hSpec, Category.assoc] at h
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

/-- A quasi-compact scheme locally of finite type over an algebraic field extension is
the base change of a finitely presented scheme over a finite
intermediate field. -/
theorem Scheme.Hom.exists_isPullback_finiteSubextension {X : Scheme.{u}}
    (f : X ⟶ Spec (.of L)) [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (E : FiniteSubextension K L) (Y : Scheme.{u}) (g : Y ⟶ Spec (.of E.val))
      (_ : LocallyOfFinitePresentation g) (_ : QuasiCompact g) (_ : QuasiSeparated g)
      (a : X ⟶ Y), IsPullback a f g (Spec.algebraMap E.val L) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : QuasiSeparated f := QuasiSeparated.of_quasiSeparatedSpace f
  let I := (FiniteSubextension K L)ᵒᵖ
  let D : I ⥤ Scheme.{u} := (finiteSubextensionDiagram K L).op ⋙ Scheme.Spec
  let E₀ : FiniteSubextension K L := ⟨⊥, inferInstance⟩
  have (i : I) : IsAffine (D.obj i) := inferInstanceAs (IsAffine (Spec _))
  have {i j : I} (t : i ⟶ j) : IsAffineHom (D.map t) := isAffineHom_of_isAffine _
  let f' : X ⟶ (finiteSubextensionSpecCone K L).pt := f
  let : LocallyOfFinitePresentation f' := ‹LocallyOfFinitePresentation f›
  let : QuasiCompact f' := ‹QuasiCompact f›
  let : QuasiSeparated f' := ‹QuasiSeparated f›
  obtain ⟨i, _, Y, g, hfp, hqc, hqs, a, h⟩ :=
    (isLimitFiniteSubextensionSpecCone K L).exists_isPullback_of_finitePresentation
      (.op E₀) f'
  let e : D.obj i ≅ Spec (.of i.unop.val) :=
    eqToIso (congrArg Spec (finiteSubextensionDiagram_obj K L i.unop))
  have he : (finiteSubextensionSpecCone K L).π.app i ≫ e.hom =
      Spec.algebraMap i.unop.val L := finiteSubextensionSpecCone_π_app K L i.unop
  have : LocallyOfFinitePresentation g := hfp
  have : QuasiCompact g := hqc
  have : QuasiSeparated g := hqs
  refine ⟨i.unop, Y, g ≫ e.hom, inferInstance, inferInstance, inferInstance, a, ?_⟩
  exact h.of_iso (Iso.refl X) (Iso.refl Y) (Iso.refl _) e
    (by simp) ((Category.comp_id f').trans (Category.id_comp f').symm)
    (Category.id_comp _).symm
    (he.trans (Category.id_comp _).symm)

end AlgebraicGeometry
