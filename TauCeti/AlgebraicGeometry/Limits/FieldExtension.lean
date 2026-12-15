/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Descent
public import TauCeti.FieldTheory.IntermediateField.TensorDiagonal

/-!
# Finite stages of algebraic field extensions

The spectra of the finite intermediate fields and of the corresponding
tensor diagonals both have limit the spectrum of the ambient field.
Finitely presented schemes over the extension therefore have a model at
a finite stage.
-/

public section

open CategoryTheory Limits Opposite TensorProduct
open TauCeti.IntermediateField

namespace AlgebraicGeometry

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The cone of the spectrum of `L` over the spectra of its finite
intermediate fields over `K`. -/
@[expose]
noncomputable def finiteSubextensionSpecCone :
    Cone ((finiteSubextensionDiagram K L).op ⋙ Scheme.Spec) :=
  (Scheme.Spec.mapCone (finiteSubextensionCocone K L).op).extend
    (eqToHom (congrArg Spec (finiteSubextensionCocone_pt K L)).symm)

/-- The cone of the diagonal of the spectrum of `L` over the spectra of
its tensor diagonals over finite intermediate fields. -/
noncomputable abbrev tensorDiagonalSpecCone :
    Cone ((tensorDiagonalDiagram K L).op ⋙ Scheme.Spec) :=
  Scheme.Spec.mapCone (tensorDiagonalCocone K L).op

variable [Algebra.IsAlgebraic K L]

/-- The spectrum of an algebraic extension is the inverse limit of
the spectra of its finite intermediate fields. -/
noncomputable def isLimitFiniteSubextensionSpecCone :
    IsLimit (finiteSubextensionSpecCone K L) :=
  (isLimitOfPreserves Scheme.Spec (isColimitFiniteSubextensionCocone K L).op).ofIsoLimit
    ((Scheme.Spec.mapCone (finiteSubextensionCocone K L).op).extendIso
      (eqToIso (congrArg Spec (finiteSubextensionCocone_pt K L))))

/-- The spectrum of an algebraic extension is the inverse limit of
the spectra of its tensor diagonals over finite intermediate fields. -/
noncomputable def isLimitTensorDiagonalSpecCone : IsLimit (tensorDiagonalSpecCone K L) :=
  isLimitOfPreserves Scheme.Spec (isColimitTensorDiagonalCocone (K := K) (L := L)).op

/-- A finitely presented scheme over an algebraic field extension is
the base change of a finitely presented scheme over a finite
intermediate field. -/
theorem Scheme.Hom.exists_isPullback_finiteSubextension {X : Scheme.{u}}
    (f : X ⟶ Spec (.of L)) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f] :
    ∃ (E : FiniteSubextension K L) (Y : Scheme.{u}) (g : Y ⟶ Spec (.of E.val))
      (_ : LocallyOfFinitePresentation g) (_ : QuasiCompact g) (_ : QuasiSeparated g)
      (a : X ⟶ Y), IsPullback a f g (Spec.map (CommRingCat.ofHom (algebraMap E.val L))) := by
  let I := (FiniteSubextension K L)ᵒᵖ
  let D : I ⥤ Scheme.{u} := (finiteSubextensionDiagram K L).op ⋙ Scheme.Spec
  let E₀ : FiniteSubextension K L := ⟨⊥, inferInstance⟩
  have {i j : I} (t : i ⟶ j) : IsAffineHom (D.map t) := by
    -- The transition is a map of affine spectra.
    change IsAffineHom (Spec.map _)
    infer_instance
  have : CompactSpace (D.obj (.op E₀)) := inferInstanceAs (CompactSpace (Spec _))
  have : QuasiSeparatedSpace (D.obj (.op E₀)) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec _))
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
      Spec.map (CommRingCat.ofHom (algebraMap i.unop.val L)) := by
    -- The cone leg includes the transports of the cocone point and the stage ring.
    change eqToHom (congrArg Spec (finiteSubextensionCocone_pt K L)).symm ≫
      Scheme.Spec.map ((finiteSubextensionCocone K L).ι.app i.unop).op ≫
      eqToHom (congrArg Spec (finiteSubextensionDiagram_obj K L i.unop)) = _
    simpa only [op_comp, Functor.map_comp, eqToHom_op, eqToHom_map, Category.assoc]
      using! congrArg (fun v ↦ Scheme.Spec.map v.op) (finiteSubextensionCocone_ι_app K L i.unop)
  have : LocallyOfFinitePresentation g := hfp
  have : QuasiCompact g := hqc
  have : QuasiSeparated g := hqs
  refine ⟨i.unop, Y, g ≫ e.hom, inferInstance, inferInstance, inferInstance, a, ?_⟩
  exact h.of_iso (Iso.refl X) (Iso.refl Y) (Iso.refl _) e
    (by simp) ((Category.comp_id f').trans (Category.id_comp f').symm)
    (Category.id_comp _).symm
    (he.trans (Category.id_comp _).symm)

end AlgebraicGeometry
