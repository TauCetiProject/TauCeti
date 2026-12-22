/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Quasi-coherent descent of trivializations

Compatible trivializations define an isomorphism with the descent datum of the structure sheaf.
Full faithfulness along an fpqc cover then gives a global trivialization and its evaluations.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Pseudofunctor
open Pseudofunctor.LocallyDiscreteOpToCat

namespace TauCeti.AlgebraicGeometry.Descent

open _root_.AlgebraicGeometry

universe u v

variable {ι : Type v} {Z : Scheme.{u}} {Y : ι → Scheme.{u}} (d : ∀ i, Y i ⟶ Z)

/-- The structure sheaf regarded as a quasi-coherent module. -/
abbrev qcohUnit (W : Scheme.{u}) : qcohPseudofunctor.obj (.mk (op W)) :=
  𝟙_ (QuasicoherentSheaf W)

/-- The canonical descent maps of the structure sheaf preserve the pullback trivializations. -/
lemma qcohUnit_descent_hom_comp {W : Scheme.{u}} (q : W ⟶ Z) {i j : ι}
    (a : W ⟶ Y i) (b : W ⟶ Y j) (ha : a ≫ d i = q) (hb : b ≫ d j = q) :
    (((DescentData.ofObj (f := d) (qcohUnit Z)).hom q a b ha hb).hom) ≫
        (Scheme.Modules.pullback b).map (Scheme.Modules.pullbackObjUnitIso (d j)).hom ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom =
      (Scheme.Modules.pullback a).map (Scheme.Modules.pullbackObjUnitIso (d i)).hom ≫
        (Scheme.Modules.pullbackObjUnitIso a).hom := by
  rw [qcohPseudofunctor_ofObj_hom_hom]
  exact Scheme.Modules.pullbackComp_pullbackCongr_unit_comp_pullbackObjUnitIso
    q (d i) (d j) a b ha hb


private lemma descIsoToUnit_comm {W A B : Scheme.{u}} (a : W ⟶ A) (b : W ⟶ B)
    {N : A.Modules} {P : B.Modules} {U : A.Modules} {V : B.Modules}
    (e : N ≅ 𝟙_ A.Modules) (e' : P ≅ 𝟙_ B.Modules)
    (u : U ≅ 𝟙_ A.Modules) (v : V ≅ 𝟙_ B.Modules)
    (x : (Scheme.Modules.pullback a).obj N ⟶ (Scheme.Modules.pullback b).obj P)
    (y : (Scheme.Modules.pullback a).obj U ⟶ (Scheme.Modules.pullback b).obj V)
    (hx : x ≫ (Scheme.Modules.pullback b).map e'.hom ≫ (Scheme.Modules.pullbackObjUnitIso b).hom =
      (Scheme.Modules.pullback a).map e.hom ≫ (Scheme.Modules.pullbackObjUnitIso a).hom)
    (hy : y ≫ (Scheme.Modules.pullback b).map v.hom ≫ (Scheme.Modules.pullbackObjUnitIso b).hom =
      (Scheme.Modules.pullback a).map u.hom ≫ (Scheme.Modules.pullbackObjUnitIso a).hom) :
    (Scheme.Modules.pullback a).map (e ≪≫ u.symm).hom ≫ y =
      x ≫ (Scheme.Modules.pullback b).map (e' ≪≫ v.symm).hom := by
  apply (cancel_mono ((Scheme.Modules.pullback b).mapIso v ≪≫
    Scheme.Modules.pullbackObjUnitIso b).hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, hy, Iso.inv_hom_id_map_assoc]
  exact hx.symm

/-- Compatible trivializations identify descent data with the descent data of the
structure sheaf. -/
def descentIsoToUnit (D : qcohPseudofunctor.DescentData d)
    (e : ∀ i, (D.obj i).obj ≅ 𝟙_ (Y i).Modules)
    (he : ∀ ⦃W : Scheme.{u}⦄ (q : W ⟶ Z) ⦃i j : ι⦄
      (a : W ⟶ Y i) (b : W ⟶ Y j) (ha : a ≫ d i = q) (hb : b ≫ d j = q),
      (D.hom q a b ha hb).hom ≫ (Scheme.Modules.pullback b).map (e j).hom ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom =
      (Scheme.Modules.pullback a).map (e i).hom ≫ (Scheme.Modules.pullbackObjUnitIso a).hom) :
    D ≅ (qcohPseudofunctor.toDescentData d).obj (qcohUnit Z) :=
  DescentData.isoMk
    (fun i ↦ ObjectProperty.isoMk _ (e i ≪≫ (Scheme.Modules.pullbackObjUnitIso (d i)).symm))
    (fun W q i j a b ha hb ↦ by
      apply ObjectProperty.hom_ext
      exact descIsoToUnit_comm a b (e i) (e j)
        (Scheme.Modules.pullbackObjUnitIso (d i)) (Scheme.Modules.pullbackObjUnitIso (d j))
        (D.hom q a b ha hb).hom _ (he q a b ha hb) (qcohUnit_descent_hom_comp d q a b ha hb))

/-- The local component of the isomorphism to the unit is the specified trivialization
followed by the inverse pullback unit comparison. -/
@[simp]
theorem descentIsoToUnit_hom_hom (D : qcohPseudofunctor.DescentData d)
    (e : ∀ i, (D.obj i).obj ≅ 𝟙_ (Y i).Modules) (he) (i : ι) :
    ((descentIsoToUnit d D e he).hom.hom i).hom =
      (e i ≪≫ (Scheme.Modules.pullbackObjUnitIso (d i)).symm).hom :=
  (rfl)

/-- Glue a trivialization of the descent datum of a quasi-coherent module over an
fpqc covering family. -/
def glueTrivialization (hd : Sieve.ofArrows Y d ∈ Scheme.fpqcTopology Z)
    (M : qcohPseudofunctor.obj (.mk (op Z)))
    (e : (qcohPseudofunctor.toDescentData d).obj M ≅
      (qcohPseudofunctor.toDescentData d).obj (qcohUnit Z)) : M.obj ≅ 𝟙_ Z.Modules :=
  (SheafOfModules.isQuasicoherent Z.ringCatSheaf).ι.mapIso
    ((qcohPseudofunctor.fullyFaithfulToDescentData d hd).preimageIso e)

/-- Pulling back a glued trivialization recovers the corresponding descent component. -/
@[simp]
theorem pullback_map_glueTrivialization_hom (hd : Sieve.ofArrows Y d ∈ Scheme.fpqcTopology Z)
    (M : qcohPseudofunctor.obj (.mk (op Z)))
    (e : (qcohPseudofunctor.toDescentData d).obj M ≅
      (qcohPseudofunctor.toDescentData d).obj (qcohUnit Z)) (i : ι) :
    (Scheme.Modules.pullback (d i)).map (glueTrivialization d hd M e).hom =
      (e.hom.hom i).hom := by
  let hF := qcohPseudofunctor.fullyFaithfulToDescentData d hd
  exact (qcohPseudofunctor_map_toFunctor_map_hom (d i).op.toLoc (hF.preimage e.hom)).symm.trans
    (congrArg InducedCategory.Hom.hom
      (Pseudofunctor.DescentData.toDescentData_preimage_hom hF e.hom i))

end TauCeti.AlgebraicGeometry.Descent
