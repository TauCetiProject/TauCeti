/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.Sites.Descent.Pair

/-!
# Gluing a line bundle on an fpqc cover by two subobjects

Two line bundles on an fpqc cover by monomorphisms glue from any isomorphism on the overlap.
The resulting local isomorphisms recover the prescribed gluing map.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite WalkingPair
open Scheme.Modules Pseudofunctor.DescentData
open Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open Descent

variable {S U V W : Scheme.{u}} {f : U ⟶ S} {g : V ⟶ S} {a : W ⟶ U} {b : W ⟶ V}

/-- Glue two line bundles along the overlap of an fpqc cover by two monomorphisms. -/
theorem exists_glue_of_pair [Mono f] [Mono g]
    (H : IsPullback a b f g)
    (hf : Sieve.ofTwoArrows f g ∈ Scheme.fpqcTopology S)
    (L : InvertibleSheaf U) (M : InvertibleSheaf V)
    (e : (Scheme.Modules.pullback a).obj L.obj ≅ (Scheme.Modules.pullback b).obj M.obj) :
    ∃ (P : InvertibleSheaf S)
      (s : (Scheme.Modules.pullback f).obj P.obj ≅ L.obj)
      (t : (Scheme.Modules.pullback g).obj P.obj ≅ M.obj),
      (Scheme.Modules.pullback a).map s.hom ≫ e.hom =
        (Scheme.Modules.pullbackCompIsoOfCommSq H.toCommSq).hom.app P.obj ≫
          (Scheme.Modules.pullback b).map t.hom := by
  let L' : QuasicoherentSheaf U := ⟨L.obj, inferInstance⟩
  let M' : QuasicoherentSheaf V := ⟨M.obj, inferInstance⟩
  let e' : (qcohPseudofunctor.map a.op.toLoc).toFunctor.obj L' ≅
      (qcohPseudofunctor.map b.op.toLoc).toFunctor.obj M' :=
    ObjectProperty.isoMk _ e
  have hl := ofPair_obj_left (F := qcohPseudofunctor) H L' M' e'
  have hr := ofPair_obj_right (F := qcohPseudofunctor) H L' M' e'
  obtain ⟨P, ⟨eP⟩⟩ := exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology (pairArrows f g) hf
    (ofPair H L' M' e') (by
      intro j
      cases j
      · exact (congrArg (fun Q : QuasicoherentSheaf U ↦
          SheafOfModules.isInvertible U Q.obj) hl).mpr L.property
      · exact (congrArg (fun Q : QuasicoherentSheaf V ↦
          SheafOfModules.isInvertible V Q.obj) hr).mpr M.property)
  let P' := (InvertibleSheaf.toQuasicoherent S).obj P
  let s := isoApp eP left ≪≫ eqToIso hl
  let t := isoApp eP right ≪≫ eqToIso hr
  let s' := (ObjectProperty.ι _).mapIso s
  let t' := (ObjectProperty.ι _).mapIso t
  refine ⟨P, s', t', ?_⟩
  have h := isoApp_hom_comm eP (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm
  have overlap := ofPair_hom_left_right (F := qcohPseudofunctor) H L' M' e'
    (a ≫ f) rfl H.w.symm
  let F := (qcohPseudofunctor.map a.op.toLoc).toFunctor
  let G := (qcohPseudofunctor.map b.op.toLoc).toFunctor
  let c := ((qcohPseudofunctor.toDescentData (pairArrows f g)).obj P').hom (a ≫ f)
    (i₁ := left) (i₂ := right) a b rfl H.w.symm
  have transport := eqToHom_conjugate_vertical_square_iff_horizontal_square rfl
    (congrArg F.obj hl.symm) (congrArg G.obj hr.symm) rfl
    (F.map (isoApp eP left).hom) (G.map (isoApp eP right).hom) e'.hom c
  simp only [eqToHom_refl, Category.id_comp, Category.assoc] at transport
  have hAdjusted := transport.mp ((congrArg (_ ≫ ·) overlap.symm).trans h)
  rw [← eqToHom_map F hl, ← eqToHom_map G hr, ← Category.assoc (F.map (isoApp eP left).hom),
    ← F.map_comp (isoApp eP left).hom (eqToHom hl),
    ← G.map_comp (isoApp eP right).hom (eqToHom hr)] at hAdjusted
  exact (qcohPseudofunctor_toDescentData_obj_hom_comp_iff (pairArrows f g)
    (i := left) (j := right) H.toCommSq P' s.hom t.hom e'.hom).mp hAdjusted

end TauCeti.AlgebraicGeometry.InvertibleSheaf
