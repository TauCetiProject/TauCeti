/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Zariski
public import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Gluing a line bundle on two open subschemes

Two line bundles on an open cover with two members glue from any isomorphism on the overlap.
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

/-- Glue two line bundles along an isomorphism on the intersection of a two-member open cover. -/
theorem exists_glue_of_pair [IsOpenImmersion f] [IsOpenImmersion g]
    (H : IsPullback a b f g)
    (hf : Sieve.ofTwoArrows f g ∈ Scheme.zariskiTopology S)
    (L : InvertibleSheaf U) (M : InvertibleSheaf V)
    (e : (Scheme.Modules.pullback a).obj L.obj ≅ (Scheme.Modules.pullback b).obj M.obj) :
    ∃ (P : InvertibleSheaf S)
      (s : (Scheme.Modules.pullback f).obj P.obj ≅ L.obj)
      (t : (Scheme.Modules.pullback g).obj P.obj ≅ M.obj),
      (Scheme.Modules.pullback a).map s.hom ≫ e.hom =
        (Scheme.Modules.pullbackCompIsoOfCommSq H.toCommSq).hom.app P.obj ≫
          (Scheme.Modules.pullback b).map t.hom := by
  let cover : ∀ j, pairFunction U V j ⟶ S := fun j ↦ WalkingPair.casesOn j f g
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor cover hf
  let L' : QuasicoherentSheaf U := ⟨L.obj, inferInstance⟩
  let M' : QuasicoherentSheaf V := ⟨M.obj, inferInstance⟩
  let e' : (qcohPseudofunctor.map a.op.toLoc).toFunctor.obj L' ≅
      (qcohPseudofunctor.map b.op.toLoc).toFunctor.obj M' :=
    ObjectProperty.isoMk _ e
  obtain ⟨P, s, t, hs⟩ := exists_obj_ofPair H L' M' (F := qcohPseudofunctor) e'
  let P' : QuasicoherentSheaf S := P
  let s' := (ObjectProperty.ι _).mapIso s
  let t' := (ObjectProperty.ι _).mapIso t
  have hP : SheafOfModules.isInvertible S P'.obj := by
    refine (SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology
      cover (Scheme.zariskiTopology_le_fpqcTopology S hf) P'.obj).2 ?_
    intro j
    cases j
    · exact (SheafOfModules.isInvertible U).prop_of_iso s'.symm L.property
    · exact (SheafOfModules.isInvertible V).prop_of_iso t'.symm M.property
  refine ⟨⟨P'.obj, hP⟩, s', t', ?_⟩
  have h := congrArg (fun z ↦ z.hom) hs
  -- Read the compatibility equation in the underlying module category.
  change (Scheme.Modules.pullback a).map s'.hom ≫ e.hom =
    (((qcohPseudofunctor.toDescentData cover).obj P').hom
      (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm).hom ≫
    (Scheme.Modules.pullback b).map t'.hom at h
  have transition := qcohPseudofunctor_toDescentData_obj_hom cover (i := left) (j := right)
    (a := a) (b := b) H.toCommSq P'
  exact h.trans (congrArg (· ≫ (Scheme.Modules.pullback b).map t'.hom) transition)

/-- Compatible local isomorphisms on a cover by two open subschemes give a global line-bundle
isomorphism. -/
theorem nonempty_iso_of_pair [IsOpenImmersion f] [IsOpenImmersion g]
    (H : IsPullback a b f g)
    (hf : Sieve.ofTwoArrows f g ∈ Scheme.zariskiTopology S)
    (P Q : InvertibleSheaf S)
    (s : (Scheme.Modules.pullback f).obj P.obj ≅ (Scheme.Modules.pullback f).obj Q.obj)
    (t : (Scheme.Modules.pullback g).obj P.obj ≅ (Scheme.Modules.pullback g).obj Q.obj)
    (hs : (Scheme.Modules.pullback a).map s.hom ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq H.toCommSq).hom.app Q.obj =
        (Scheme.Modules.pullbackCompIsoOfCommSq H.toCommSq).hom.app P.obj ≫
          (Scheme.Modules.pullback b).map t.hom) :
    Nonempty (P.obj ≅ Q.obj) := by
  let cover : ∀ j, pairFunction U V j ⟶ S := fun j ↦ WalkingPair.casesOn j f g
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor cover hf
  let F := qcohPseudofunctor.toDescentData cover
  let P' : QuasicoherentSheaf S := ⟨P.obj, inferInstance⟩
  let Q' : QuasicoherentSheaf S := ⟨Q.obj, inferInstance⟩
  let e : ∀ j, (F.obj P').obj j ≅ (F.obj Q').obj j
    | left => ObjectProperty.isoMk _ s
    | right => ObjectProperty.isoMk _ t
  let iso : F.obj P' ≅ F.obj Q' := isoMkOfPair H e (by
    apply ObjectProperty.hom_ext
    -- Forget the quasi-coherent structure before applying the overlap equation.
    change (Scheme.Modules.pullback a).map s.hom ≫
        ((F.obj Q').hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm).hom =
      ((F.obj P').hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm).hom ≫
        (Scheme.Modules.pullback b).map t.hom
    have transition (M : QuasicoherentSheaf S) :=
      qcohPseudofunctor_toDescentData_obj_hom cover (i := left) (j := right) (a := a) (b := b)
        H.toCommSq M
    exact (congrArg ((Scheme.Modules.pullback a).map s.hom ≫ ·) (transition Q')).trans
      (hs.trans (congrArg (· ≫ (Scheme.Modules.pullback b).map t.hom) (transition P')).symm))
  exact ⟨(ObjectProperty.ι (SheafOfModules.isQuasicoherent S.ringCatSheaf)).mapIso
    (F.preimageIso iso)⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
