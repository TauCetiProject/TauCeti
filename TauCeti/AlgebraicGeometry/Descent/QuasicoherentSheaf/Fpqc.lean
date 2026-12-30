/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu, The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.CategoryTheory.Sites.Descent.IsStack

import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Affine
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Zariski
import TauCeti.AlgebraicGeometry.Sites.StackQuasiCompact
import TauCeti.CategoryTheory.Sites.Descent.Pair
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Fpqc descent of quasi-coherent modules

The pseudofunctor of quasi-coherent modules is a stack for the fpqc topology. Thus its canonical
functor to descent data along any fpqc covering family is an equivalence of categories, by
`CategoryTheory.Pseudofunctor.isEquivalence_toDescentData`.

The proof uses `TauCeti.AlgebraicGeometry.isStack_propQCTopology_iff` to reduce to Zariski
descent and faithfully flat descent between affine schemes, both established in the preceding
modules.

## Main declarations

* `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_isStack_fpqcTopology`: the stack property
  for quasi-coherent modules in the fpqc topology.
* `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_isStack_fppfTopology`: the stack property
  in the coarser fppf topology.
* `TauCeti.AlgebraicGeometry.Descent.exists_quasicoherentSheaf_nonempty_iso_of_mem_fpqcTopology`:
  effective descent for module data with quasi-coherent components along a family generating a
  covering sieve for the fpqc topology.
* `TauCeti.AlgebraicGeometry.Descent.nonempty_iso_of_pair`: gluing isomorphisms on an fpqc cover
  by two monomorphisms.
* `TauCeti.AlgebraicGeometry.Descent.exists_glue_of_pair`: gluing two quasi-coherent sheaves along
  an isomorphism on the overlap of such a cover.

## References

* The Stacks Project, Proposition 35.5.2 (023T), descent of quasi-coherent modules along fpqc
  coverings.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Descent

universe u

/-- Quasi-coherent modules satisfy effective descent for the fpqc topology. -/
instance qcohPseudofunctor_isStack_fpqcTopology :
    qcohPseudofunctor.{u}.IsStack Scheme.fpqcTopology := by
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  rw [Scheme.fpqcTopology_eq_propQCTopology,
    TauCeti.AlgebraicGeometry.isStack_propQCTopology_iff (P := @Flat)]
  refine ⟨ZariskiGlue.isStack_zariskiTopology, fun f hf hs ↦ ?_⟩
  have := hf
  have := hs
  rw [← Presieve.ofArrows_pUnit.{0}, Pseudofunctor.isStackFor_ofArrows_iff]
  exact isEquivalence_toDescentData_specMap f

/-- Quasi-coherent modules satisfy effective descent for the fppf topology, which is coarser than
the fpqc topology. -/
instance qcohPseudofunctor_isStack_fppfTopology :
    qcohPseudofunctor.{u}.IsStack Scheme.fppfTopology :=
  Pseudofunctor.IsStack.of_le Scheme.fppfTopology_le_fpqcTopology

/-- **Effective descent for data of modules.** Suppose the family `f` generates a covering
sieve for the fpqc topology. A descent datum for `modulesPseudofunctor` along `f` with
quasi-coherent components is isomorphic to the canonical datum of a quasi-coherent sheaf. -/
theorem exists_quasicoherentSheaf_nonempty_iso_of_mem_fpqcTopology {ι : Type v} {S : Scheme.{u}}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (D : modulesPseudofunctor.DescentData f)
    (hD : ∀ i, (show (X i).Modules from D.obj i).IsQuasicoherent) :
    ∃ M : QuasicoherentSheaf S,
      Nonempty ((modulesPseudofunctor.toDescentData f).obj M.obj ≅ D) := by
  have := qcohPseudofunctor.isEquivalence_toDescentData f hf
  exact isQuasicoherent.{u}.ι.mem_essImage_comp_toDescentData
    (F := qcohPseudofunctor) f
    (fun _ ↦ ObjectProperty.fullyFaithfulι _) D (fun i ↦ ⟨⟨D.obj i, hD i⟩, ⟨.refl _⟩⟩)

/-- Compatible local isomorphisms of quasi-coherent sheaves on an fpqc cover by two
monomorphisms give a global isomorphism. -/
theorem nonempty_iso_of_pair {S U V W : Scheme.{u}} {f : U ⟶ S} {g : V ⟶ S}
    {a : W ⟶ U} {b : W ⟶ V} [Mono f] [Mono g]
    (H : IsPullback a b f g)
    (hf : Sieve.ofTwoArrows f g ∈ Scheme.fpqcTopology S)
    (P Q : QuasicoherentSheaf S)
    (s : (Scheme.Modules.pullback f).obj P.obj ≅ (Scheme.Modules.pullback f).obj Q.obj)
    (t : (Scheme.Modules.pullback g).obj P.obj ≅ (Scheme.Modules.pullback g).obj Q.obj)
    (hs : (Scheme.Modules.pullback a).map s.hom ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq H.toCommSq).hom.app Q.obj =
        (Scheme.Modules.pullbackCompIsoOfCommSq H.toCommSq).hom.app P.obj ≫
          (Scheme.Modules.pullback b).map t.hom) :
    Nonempty (P ≅ Q) := by
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor (Limits.pairArrows f g) hf
  let F := qcohPseudofunctor.toDescentData (Limits.pairArrows f g)
  let e : ∀ j, (F.obj P).obj j ≅ (F.obj Q).obj j
    | .left => ObjectProperty.isoMk _ s
    | .right => ObjectProperty.isoMk _ t
  have hPair : (qcohPseudofunctor.map a.op.toLoc).toFunctor.map (e .left).hom ≫
      (F.obj Q).hom (a ≫ f) (i₁ := .left) (i₂ := .right) a b rfl H.w.symm =
      (F.obj P).hom (a ≫ f) (i₁ := .left) (i₂ := .right) a b rfl H.w.symm ≫
        (qcohPseudofunctor.map b.op.toLoc).toFunctor.map (e .right).hom := by
    apply (qcohPseudofunctor_toDescentData_obj_hom_comp_iff (Limits.pairArrows f g)
      (i := .left) (j := .right) H.toCommSq P (e .left).hom (e .right).hom _).mpr
    exact (congrArg (_ ≫ ·) (qcohPseudofunctor_toDescentData_obj_hom (Limits.pairArrows f g)
      (i := .left) (j := .right) H.toCommSq Q)).trans hs
  let iso : F.obj P ≅ F.obj Q := Pseudofunctor.DescentData.isoMk e
    (Pseudofunctor.DescentData.comm_of_isPullback_of_pair H (fun j ↦ (e j).hom) hPair)
  exact ⟨F.preimageIso iso⟩

/-- Two quasi-coherent sheaves `L` and `M` on the members of an fpqc cover by two monomorphisms glue
along any isomorphism `e` on the overlap. The glued sheaf `P` comes with isomorphisms `s` and `t`
from its restrictions to `L` and `M`, whose pullbacks to the overlap are compatible with `e`. -/
theorem exists_glue_of_pair {S U V W : Scheme.{u}} {f : U ⟶ S} {g : V ⟶ S}
    {a : W ⟶ U} {b : W ⟶ V} [Mono f] [Mono g]
    (H : IsPullback a b f g)
    (hf : Sieve.ofTwoArrows f g ∈ Scheme.fpqcTopology S)
    (L : QuasicoherentSheaf U) (M : QuasicoherentSheaf V)
    (e : (Scheme.Modules.pullback a).obj L.obj ≅ (Scheme.Modules.pullback b).obj M.obj) :
    ∃ (P : QuasicoherentSheaf S)
      (s : (Scheme.Modules.pullback f).obj P.obj ≅ L.obj)
      (t : (Scheme.Modules.pullback g).obj P.obj ≅ M.obj),
      (Scheme.Modules.pullback a).map s.hom ≫ e.hom =
        (Scheme.Modules.pullbackCompIsoOfCommSq H.toCommSq).hom.app P.obj ≫
          (Scheme.Modules.pullback b).map t.hom := by
  -- The module underlying `(qcohPseudofunctor.map h.op.toLoc).toFunctor.obj E` is
  -- `(Scheme.Modules.pullback h).obj E.obj` by definition
  -- (`qcohPseudofunctor_map_toFunctor_obj_obj`). This is used for `e'`, and for `s` and `t` below.
  let e' : (qcohPseudofunctor.map a.op.toLoc).toFunctor.obj L ≅
      (qcohPseudofunctor.map b.op.toLoc).toFunctor.obj M := ObjectProperty.isoMk _ e
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor (Limits.pairArrows f g) hf
  obtain ⟨P, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage
    (qcohPseudofunctor.toDescentData (Limits.pairArrows f g))
    (Pseudofunctor.DescentData.ofPair H L M e')
  obtain ⟨s, t, h⟩ := Pseudofunctor.DescentData.exists_iso_of_iso_ofPair
    (F := qcohPseudofunctor) H L M e' φ
  exact ⟨P, (QuasicoherentSheaf.toModules U).mapIso s, (QuasicoherentSheaf.toModules V).mapIso t,
    (qcohPseudofunctor_toDescentData_obj_hom_comp_iff (Limits.pairArrows f g)
      (i := .left) (j := .right) H.toCommSq P s.hom t.hom e'.hom).mp h⟩

end TauCeti.AlgebraicGeometry.Descent
