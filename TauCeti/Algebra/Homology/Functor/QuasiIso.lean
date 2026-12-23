/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Retract

/-!
# Quasi-isomorphisms and functors

A morphism `α : G ⟶ H` of diagrams of homological complexes `G H : J ⥤ HomologicalComplex C c`
induces an isomorphism of the diagrams of homology objects in degree `i` exactly when each of its
components is a quasi-isomorphism in degree `i`
(`CategoryTheory.NatTrans.isIso_whiskerRight_homologyFunctor_iff`), because natural isomorphisms
are detected objectwise.

If a functor `L` is a retract of a functor `G`, then `L` turns a chain map into a quasi-isomorphism
in degree `n` whenever `G` does (`CategoryTheory.Retract.quasiIsoAt_map`).
-/

public section

open CategoryTheory

namespace CategoryTheory.NatTrans

variable {J C ι : Type*} [Category* J] [Category* C] [Limits.HasZeroMorphisms C]
  [CategoryWithHomology C] {c : ComplexShape ι} {G H : J ⥤ HomologicalComplex C c}

/-- A morphism of diagrams of complexes induces an isomorphism of the diagrams of homology
objects in degree `i` if and only if it is a quasi-isomorphism in degree `i` at every object. -/
lemma isIso_whiskerRight_homologyFunctor_iff (α : G ⟶ H) (i : ι) :
    IsIso (Functor.whiskerRight α (HomologicalComplex.homologyFunctor C c i)) ↔
      ∀ j, QuasiIsoAt (α.app j) i := by
  simp only [NatTrans.isIso_iff_isIso_app, Functor.whiskerRight_app,
    HomologicalComplex.homologyFunctor_map, quasiIsoAt_iff_isIso_homologyMap]

end CategoryTheory.NatTrans

/-- If a functor `L` is a retract of `G`, then `L` turns every chain map which `G` turns into a
quasi-isomorphism in degree `n` into a quasi-isomorphism in degree `n`. -/
lemma CategoryTheory.Retract.quasiIsoAt_map {C D : Type*} [Category* C] [Category* D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] [CategoryWithHomology D] {L G : C ⥤ D}
    [L.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (r : Retract L G) {ι : Type*}
    {c : ComplexShape ι} {K K' : HomologicalComplex C c} (φ : K ⟶ K') (n : ι)
    [QuasiIsoAt ((G.mapHomologicalComplex c).map φ) n] :
    QuasiIsoAt ((L.mapHomologicalComplex c).map φ) n := by
  let j := NatTrans.mapHomologicalComplex r.i c
  let q := NatTrans.mapHomologicalComplex r.r c
  have hjq (K : HomologicalComplex C c) : j.app K ≫ q.app K = 𝟙 _ := by
    ext i : 1
    exact congr(($(r.retract)).app (K.X i))
  exact quasiIsoAt_of_retract (f' := (G.mapHomologicalComplex c).map φ)
    { i := Arrow.homMk (j.app _) (j.app _) (j.naturality _).symm
      r := Arrow.homMk (q.app _) (q.app _) (q.naturality _).symm
      retract := by ext1 <;> exact hjq _ } n
