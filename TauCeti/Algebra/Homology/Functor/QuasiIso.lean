/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Objectwise quasi-isomorphisms of diagrams of complexes

A morphism `α : G ⟶ H` of diagrams of homological complexes `G H : J ⥤ HomologicalComplex C c`
induces an isomorphism of the diagrams of homology objects in degree `i` exactly when each of its
components is a quasi-isomorphism in degree `i`
(`CategoryTheory.NatTrans.isIso_whiskerRight_homologyFunctor_iff`), because natural isomorphisms
are detected objectwise.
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
