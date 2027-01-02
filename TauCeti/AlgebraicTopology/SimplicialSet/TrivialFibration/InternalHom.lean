/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

/-!
# Comparing lifts of a diagram along a trivial fibration

Postcomposition with a trivial fibration is a trivial fibration of internal homs, by
the tensor–hom adjunction. Hence two lifts of the same diagram give isomorphic objects
of the homotopy category of the internal hom, even for a target that is an arbitrary
simplicial set.
-/

open CategoryTheory MorphismProperty

universe u

namespace SSet.HomotopyCategory

/-- Two maps that agree after postcomposition with a trivial fibration are isomorphic
in the homotopy category of the internal hom. -/
public lemma nonempty_iso_mk_ihom_of_rlp_monomorphisms {A X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) {a b : A ⟶ X} (h : a ≫ p = b ≫ p) :
    Nonempty (mk ((ihomObj₀Equiv A X).symm a) ≅ mk ((ihomObj₀Equiv A X).symm b)) := by
  refine nonempty_iso_mk_of_rlp_monomorphisms (q := (ihom A).map p) ?_ ?_
  · intro _ _ i (_ : Mono i)
    exact ((ihom.adjunction A).hasLiftingProperty_iff i p).1 (hp _ (monomorphisms.infer_property _))
  · apply (ihomObj₀Equiv A Y).injective
    simpa using h

end SSet.HomotopyCategory
