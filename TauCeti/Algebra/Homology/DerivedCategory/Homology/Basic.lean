/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Maps on homology in the derived category

Two chain maps induce the same map on homology in a degree exactly when their images in the derived
category do (`DerivedCategory.homologyFunctor_map_Q_map_eq_iff`). So they induce the same map on
homology if they represent the same derived morphism (`DerivedCategory.homologyMap_eq_of_Q_map_eq`).
-/

public section

open CategoryTheory HomologicalComplex

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Two chain maps induce the same map on homology in degree `n` exactly when their images in the
derived category do. -/
@[simp]
lemma homologyFunctor_map_Q_map_eq_iff {P M : CochainComplex C ℤ} (f g : P ⟶ M) (n : ℤ) :
    (homologyFunctor C n).map (Q.map f) = (homologyFunctor C n).map (Q.map g) ↔
      homologyMap f n = homologyMap g n :=
  -- `(homologyFunctor C n).map (Q.map f)` is `(Q ⋙ homologyFunctor C n).map f` by definition, and
  -- `homologyMap f n` is `(HomologicalComplex.homologyFunctor _ _ n).map f`.
  Functor.map_eq_map_iff_of_iso (homologyFunctorFactors C n) (f := f) (g := g)

/-- Chain maps that agree in the derived category induce the same maps on homology. -/
lemma homologyMap_eq_of_Q_map_eq {P M : CochainComplex C ℤ} {f g : P ⟶ M}
    (h : Q.map f = Q.map g) (n : ℤ) : homologyMap f n = homologyMap g n :=
  (homologyFunctor_map_Q_map_eq_iff f g n).1 (by rw [h])

end DerivedCategory
