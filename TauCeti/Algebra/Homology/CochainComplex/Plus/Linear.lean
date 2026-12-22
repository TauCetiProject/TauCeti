/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.Linear

/-!
# Linearity of induced functors on bounded below cochain complexes

A linear functor preserving zero morphisms induces a linear functor on bounded below
cochain complexes: it sends each scalar multiple of a chain map to the scalar multiple
of its image.
-/

public section

namespace CategoryTheory.Functor

variable (R : Type*) [Semiring R]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
  (F : C ⥤ D) [F.Linear R]

/-- A linear functor preserving zero morphisms induces a linear functor on bounded below
cochain complexes. -/
instance mapCochainComplexPlus_linear [F.PreservesZeroMorphisms] :
    F.mapCochainComplexPlus.Linear R where
  map_smul f r := by
    apply (CochainComplex.Plus.ι D).map_injective
    ext i
    exact F.map_smul r (f.hom.f i)

end CategoryTheory.Functor
