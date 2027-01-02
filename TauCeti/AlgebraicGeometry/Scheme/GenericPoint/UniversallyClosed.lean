/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-!
# The generic point under a universally closed morphism

For a universally closed morphism with irreducible source, such as a closed immersion or a proper
morphism, the range is the closure of the image of the generic point
(`AlgebraicGeometry.Scheme.Hom.closure_singleton_apply_genericPoint`). In particular an irreducible
closed subscheme is, as a set, the closure of one point of the ambient scheme.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

/-- The range of a universally closed morphism with irreducible source, such as a closed immersion,
is the closure of the image of the generic point. -/
theorem closure_singleton_apply_genericPoint {W X : Scheme} [IrreducibleSpace W] (i : W ⟶ X)
    [UniversallyClosed i] : closure {i (genericPoint W)} = Set.range i := by
  rw [← Set.image_singleton, i.isClosedMap.closure_image_eq_of_continuous i.continuous,
    (genericPoint_spec W).def, Set.image_univ]

end AlgebraicGeometry.Scheme.Hom
