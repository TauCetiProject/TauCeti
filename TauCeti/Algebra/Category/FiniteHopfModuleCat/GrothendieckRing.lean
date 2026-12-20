/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.MonoidalExact
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Exact

/-!
# The native finite bialgebra-module exact structure is monoidal

The native exact structure has a biexact tensor product. Its existing ExactK0
therefore carries the canonical tensor ring structure, with the class of an actual
tensor product as multiplication and the class of the counit module as unit.
The existing split-to-exact comparison is the canonical ring homomorphism.
This installs the required native exact-category instance without a new group,
ring presentation, tensor product or generic splitting hypothesis.
EGNO, Tensor Categories (2015), printed page 72, Definition 4.5.2 and formula 4.7,
records the tensor multiplication on actual exact classes.
-/

public noncomputable section

namespace TauCeti.FiniteHopfModuleCat

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Bialgebra k H]

/-- The native finite bialgebra-module exact structure has a biexact tensor product. -/
instance exactStructure_isMonoidal : (exactStructure k H).IsMonoidal where
  isConflationExact_tensorLeft := isConflationExact_tensorLeft k H
  isConflationExact_tensorRight := isConflationExact_tensorRight k H

end TauCeti.FiniteHopfModuleCat
