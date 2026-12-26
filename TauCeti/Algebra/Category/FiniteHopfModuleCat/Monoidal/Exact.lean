/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Exact
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.Exact

/-!
# Exact tensoring in the native finite bialgebra-module category

Tensoring on either side over a field preserves the genuine conflations of the
native finite H-module exact structure. The tensor objects and maps keep the action
through the coproduct. The native inclusion preserves and reflects conflations and is
strong monoidal, so the general transfer theorem applies to the ambient tensor exactness
already available in HopfModuleCat. The instance lives alongside the finite monoidal
structure and requires no Grothendieck-group machinery.
No antipode, semisimplicity or splitting assumption is needed.
EGNO, Tensor Categories (2015), printed page 72, Lemma 4.5.1 and Definition 4.5.2,
uses exact tensor functors for the Grothendieck-ring relation in formula 4.7.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.FiniteHopfModuleCat

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Bialgebra k H]

/-- The native finite bialgebra-module exact structure has a biexact tensor product. -/
instance exactStructure_isMonoidal : (exactStructure k H).IsMonoidal :=
  ExactStructure.isMonoidal_of_preserves_reflects (exactStructure k H)
    (ExactStructure.abelian (HopfModuleCat k H)) (toHopfModuleCat k H)
    { map_conflation := fun {S} hS ↦
        (ExactStructure.abelian_conflation _).mpr
          ((exactStructure_conflation_iff k H S).mp hS) }
    { reflects_conflation := fun {S} hS ↦
        (exactStructure_conflation_iff k H S).mpr
          ((ExactStructure.abelian_conflation _).mp hS) }

end TauCeti.FiniteHopfModuleCat
