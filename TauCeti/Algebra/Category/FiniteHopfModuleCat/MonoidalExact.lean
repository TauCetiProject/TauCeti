/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Exact
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal
public import TauCeti.Algebra.Category.HopfModuleCat.Exact

/-!
# Exact tensoring in the native finite bialgebra-module category

Tensoring on either side over a field preserves the genuine conflations of the
native finite H-module exact structure. The tensor objects and maps keep the action
through the coproduct. The native inclusion detects short exactness. Its strong monoidal
tensorator
identifies the tensor sequences with the ambient bialgebra-module tensor sequences,
whose exactness is already available in HopfModuleCat.
No antipode, semisimplicity or splitting assumption is needed.
EGNO, Tensor Categories (2015), printed page 72, Lemma 4.5.1 and Definition 4.5.2,
uses exact tensor functors for the Grothendieck-ring relation in formula 4.7.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.FiniteHopfModuleCat

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Bialgebra k H]

/-- Left tensoring preserves genuine native finite-module conflations over a field. -/
theorem isConflationExact_tensorLeft (M : FiniteHopfModuleCat k H) :
    (exactStructure k H).IsConflationExact (exactStructure k H) (tensorLeft M) where
  map_conflation {S} hS := by
    let F := toHopfModuleCat k H
    have h := (exactStructure_conflation_iff k H S).mp hS
    have ht := HopfModuleCat.shortExact_map_tensorLeft h (F.obj M)
    apply (exactStructure_conflation_iff k H _).mpr
    exact ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (Functor.Monoidal.μIso F M S.X₁)
        (Functor.Monoidal.μIso F M S.X₂) (Functor.Monoidal.μIso F M S.X₃)
        (Functor.LaxMonoidal.μ_natural_right F M S.f).symm
        (Functor.LaxMonoidal.μ_natural_right F M S.g).symm) ht

/-- Right tensoring preserves genuine native finite-module conflations over a field. -/
theorem isConflationExact_tensorRight (M : FiniteHopfModuleCat k H) :
    (exactStructure k H).IsConflationExact (exactStructure k H) (tensorRight M) where
  map_conflation {S} hS := by
    let F := toHopfModuleCat k H
    have h := (exactStructure_conflation_iff k H S).mp hS
    have ht := HopfModuleCat.shortExact_map_tensorRight h (F.obj M)
    apply (exactStructure_conflation_iff k H _).mpr
    exact ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (Functor.Monoidal.μIso F S.X₁ M)
        (Functor.Monoidal.μIso F S.X₂ M) (Functor.Monoidal.μIso F S.X₃ M)
        (Functor.LaxMonoidal.μ_natural_left F S.f M).symm
        (Functor.LaxMonoidal.μ_natural_left F S.g M).symm) ht

end TauCeti.FiniteHopfModuleCat
