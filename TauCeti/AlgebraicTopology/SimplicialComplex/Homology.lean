/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Ordered simplicial homology as cycles modulo boundaries

This file provides the concrete kernel-modulo-image model of the homology of an ordered
simplicial chain complex.  It is independent of a chosen finite complex or coefficient ring.

## Main definitions

* `TauCeti.orderedSimplicialCycles`: ordered simplicial cycles in a positive degree.
* `TauCeti.orderedSimplicialBoundaries`: boundaries inside those cycles.
* `TauCeti.orderedSimplicialHomologyEquivCyclesQuotient`: the canonical linear equivalence from
  the native homology object to cycles modulo boundaries.
* `TauCeti.orderedSimplicialHomologyClass`: the native homology class represented by a cycle.
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe u v

namespace TauCeti

variable {ι : Type u} [LinearOrder ι] (K : _root_.AbstractSimplicialComplex ι)
  (R : Type v) [CommRing R]

/-- Ordered simplicial cycles in degree `n + 1`. -/
abbrev orderedSimplicialCycles (n : ℕ) :
    Submodule R (OrderedSimplicialChain K R (n + 1)) :=
  LinearMap.ker (OrderedSimplicialChain.boundary R n)

/-- Ordered simplicial boundaries in degree `n + 1`, regarded as a submodule of cycles. -/
abbrev orderedSimplicialBoundaries (n : ℕ) :
    Submodule R (orderedSimplicialCycles K R n) :=
  LinearMap.range ((OrderedSimplicialChain.boundary R (n + 1)).codRestrict
    (orderedSimplicialCycles K R n) fun y ↦ by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
        OrderedSimplicialChain.boundary_boundary]
      rfl)

private abbrev orderedSimplicialShortComplex (n : ℕ) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk
    (ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := K) R (n + 1)))
    (ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := K) R n)) (by
      rw [← ModuleCat.ofHom_comp, OrderedSimplicialChain.boundary_boundary]
      rfl)

private def orderedSimplicialShortComplexIso (n : ℕ) :
    (orderedSimplicialChainComplex K R).sc' (n + 2) (n + 1) n ≅
      orderedSimplicialShortComplex K R n :=
  ShortComplex.isoMk (eqToIso (orderedSimplicialChainComplex_X R (n + 2)))
    (eqToIso (orderedSimplicialChainComplex_X R (n + 1)))
    (eqToIso (orderedSimplicialChainComplex_X R n)) (by
      simp [orderedSimplicialShortComplex]) (by simp [orderedSimplicialShortComplex])

private theorem range_orderedSimplicialShortComplex_toCycles (n : ℕ) :
    LinearMap.range (orderedSimplicialShortComplex K R n).moduleCatToCycles =
      orderedSimplicialBoundaries K R n := by
  rfl

/-- Cycles inherit their additive group structure from the ordered chain module. -/
local instance (n : ℕ) : AddCommGroup ↥(orderedSimplicialCycles K R n) := inferInstance

/-- **Ordered simplicial homology is cycles modulo boundaries.** -/
noncomputable def orderedSimplicialHomologyEquivCyclesQuotient (n : ℕ) :
    (orderedSimplicialChainComplex K R).homology (n + 1) ≃ₗ[R]
      ↥(orderedSimplicialCycles K R n) ⧸ orderedSimplicialBoundaries K R n :=
  (((orderedSimplicialChainComplex K R).homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (orderedSimplicialShortComplexIso K R n) ≪≫
      (orderedSimplicialShortComplex K R n).moduleCatHomologyIso).toLinearEquiv).trans
        (Submodule.quotEquivOfEq _ _ (range_orderedSimplicialShortComplex_toCycles K R n))

/-- The native homology class represented by an ordered simplicial cycle in degree `n + 1`. -/
noncomputable def orderedSimplicialHomologyClass (n : ℕ)
    (z : orderedSimplicialCycles K R n) :
    (orderedSimplicialChainComplex K R).homology (n + 1) :=
  (orderedSimplicialHomologyEquivCyclesQuotient K R n).symm
    (Submodule.Quotient.mk z)

/-- Under the cycles-modulo-boundaries model, a represented homology class is its quotient
class. -/
@[simp] theorem orderedSimplicialHomologyEquivCyclesQuotient_homologyClass (n : ℕ)
    (z : orderedSimplicialCycles K R n) :
    orderedSimplicialHomologyEquivCyclesQuotient K R n
        (orderedSimplicialHomologyClass K R n z) = Submodule.Quotient.mk z := by
  simp [orderedSimplicialHomologyClass]

end TauCeti
