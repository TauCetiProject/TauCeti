/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Homology of complexes of modules

For a chain complex `K` of modules indexed by `ℕ`, the isomorphisms
`ChainComplex.homologyZeroIsoCokernel` and `ModuleCat.cokernelIsoRangeQuotient` identify the zeroth
homology with the quotient of `K.X 0` by the range of the differential `K.d 1 0`. This file computes
the identification on classes of cycles.

## Main results

* `ChainComplex.cokernelIsoRangeQuotient_homologyZeroIsoCokernel_homologyπ`: the class of a cycle
  `z` of degree zero corresponds to the class of `z` in the quotient.
-/

public section

open CategoryTheory

universe u v

namespace ChainComplex

variable {R : Type u} [Ring R]

/-- For a chain complex of modules, the identification of the zeroth homology with the quotient by
the range of the first differential sends the class of a cycle to its class in the quotient. -/
@[simp]
theorem cokernelIsoRangeQuotient_homologyZeroIsoCokernel_homologyπ
    (K : ChainComplex (ModuleCat.{v} R) ℕ) (z : K.cycles 0) :
    (ModuleCat.cokernelIsoRangeQuotient (K.d 1 0)).hom
        (K.homologyZeroIsoCokernel.hom (K.homologyπ 0 z)) =
      Submodule.Quotient.mk (p := LinearMap.range (K.d 1 0).hom) (K.iCycles 0 z) := by
  rw [← ModuleCat.comp_apply (K.homologyπ 0), homologyπ_comp_homologyZeroIsoCokernel_hom,
    ModuleCat.comp_apply, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom_apply]

end ChainComplex
