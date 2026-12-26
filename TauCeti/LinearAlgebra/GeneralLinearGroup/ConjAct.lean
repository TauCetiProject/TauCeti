/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# The conjugation action of the units of an endomorphism ring

The units of the endomorphism ring of a module `V` act on this ring by conjugation. They are the
linear automorphisms of `V`. This file proves that the action is conjugation by the corresponding
linear automorphism.

## Main results

* `ConjAct.units_smul_eq_conjAlgEquiv`: the comparison of the two conjugations.
-/

public section

namespace ConjAct

variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Conjugation of an endomorphism by a unit `u` of the endomorphism ring is conjugation by the
linear automorphism of `u`. -/
theorem units_smul_eq_conjAlgEquiv (u : ConjAct (Module.End k V)ˣ) (f : Module.End k V) :
    u • f = (LinearMap.GeneralLinearGroup.generalLinearEquiv k V u.ofConjAct).conjAlgEquiv k f := by
  have h (v : V) : ((u.ofConjAct⁻¹ : (Module.End k V)ˣ) : Module.End k V) v =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V u.ofConjAct).symm v := by
    rw [← LinearEquiv.coe_inv, ← map_inv (LinearMap.GeneralLinearGroup.generalLinearEquiv k V),
      LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]
  rw [ConjAct.units_smul_def]
  ext v
  simp [LinearEquiv.conjAlgEquiv_apply, h]

end ConjAct
