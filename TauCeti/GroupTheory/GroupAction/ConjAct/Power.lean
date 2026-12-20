/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.Algebra.Group.Conj
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# The power map and the conjugation action

The map `x ↦ x ^ n` of a group is equivariant for conjugation. The orbits of the conjugation action
are the conjugacy classes, and the map that `x ↦ x ^ n` induces on them is the power `C ↦ C ^ n` of
conjugacy classes.

## Main declarations

* `ConjAct.powHom`: the power map as an equivariant map.
* `ConjAct.fixedOrbitsEquivConjClasses`: the orbits that the power map fixes are the conjugacy
  classes `C` with `C ^ n = C`.
-/

public section

namespace ConjAct

variable (G : Type*) [Group G] (n : ℕ)

/-- The power map of a group is equivariant for conjugation. -/
def powHom : G →[ConjAct G] G where
  toFun x := x ^ n
  map_smul' g x := (smul_pow' g x n).symm

@[simp]
theorem powHom_apply (x : G) : powHom G n x = x ^ n :=
  (rfl)

/-- The orbits of the conjugation action that the `n`-th power map fixes are the conjugacy classes
`C` with `C ^ n = C`. -/
def fixedOrbitsEquivConjClasses :
    {ω : MulAction.orbitRel.Quotient (ConjAct G) G // (powHom G n).orbitRelQuotientMap ω = ω} ≃
      {C : ConjClasses G // C ^ n = C} :=
  (Quotient.congr (Equiv.refl G) fun a b ↦ by
    rw [orbitRel_conjAct, Equiv.refl_apply, Equiv.refl_apply, ← ConjClasses.mk_eq_mk_iff_isConj]
    exact Quotient.eq).subtypeEquiv fun ω ↦ by
    induction ω using Quotient.inductionOn with
    | h x =>
      rw [MulActionHom.orbitRelQuotientMap_mk, powHom_apply, Quotient.congr_mk, Equiv.refl_apply,
        ConjClasses.quotient_mk_eq_mk, ConjClasses.mk_pow, ConjClasses.mk_eq_mk_iff_isConj]
      exact mk_eq_mk_iff_isConj

@[simp]
theorem coe_fixedOrbitsEquivConjClasses_mk (x : G)
    (h : (powHom G n).orbitRelQuotientMap (Quotient.mk (MulAction.orbitRel (ConjAct G) G) x) =
      Quotient.mk (MulAction.orbitRel (ConjAct G) G) x) :
    (fixedOrbitsEquivConjClasses G n ⟨Quotient.mk _ x, h⟩ : ConjClasses G) = ConjClasses.mk x :=
  (rfl)

end ConjAct
