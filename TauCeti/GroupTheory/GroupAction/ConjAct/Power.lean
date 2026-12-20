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
* `ConjAct.orbitsEquivConjClasses`: the orbits of the conjugation action are the conjugacy classes.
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

/-- The orbits of the conjugation action of `G` on itself are the conjugacy classes. -/
def orbitsEquivConjClasses : MulAction.orbitRel.Quotient (ConjAct G) G ≃ ConjClasses G :=
  Quotient.congrRight fun a b ↦ by
    rw [orbitRel_conjAct, ← ConjClasses.mk_eq_mk_iff_isConj]
    -- a conjugacy class is by definition a class of the setoid `IsConj.setoid G`
    exact Quotient.eq

@[simp]
theorem orbitsEquivConjClasses_mk (x : G) :
    orbitsEquivConjClasses G (Quotient.mk (MulAction.orbitRel (ConjAct G) G) x) =
      ConjClasses.mk x :=
  (rfl)

/-- The orbits of the conjugation action that the `n`-th power map fixes are the conjugacy classes
`C` with `C ^ n = C`. -/
def fixedOrbitsEquivConjClasses :
    {ω : MulAction.orbitRel.Quotient (ConjAct G) G // (powHom G n).orbitRelQuotientMap ω = ω} ≃
      {C : ConjClasses G // C ^ n = C} :=
  (orbitsEquivConjClasses G).subtypeEquiv fun ω ↦ by
    rw [← (orbitsEquivConjClasses G).apply_eq_iff_eq]
    induction ω using Quotient.inductionOn with
    | h x => simp [ConjClasses.mk_pow]

@[simp]
theorem coe_fixedOrbitsEquivConjClasses_apply
    (ω : {ω : MulAction.orbitRel.Quotient (ConjAct G) G //
      (powHom G n).orbitRelQuotientMap ω = ω}) :
    (fixedOrbitsEquivConjClasses G n ω : ConjClasses G) = orbitsEquivConjClasses G ω :=
  (rfl)

end ConjAct
