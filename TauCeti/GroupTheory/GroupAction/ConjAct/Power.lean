/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Conj
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.GroupAction.Hom

/-!
# The power map and the conjugation action

The map `x ↦ x ^ n` of a monoid is the power `MulActionHom.id M ^ n` (`MulActionHom.coe_pow`). It is
equivariant for each action by endomorphisms of the monoid. For a
group, this holds for conjugation. The orbits of the conjugation action
are the conjugacy classes, and the map that `x ↦ x ^ n` induces on them is the power `C ↦ C ^ n` of
conjugacy classes.

## Main declarations

* `ConjAct.orbitsEquivConjClasses_orbitRelQuotientMap_id_pow`: the induced map on conjugacy
  classes is the power map.
* `ConjAct.fixedOrbitsEquivConjClasses`: the orbits that the power map fixes are the conjugacy
  classes `C` with `C ^ n = C`.
-/

public section

namespace ConjAct

variable (G : Type*) [Group G] (n : ℕ)

/-- The map that `x ↦ x ^ n` induces on conjugacy classes is `C ↦ C ^ n`. -/
@[simp]
theorem orbitsEquivConjClasses_orbitRelQuotientMap_id_pow
    (ω : MulAction.orbitRel.Quotient (ConjAct G) G) :
    orbitsEquivConjClasses G ((MulActionHom.id (ConjAct G) (X := G) ^ n).orbitRelQuotientMap ω) =
      orbitsEquivConjClasses G ω ^ n := by
  induction ω using Quotient.inductionOn with
  | h x => simp [ConjClasses.mk_pow]

/-- The orbits of the conjugation action that the `n`-th power map fixes are the conjugacy classes
`C` with `C ^ n = C`. -/
def fixedOrbitsEquivConjClasses :
    {ω : MulAction.orbitRel.Quotient (ConjAct G) G //
        (MulActionHom.id (ConjAct G) (X := G) ^ n).orbitRelQuotientMap ω = ω} ≃
      {C : ConjClasses G // C ^ n = C} :=
  (orbitsEquivConjClasses G).subtypeEquiv fun ω ↦ by
    rw [← (orbitsEquivConjClasses G).apply_eq_iff_eq,
      orbitsEquivConjClasses_orbitRelQuotientMap_id_pow]

@[simp]
theorem coe_fixedOrbitsEquivConjClasses_apply
    (ω : {ω : MulAction.orbitRel.Quotient (ConjAct G) G //
      (MulActionHom.id (ConjAct G) (X := G) ^ n).orbitRelQuotientMap ω = ω}) :
    (fixedOrbitsEquivConjClasses G n ω : ConjClasses G) = orbitsEquivConjClasses G ω :=
  (rfl)

end ConjAct
