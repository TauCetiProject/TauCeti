/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

/-!
# Flatness of weight spaces

Let `π : C → R[X]` present a homomorphism `D(X) → G` from a diagonalizable group, and let `V` be a
representation of `G`. The weight spaces of `D(X)` on `V` are direct summands. So if `V` is flat
over `R`, then so are its weight spaces and the quotients by them.

## Main results

* `TauCeti.DiagonalizableGroup.flat_weightSpace`: the weight spaces of a flat comodule are flat.
* `TauCeti.DiagonalizableGroup.flat_quotient_weightSpace`: the quotients of a flat comodule by its
  weight spaces are flat.
-/

public section

namespace TauCeti.DiagonalizableGroup

/-- **The weight spaces of a flat comodule are flat**, since they are direct summands. -/
theorem flat_weightSpace {R C X V : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid V] [Module R V] [Comodule R C V] [Module.Flat R V]
    (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    Module.Flat R (weightSpace V π x) :=
  .of_retract (weightSpace V π x).subtype
    (LinearMap.codRestrict _
      (Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))))
      (convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x))
    (LinearMap.ext fun v ↦ Subtype.ext <|
      convolutionAction_convPrecomp_monoidCoeff_of_mem v.property)

/-- **The quotient of a flat comodule by a weight space is flat**: it is isomorphic to the sum of
the other weight spaces. -/
theorem flat_quotient_weightSpace {R C X V : Type*} [CommRing R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommGroup V] [Module R V] [Comodule R C V] [Module.Flat R V]
    (π : C →ₗc[R] MonoidAlgebra R X) (x : X) : Module.Flat R (V ⧸ weightSpace V π x) := by
  let q : V →ₗ[R] V :=
    Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x)))
  have hq (v : V) : q v ∈ weightSpace V π x :=
    convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x v
  refine .of_retract ((weightSpace V π x).liftQ (.id - q) fun v hv ↦ ?_) (weightSpace V π x).mkQ ?_
  · simp [q, convolutionAction_convPrecomp_monoidCoeff_of_mem hv]
  · ext v
    simp [(Submodule.Quotient.mk_eq_zero _).mpr (hq v), -mem_weightSpace]

end TauCeti.DiagonalizableGroup
