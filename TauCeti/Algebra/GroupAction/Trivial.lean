/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Trivial actions

A trivial action of `G` on `R`, `g • m = m` for all `g` and `m`, given as a hypothesis rather than
as an instance: this is how the trivial coefficient modules of group cohomology are handled, where
the action of `G` on a ring of coefficients is a parameter and its triviality a hypothesis
(`TauCeti.cohomFpAddEquivH1`).

When a construction demands an action as an instance and the ambient theory has none, the trivial
action of a monoid `G` on a monoid `M` by monoid endomorphisms is supplied by
`TauCeti.trivialMulDistribMulAction`, deliberately not an instance: it is installed locally where it
is needed, as in the theory of projective representations and for central extensions such as
`1 → ℤ/2 → ℤ/4 → ℤ/2 → 1`. Its additive counterpart, the trivial action of a monoid on an additive
monoid by additive endomorphisms, is `TauCeti.trivialDistribMulAction`, for instance to view an
additive group as a trivial coefficient module.

## Main results

* `TauCeti.smul_mul_smul_of_smul_eq_self`: for a trivial action on a multiplicative structure,
  multiplication is equivariant, `g • m * g • n = g • (m * n)`.
* `TauCeti.trivialMulDistribMulAction`: the trivial action of a monoid on a monoid by monoid
  endomorphisms, with `TauCeti.trivialMulDistribMulAction_smul`: under it every element is fixed.
* `TauCeti.trivialDistribMulAction`: the trivial action of a monoid on an additive monoid by
  additive endomorphisms, with `TauCeti.trivialDistribMulAction_smul`.
* `MonoidHom.toTrivialMulDistribMulActionHom`: every monoid hom is equivariant for the trivial
  actions `TauCeti.trivialMulDistribMulAction`.
-/

public section

namespace TauCeti

variable {G : Type*} {R : Type*} [Mul R] [SMul G R]

/-- For a trivial action of `G` on a multiplicative structure, multiplication is equivariant. -/
theorem smul_mul_smul_of_smul_eq_self (htriv : ∀ (g : G) (m : R), g • m = m) (g : G) (m n : R) :
    g • m * g • n = g • (m * n) := by
  simp only [htriv]

/-- **The trivial action of a monoid `G` on a monoid `M`**, `g • a = a`. Its scalar
multiplication is literally `fun _ a ↦ a`, so `g • a` unfolds to `a` at instance transparency.
It is the action for which the extension built from a factor set is central, so it is the one a
projective representation's factor set is bundled over in
`TauCeti.IsProjectiveRep.exists_factorSet_linearization`. It is reducible and deliberately not an
instance, since the theory of factor sets is stated for an arbitrary action; it is only used to
supply one where the ambient theory has none. -/
abbrev trivialMulDistribMulAction (G M : Type*) [Monoid G] [Monoid M] :
    MulDistribMulAction G M where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

section TrivialActionSmul

attribute [local instance] trivialMulDistribMulAction

/-- Under `TauCeti.trivialMulDistribMulAction` every element is fixed. This is the triviality
hypothesis that `TauCeti.FactorSet.isFactorSet_curry` and `TauCeti.IsFactorSet.toFactorSet` take,
and the one from which the reverse implication of `TauCeti.FactorSet.range_inl_le_center_iff`
derives centrality, supplied once so that their callers can name a constant rather than an inlined
proof. -/
@[simp]
theorem trivialMulDistribMulAction_smul {G M : Type*} [Monoid G] [Monoid M] (g : G) (a : M) :
    g • a = a :=
  rfl

end TrivialActionSmul

/-- **The trivial action of a monoid `G` on an additive monoid `A`**, `g • a = a`, the additive
counterpart of `TauCeti.trivialMulDistribMulAction`. Its scalar multiplication is literally
`fun _ a ↦ a`. It is reducible and deliberately not an instance; it is installed locally where a
construction demands a distributive action as an instance and the ambient theory has none. -/
abbrev trivialDistribMulAction (G A : Type*) [Monoid G] [AddMonoid A] : DistribMulAction G A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

section TrivialDistribActionSmul

attribute [local instance] trivialDistribMulAction

/-- Under `TauCeti.trivialDistribMulAction` every element is fixed. -/
@[simp]
theorem trivialDistribMulAction_smul {G A : Type*} [Monoid G] [AddMonoid A] (g : G) (a : A) :
    g • a = a :=
  rfl

end TrivialDistribActionSmul

end TauCeti

namespace MonoidHom

open TauCeti

attribute [local instance] trivialMulDistribMulAction

variable (G : Type*) [Monoid G] {M N : Type*} [Monoid M] [Monoid N]

/-- A monoid hom `f : M →* N` as a `G`-equivariant hom for the trivial actions
`TauCeti.trivialMulDistribMulAction` of `G` on `M` and on `N`, which fix everything. -/
def toTrivialMulDistribMulActionHom (f : M →* N) : M →*[G] N :=
  { f with map_smul' _ _ := rfl }

@[simp]
theorem toTrivialMulDistribMulActionHom_apply (f : M →* N) (a : M) :
    f.toTrivialMulDistribMulActionHom G a = f a :=
  (rfl)

end MonoidHom
