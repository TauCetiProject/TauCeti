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
`1 → ℤ/2 → ℤ/4 → ℤ/2 → 1`.

## Main results

* `TauCeti.smul_mul_smul_of_smul_eq_self`: for a trivial action on a multiplicative structure,
  multiplication is equivariant, `g • m * g • n = g • (m * n)`.
* `TauCeti.mulDistribMulActionOfSMulEqSelf`: a scalar action which fixes every element is an action
  by monoid endomorphisms.
* `TauCeti.trivialMulDistribMulAction`: the trivial action of a monoid on a monoid by monoid
  endomorphisms, with `TauCeti.trivialMulDistribMulAction_smul`: under it every element is fixed.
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

/-- A scalar action of a monoid `G` on a monoid `M` which fixes every element is an action by monoid
endomorphisms. The scalar multiplication is the given one. In contrast to
`TauCeti.trivialMulDistribMulAction`, this definition applies to statements about an action whose
triviality is a hypothesis. It is reducible and deliberately not an instance. -/
abbrev mulDistribMulActionOfSMulEqSelf {G M : Type*} [Monoid G] [Monoid M] [SMul G M]
    (htriv : ∀ (g : G) (m : M), g • m = m) : MulDistribMulAction G M where
  one_smul := htriv 1
  mul_smul g h m := by rw [htriv, htriv, htriv]
  smul_mul g m n := by rw [htriv, htriv, htriv]
  smul_one g := htriv g 1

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
