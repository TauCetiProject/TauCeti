/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Submonoid.Finite
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Commuting and distributing pointwise actions on Pi types

Mathlib's `Pi.smulCommClass'` makes a constant scalar `M` and a family `∀ i, α i` acting pointwise
on `∀ i, β i` commute, in that order. This file adds the mirrored instance, with the family acting
first, so that for instance the torus `ι → Circle` and the complex scalars commute on `ι → ℂ`.
It also adds the pointwise instance of `SMulDistribClass`, so that a monoid acting on a ring `A`
by ring endomorphisms acts semilinearly, coordinate by coordinate, on the free module `ι → A`.

For a finite product acting on a type, an element acts on a point fixed by all factors but one
through its component in that factor. Hence the product of its translates under that factor is
invariant.

## Main results

* `Pi.smulCommClass'''`: pointwise actions of `∀ i, α i` and `M` on `∀ i, β i` commute when they
  commute on each factor.
* `Pi.smulDistribClass`: a pointwise action of `M` on `∀ i, β i` distributes over a pointwise
  action of `R` when it does on each factor.
* `Pi.smul_eq_mulSingle_smul`: if the factors `α i` with `i ≠ j` fix `x`, then `g : ∀ i, α i` acts
  on `x` as `Pi.mulSingle j (g j)`.
* `Pi.smul_prod_mulSingle_smul`: in this situation the norm `∏ a : α j, Pi.mulSingle j a • x` is
  invariant under the whole product.
-/

public section

namespace Pi

variable {ι M : Type*} {α β : ι → Type*}

/-- Pointwise actions of a family `∀ i, α i` and of a constant `M` on `∀ i, β i` commute when they
commute on each factor. This is the mirror of `Pi.smulCommClass'`. -/
@[to_additive /-- Pointwise additive actions of a family `∀ i, α i` and of a constant `M` on
`∀ i, β i` commute when they commute on each factor. This is the mirror of
`Pi.vaddCommClass'`. -/]
instance smulCommClass''' [∀ i, SMul M (β i)] [∀ i, SMul (α i) (β i)]
    [∀ i, SMulCommClass (α i) M (β i)] : SMulCommClass (∀ i, α i) M (∀ i, β i) where
  smul_comm x y z := funext fun i ↦ smul_comm (x i) y (z i)

/-- A pointwise action of `M` on `∀ i, β i` distributes over a pointwise action of `R` when it
does on each factor: `g • (r • x) = (g • r) • (g • x)`. -/
instance smulDistribClass {R : Type*} [SMul M R] [∀ i, SMul M (β i)] [∀ i, SMul R (β i)]
    [∀ i, SMulDistribClass M R (β i)] : SMulDistribClass M R (∀ i, β i) where
  smul_distrib_smul g r x := funext fun i ↦ smul_distrib_smul g r (x i)

/-- If all factors of a finite product of monoids but the one at `j` fix a point `x`, then an
element of the product acts on `x` through its component at `j`. -/
@[to_additive /-- If all factors of a finite product of additive monoids but the one at `j` fix a
point `x`, then an element of the product acts on `x` through its component at `j`. -/]
theorem smul_eq_mulSingle_smul [Finite ι] [DecidableEq ι] [∀ i, Monoid (α i)] {X : Type*}
    [MulAction (∀ i, α i) X] {x : X} {j : ι}
    (hx : ∀ i ≠ j, ∀ a : α i, (mulSingle i a : ∀ i, α i) • x = x) (g : ∀ i, α i) :
    g • x = (mulSingle j (g j) : ∀ i, α i) • x := by
  have h : Function.update g j 1 ∈ MulAction.stabilizerSubmonoid (∀ i, α i) x := by
    refine Submonoid.pi_mem_of_mulSingle_mem _ fun i ↦ ?_
    obtain rfl | hij := eq_or_ne i j
    · simp
    · exact hx i hij _
  have hg : g = mulSingle j (g j) * Function.update g j 1 := by
    ext i
    obtain rfl | hij := eq_or_ne i j <;> simp [*]
  conv_lhs => rw [hg, mul_smul, MulAction.mem_stabilizerSubmonoid_iff.1 h]

/-- If all factors of a finite product of groups but the one at `j` fix a point `x` of a commutative
monoid, then the norm of `x` under the factor at `j` is invariant under the whole product. -/
theorem smul_prod_mulSingle_smul [Finite ι] [DecidableEq ι] [∀ i, Group (α i)] {X : Type*}
    [CommMonoid X] [MulDistribMulAction (∀ i, α i) X] {x : X} {j : ι} [Fintype (α j)]
    (hx : ∀ i ≠ j, ∀ a : α i, (mulSingle i a : ∀ i, α i) • x = x) (g : ∀ i, α i) :
    g • ∏ a : α j, (mulSingle j a : ∀ i, α i) • x =
      ∏ a : α j, (mulSingle j a : ∀ i, α i) • x := by
  rw [Finset.smul_prod']
  refine Fintype.prod_equiv (Equiv.mulLeft (g j)) _ _ fun a ↦ ?_
  rw [smul_smul, smul_eq_mulSingle_smul hx]
  simp

end Pi
