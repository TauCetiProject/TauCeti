/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# The monoid algebra acts by continuous operators

If a representation `ρ` of a monoid `G` on a topological module `V` acts by continuous operators,
then so does every element of the monoid algebra `k[G]`: an element `a` acts by the finite
combination `∑ g, a g • ρ g`. No topology on `k` is needed, only continuity of addition and of
multiplication by a fixed scalar on `V`.

## Main statements

* `Representation.continuous_asAlgebraHom`: the monoid algebra acts by continuous operators.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul k V] {ρ : Representation k G V}

/-- **The monoid algebra acts by continuous operators** when every `ρ g` is continuous: an element
`a` of `k[G]` acts by the finite combination `∑ g, a g • ρ g`. -/
theorem continuous_asAlgebraHom (hρ : ∀ g, Continuous (ρ g)) (a : k[G]) :
    Continuous (ρ.asAlgebraHom a) := by
  have h : ⇑(ρ.asAlgebraHom a) = fun x ↦ ∑ g ∈ a.coeff.support, a.coeff g • ρ g x :=
    funext fun x ↦ ρ.asAlgebraHom_apply a x
  rw [h]
  exact continuous_finsetSum _ fun g _ ↦ (hρ g).const_smul _

end Representation
