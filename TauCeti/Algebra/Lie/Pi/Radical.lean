/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import TauCeti.Algebra.Lie.Pi.Basic
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# Products of Lie algebras with trivial radical

The image of a solvable ideal of a product of Lie algebras under each projection is a solvable ideal
of the factor. So a product of Lie algebras with trivial radical has trivial radical. For finitely
many finite-dimensional factors over a field of characteristic zero, Cartan's criterion then gives
the instance that a product of Lie algebras with nondegenerate Killing form has nondegenerate
Killing form (`LieAlgebra.IsKilling`). The product of two Lie algebras, over any commutative ring,
is `LieAlgebra.IsKilling.instProd`.

## Main results

* `LieAlgebra.Pi.instHasTrivialRadical`: a product of Lie algebras with trivial radical has trivial
  radical.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §5.2.
-/

public section

namespace LieAlgebra.Pi

variable {ι R : Type*} {L : ι → Type*} [CommRing R] [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]

/-- A product of Lie algebras with trivial radical has trivial radical. For finitely many
finite-dimensional factors over a field of characteristic zero, Cartan's criterion turns this into
the instance `LieAlgebra.IsKilling` for the product of Killing Lie algebras. -/
instance instHasTrivialRadical [∀ i, HasTrivialRadical R (L i)] :
    HasTrivialRadical R (∀ i, L i) := by
  refine hasTrivialRadical_of_no_solvable_ideals fun I hI ↦ ?_
  refine (LieSubmodule.eq_bot_iff _).mpr fun x hx ↦ funext fun i ↦ ?_
  let p : (∀ i, L i) →ₗ⁅R⁆ L i := LieHom.proj i
  have hp : Function.Surjective p := fun y ↦
    (Function.surjective_eval i y).imp fun x hx ↦ (LieHom.proj_apply i x).trans hx
  have : IsSolvable I := hI
  have : IsSolvable (I.map p) := LieIdeal.isSolvable_map p I hp
  have h0 : I.map p = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable _
  have : p x ∈ I.map p := LieIdeal.mem_map hx
  rwa [h0, LieSubmodule.mem_bot, LieHom.proj_apply] at this

end LieAlgebra.Pi
