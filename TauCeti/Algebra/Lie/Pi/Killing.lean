/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.CartanCriterion
public import TauCeti.Algebra.Lie.Pi.Basic

/-!
# The Killing form of a finite product of Lie algebras

A finite product of finite-dimensional Lie algebras with nondegenerate Killing form, over a field
of characteristic zero, has nondegenerate Killing form: the image of a solvable ideal under each
projection is a solvable ideal of the factor, hence zero, so the product has trivial radical and
Cartan's criterion applies. The product of two Lie algebras, over any commutative ring, is
`LieAlgebra.IsKilling.instProd`.

## Main results

* `LieAlgebra.Pi.instHasTrivialRadical`: a product of Lie algebras with trivial radical has trivial
  radical.
* `LieAlgebra.Pi.instIsKilling`: a finite product of Killing Lie algebras is Killing.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §5.2.
-/

public section

namespace LieAlgebra.Pi

variable {ι K : Type*} {L : ι → Type*} [Field K] [∀ i, LieRing (L i)] [∀ i, LieAlgebra K (L i)]

/-- A product of Lie algebras with trivial radical has trivial radical. -/
instance instHasTrivialRadical [∀ i, HasTrivialRadical K (L i)] :
    HasTrivialRadical K (∀ i, L i) := by
  classical
  refine hasTrivialRadical_of_no_solvable_ideals fun I hI ↦ ?_
  refine (LieSubmodule.eq_bot_iff _).mpr fun x hx ↦ funext fun i ↦ ?_
  let p : (∀ i, L i) →ₗ⁅K⁆ L i := LieHom.proj i
  have hp : Function.Surjective p := fun y ↦ ⟨Pi.single i y, by simp [p]⟩
  let r : I →ₗ⁅K⁆ I.map p :=
    { toFun z := ⟨p z, LieIdeal.mem_map z.property⟩
      map_add' _ _ := Subtype.ext (map_add p _ _)
      map_smul' _ _ := Subtype.ext (map_smul p _ _)
      map_lie' := Subtype.ext (LieHom.map_lie p _ _) }
  have hr : Function.Surjective r := fun ⟨_, hy⟩ ↦
    (LieIdeal.mem_map_of_surjective hp hy).imp fun _ h ↦ Subtype.ext h
  have hs : IsSolvable (I.map p) := hr.lieAlgebra_isSolvable
  have h0 : I.map p = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable _
  have : p x ∈ I.map p := LieIdeal.mem_map hx
  rwa [h0, LieSubmodule.mem_bot, LieHom.proj_apply] at this

/-- **A finite product of Killing Lie algebras is Killing**, over a field of characteristic
zero. -/
instance instIsKilling [Finite ι] [CharZero K] [∀ i, FiniteDimensional K (L i)]
    [∀ i, IsKilling K (L i)] : IsKilling K (∀ i, L i) :=
  inferInstance

end LieAlgebra.Pi
