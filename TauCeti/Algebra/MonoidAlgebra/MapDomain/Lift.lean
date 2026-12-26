/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Evaluating a pushed-forward element of an additive monoid algebra

A monoid homomorphism `F : Multiplicative N →* A` induces an algebra map `lift F : k[N] → A`. After
the map `k[M] → k[N]` induced by an additive homomorphism `φ : M →+ N`, it is the algebra map
induced by `F ∘ φ` (`AddMonoidAlgebra.lift_mapDomain`). The multiplicative form is
`MonoidAlgebra.lift_mapDomain` in `TauCeti.Algebra.MonoidAlgebra.MapDomain`.
-/

public section

namespace AddMonoidAlgebra

/-- The algebra map out of `k[N]` induced by `F : Multiplicative N →* A`, after the map induced by
`φ : M →+ N`, is the algebra map induced by `F ∘ φ`. -/
@[simp]
theorem lift_mapDomain {k A M N : Type*} [CommSemiring k] [AddMonoid M] [AddMonoid N] [Semiring A]
    [Algebra k A] (F : Multiplicative N →* A) (φ : M →+ N) (x : AddMonoidAlgebra k M) :
    lift k A N F (mapDomain φ x) = lift k A M (F.comp (AddMonoidHom.toMultiplicative φ)) x := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, hx, hy]
  | single m r => simp [lift_single]

end AddMonoidAlgebra
