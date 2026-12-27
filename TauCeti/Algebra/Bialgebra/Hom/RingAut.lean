/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Ring automorphisms from a group of bialgebra endomorphisms

A homomorphism `φ` from a group `G` to the monoid of bialgebra endomorphisms of `H` has values in
automorphisms: the inverse of `φ g` is `φ g⁻¹`. This file gives the underlying action of `G` on `H`
by ring automorphisms, for constructions that start from a homomorphism to `RingAut H`, such as the
twisting action on `H`-modules.

## Main definitions

* `MonoidHom.bialgHomToRingAut φ`: the homomorphism `G →* RingAut H`.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS, 2015,
  Exercise 5.5.10.
-/

public section

namespace MonoidHom

variable {G : Type*} [Group G] {k : Type*} [CommSemiring k] {H : Type*} [Semiring H]
  [Bialgebra k H] (φ : G →* (H →ₐc[k] H))

/-- A homomorphism from a group to the bialgebra endomorphisms of `H`, as an action by ring
automorphisms. The inverse of the automorphism of `g` is `φ g⁻¹`. -/
-- The body is exposed: the inverse of `φ.bialgHomToRingAut g` must be `φ g⁻¹` by definition, so
-- that the twisting action restricts scalars along the bialgebra map `φ g⁻¹`.
@[expose]
def bialgHomToRingAut : G →* RingAut H :=
  let ρ : (H →ₐc[k] H) →* (H →+* H) :=
    { toFun := fun f => f.toAlgHom.toRingHom
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  letI := MulSemiringAction.compHom H (ρ.comp φ)
  MulSemiringAction.toRingAut G H

/-- The automorphism of `g` is `φ g` on elements. -/
@[simp]
theorem bialgHomToRingAut_apply (g : G) (h : H) : φ.bialgHomToRingAut g h = φ g h := (rfl)

/-- The inverse of the automorphism of `g` is `φ g⁻¹` on elements. -/
@[simp]
theorem bialgHomToRingAut_symm_apply (g : G) (h : H) :
    (φ.bialgHomToRingAut g).symm h = φ g⁻¹ h := (rfl)

end MonoidHom
