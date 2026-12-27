/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map

/-!
# The functor `K₀` on rings

The projective `K₀` of a ring, with the homomorphisms `TauCeti.KZero.map f` given by extension of
scalars, is a functor from rings, not necessarily commutative, to abelian groups.

## Main definitions

* `TauCeti.KZero.functor`: the functor `R ↦ K₀(R)`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Chapter II, §2.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KZero

universe u

/-- **The functor `K₀`** from rings to abelian groups. It sends a ring homomorphism `f` to
extension of scalars along `f` (`TauCeti.KZero.map`).

The body is exposed because elements of `functor.obj R` are elements of `KZero R` only after
unfolding. -/
@[expose, simps obj map]
def functor : RingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := .of (KZero R)
  map f := AddCommGrpCat.ofHom (map f.hom)
  map_id R := by rw [RingCat.hom_id, map_id, AddCommGrpCat.ofHom_id]
  map_comp f g := by rw [RingCat.hom_comp, map_comp, AddCommGrpCat.ofHom_comp]

end TauCeti.KZero
