/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# Points of a bialgebra over `ℤ` and the structure of `ℤ`-algebra

A ring `S` has only one structure of `ℤ`-algebra, but two instances of it need not agree by
unfolding definitions: a subring of a `ℚ`-algebra, for example, has one as a ring and one as a
subalgebra. This file identifies the convolution monoids of `S`-valued points of a bialgebra over
`ℤ` for two such instances.

## Main declarations

* `TauCeti.AlgHom.intPointsCongr`: the identification, with its values
  `TauCeti.AlgHom.intPointsCongr_apply` and its inverse `TauCeti.AlgHom.intPointsCongr_symm`.
-/

public section

namespace TauCeti.AlgHom

variable {H S : Type*} [Semiring H] [Bialgebra ℤ H] [CommRing S]

/-- **The points of a bialgebra over `ℤ` do not depend on the structure of `ℤ`-algebra** on the
value ring `S`, which is unique: the isomorphism between the convolution monoids of points for two
instances of this structure. It does not change the values of a point. -/
noncomputable def intPointsCongr (i₁ i₂ : Algebra ℤ S) :
    (letI := i₁; WithConv (H →ₐ[ℤ] S)) ≃* (letI := i₂; WithConv (H →ₐ[ℤ] S)) := by
  obtain rfl := Subsingleton.elim i₁ i₂
  exact MulEquiv.refl _

/-- Changing the instance of the `ℤ`-algebra structure does not change the values of a point. -/
@[simp]
theorem intPointsCongr_apply (i₁ i₂ : Algebra ℤ S) (f : letI := i₁; WithConv (H →ₐ[ℤ] S)) (h : H) :
    (letI := i₂; (intPointsCongr i₁ i₂ f).ofConv h) = (letI := i₁; f.ofConv h) := by
  obtain rfl := Subsingleton.elim i₁ i₂
  rfl

/-- The identification of the points for an instance of the `ℤ`-algebra structure with those for
the same instance is the identity. -/
@[simp]
theorem intPointsCongr_self (i : Algebra ℤ S) :
    intPointsCongr (H := H) i i = MulEquiv.refl _ :=
  (rfl)

/-- The inverse of the identification for two instances of the `ℤ`-algebra structure is the
identification for the instances in the other order. -/
@[simp]
theorem intPointsCongr_symm (i₁ i₂ : Algebra ℤ S) :
    (intPointsCongr (H := H) i₁ i₂).symm = intPointsCongr i₂ i₁ := by
  obtain rfl := Subsingleton.elim i₁ i₂
  rfl

end TauCeti.AlgHom
