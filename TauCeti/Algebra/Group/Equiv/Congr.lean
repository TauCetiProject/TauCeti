/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Hom.Instances

/-!
# Transport of bilinear maps of commutative monoids along isomorphisms

Isomorphisms `A ≃* A'`, `B ≃* B'` and `C ≃* C'` identify the maps `A × B → C` which are
multiplicative in each variable with the maps `A' × B' → C'` of the same kind. This is the
two-variable version of Mathlib's `MulEquiv.monoidHomCongrLeft` and `MulEquiv.monoidHomCongrRight`.
The additive version transports biadditive maps.

## Main declarations

* `MulEquiv.monoidHomCongr₂`, `AddEquiv.addMonoidHomCongr₂`: the isomorphism
  `(A →* B →* C) ≃* (A' →* B' →* C')` and its additive version.
* `MulEquiv.monoidHomCongr₂_apply_apply`, `AddEquiv.addMonoidHomCongr₂_apply_apply`: the value of
  the transported map on `a x` and `b y`.
* `MulEquiv.monoidHomCongr₂_apply`, `AddEquiv.addMonoidHomCongr₂_apply`: its value on arbitrary
  arguments.
* `MulEquiv.symm_monoidHomCongr₂`, `AddEquiv.symm_addMonoidHomCongr₂`: the inverse is transport
  along the inverse isomorphisms.
-/

public section

namespace MulEquiv

variable {A A' B B' C C' : Type*} [MulOneClass A] [MulOneClass A'] [MulOneClass B]
  [MulOneClass B'] [CommMonoid C] [CommMonoid C']

/-- Transport of maps which are multiplicative in each of two variables along isomorphisms of the
two sources and of the target. -/
@[to_additive /-- Transport of biadditive maps along isomorphisms of the two sources and of the
target. -/]
def monoidHomCongr₂ (a : A ≃* A') (b : B ≃* B') (c : C ≃* C') :
    (A →* B →* C) ≃* (A' →* B' →* C') :=
  a.monoidHomCongrLeft.trans
    (b.monoidHomCongrLeft.trans c.monoidHomCongrRight).monoidHomCongrRight

/-- The transported map sends `a x` and `b y` to the image under `c` of the value at `x` and `y`. -/
@[to_additive (attr := simp) /-- The transported map sends `a x` and `b y` to the image under `c` of
the value at `x` and `y`. -/]
lemma monoidHomCongr₂_apply_apply (a : A ≃* A') (b : B ≃* B') (c : C ≃* C') (f : A →* B →* C)
    (x : A) (y : B) : monoidHomCongr₂ a b c f (a x) (b y) = c (f x y) := by
  simp [monoidHomCongr₂]

/-- The value of the transported map on arbitrary arguments. -/
@[to_additive /-- The value of the transported map on arbitrary arguments. -/]
lemma monoidHomCongr₂_apply (a : A ≃* A') (b : B ≃* B') (c : C ≃* C') (f : A →* B →* C)
    (x : A') (y : B') : monoidHomCongr₂ a b c f x y = c (f (a.symm x) (b.symm y)) :=
  (rfl)

/-- The inverse of the transport along `a`, `b` and `c` is the transport along their inverses. -/
@[to_additive (attr := simp) /-- The inverse of the transport along `a`, `b` and `c` is the
transport along their inverses. -/]
lemma symm_monoidHomCongr₂ (a : A ≃* A') (b : B ≃* B') (c : C ≃* C') :
    (monoidHomCongr₂ a b c).symm = monoidHomCongr₂ a.symm b.symm c.symm :=
  (rfl)

end MulEquiv
