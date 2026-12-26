/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Finsupp.Basic

/-!
# The restricted wreath product

The restricted wreath product of `A` by `H` is the semidirect product of the group of finitely
supported functions `H → A` by `H`, acting by left translation of the index. We write both groups
additively and model it as
`TauCeti.RestrictedWreathProduct A H = Multiplicative (H →₀ A) ⋊[translate] Multiplicative H`,
where `translate` is `TauCeti.RestrictedWreathProduct.translate`. Neither group need be commutative.
Mathlib's `RegularWreathProduct` is the unrestricted version, with all functions `H → A`.

## Main definitions

* `TauCeti.RestrictedWreathProduct.translate`: the action of `H` on `H →₀ A` by left translation of
  the index.
* `TauCeti.RestrictedWreathProduct`: the restricted wreath product of `A` by `H`.

## Main results

* `TauCeti.RestrictedWreathProduct.toAdd_translate_apply`,
  `TauCeti.RestrictedWreathProduct.translate_ofAdd_single`: the coordinates of a translate, and the
  translates of a function supported at one point.
-/

public section

noncomputable section

namespace TauCeti

namespace RestrictedWreathProduct

variable {A H : Type*} [AddZeroClass A] [AddGroup H]

/-- The action of `H` on the finitely supported functions `H →₀ A` by left translation of the
index: `n` sends the function with value `a` at `k` and `0` elsewhere to the function with value `a`
at `n + k` and `0` elsewhere (`TauCeti.RestrictedWreathProduct.translate_ofAdd_single`). -/
def translate : Multiplicative H →* MulAut (Multiplicative (H →₀ A)) where
  toFun n := AddEquiv.toMultiplicative
    { Finsupp.equivCongrLeft (Equiv.addLeft n.toAdd) with
      map_add' v w := by ext k; simp [Finsupp.equivMapDomain_apply] }
  map_one' := by
    ext v k
    simp [Finsupp.equivMapDomain_apply, ← Equiv.Perm.inv_def]
  map_mul' m n := by
    ext v k
    simp [Finsupp.equivMapDomain_apply, ← Equiv.Perm.inv_def]

/-- The coordinates of a translate: `translate n v` has at `k` the coordinate of `v` at `-n + k`. -/
@[simp]
theorem toAdd_translate_apply (n : Multiplicative H) (v : Multiplicative (H →₀ A)) (k : H) :
    (translate n v).toAdd k = v.toAdd (-n.toAdd + k) := by
  simp [translate, Finsupp.equivMapDomain_apply]

/-- Translation by `n` sends the function with value `a` at `k` and `0` elsewhere to the function
with value `a` at `n + k` and `0` elsewhere. -/
@[simp]
theorem translate_ofAdd_single (n : Multiplicative H) (k : H) (a : A) :
    translate n (.ofAdd (Finsupp.single k a)) = .ofAdd (Finsupp.single (n.toAdd + k) a) := by
  simp [translate, Finsupp.equivMapDomain_single]

end RestrictedWreathProduct

/-- The restricted wreath product of `A` by `H`: the semidirect product of the finitely supported
functions `H →₀ A` by `H`, acting by left translation of the index. -/
abbrev RestrictedWreathProduct (A H : Type*) [AddGroup A] [AddGroup H] : Type _ :=
  Multiplicative (H →₀ A) ⋊[RestrictedWreathProduct.translate] Multiplicative H

end TauCeti
