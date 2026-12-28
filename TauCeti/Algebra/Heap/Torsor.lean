/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import TauCeti.Algebra.Heap.Translation

/-!
# The translation group of a heap with a compatible torsor structure

Let `P` be a heap and a torsor under a group `G`, with `heap x y z = (x /ₛ y) • z`. Then the left
translation group of `P` is `G`: the class of a pair `(x, y)` corresponds to `x /ₛ y`. So `G` can be
reconstructed from the heap alone.

## Main declarations

* `TauCeti.Heap.Translation.equivOfTorsor`: the isomorphism from the translation group to `G`;
* `TauCeti.Heap.Translation.equivOfTorsor_smul`: it is compatible with the actions on `P`.
-/

public section

namespace TauCeti.Heap.Translation

variable {G P : Type*} [Group G] [Torsor G P] [Heap P]

/-- If the operation of a heap `P` is `(x /ₛ y) • z` for a torsor structure under `G`, then the left
translation group of `P` is `G`: the class of `(x, y)` corresponds to `x /ₛ y`. -/
noncomputable def equivOfTorsor (h : ∀ x y z : P, heap x y z = (x /ₛ y : G) • z) :
    Translation P ≃* G where
  toFun := lift (fun x y ↦ x /ₛ y) fun x y z ↦ by rw [h, smul_sdiv]
  invFun g := mk (g • Classical.arbitrary P) (Classical.arbitrary P)
  left_inv t := by
    induction t using Translation.ind
    simp only [lift_mk, ← h, mk_heap]
  right_inv g := by rw [lift_mk, smul_sdiv]
  map_mul' s t := by
    induction s using Translation.ind
    induction t using Translation.ind
    simp only [mk_mul_mk, lift_mk, h, smul_sdiv_assoc]

/-- The class of `(x, y)` corresponds to `x /ₛ y`. -/
@[simp]
theorem equivOfTorsor_mk (h : ∀ x y z : P, heap x y z = (x /ₛ y : G) • z) (x y : P) :
    equivOfTorsor h (mk x y) = x /ₛ y :=
  lift_mk _ _ _ _

/-- The inverse of `equivOfTorsor` can be computed with any point `x`. -/
theorem equivOfTorsor_symm_apply (h : ∀ x y z : P, heap x y z = (x /ₛ y : G) • z) (g : G) (x : P) :
    (equivOfTorsor h).symm g = mk (g • x) x := by
  rw [MulEquiv.symm_apply_eq, equivOfTorsor_mk, smul_sdiv]

/-- A translation acts on `P` as the corresponding element of `G`. -/
@[simp]
theorem equivOfTorsor_smul (h : ∀ x y z : P, heap x y z = (x /ₛ y : G) • z) (t : Translation P)
    (x : P) : equivOfTorsor h t • x = t • x := by
  induction t using Translation.ind
  rw [equivOfTorsor_mk, mk_smul, h]

end TauCeti.Heap.Translation
