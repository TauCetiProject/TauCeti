/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Galois connections for order intervals

The inclusion of a lower interval has infimum with its endpoint as upper adjoint. Dually, supremum
with an endpoint is left adjoint to the inclusion of the corresponding upper interval. Both
connections are respectively a Galois coinsertion and insertion.

## Main definitions

* `GaloisCoinsertion.iicInf`: the coinsertion between `Set.Iic a` and its ambient semilattice.
* `GaloisInsertion.iciSup`: the insertion between an ambient semilattice and `Set.Ici a`.
-/

public section

namespace GaloisCoinsertion

variable {L : Type*} [SemilatticeInf L]

/-- The inclusion of `Set.Iic a` is left adjoint to infimum with `a`, and this adjunction is a
Galois coinsertion. -/
def iicInf (a : L) :
    GaloisCoinsertion (Subtype.val : Set.Iic a → L)
      (fun x ↦ (⟨x ⊓ a, inf_le_right⟩ : Set.Iic a)) :=
  (show GaloisConnection (Subtype.val : Set.Iic a → L)
      (fun x ↦ (⟨x ⊓ a, inf_le_right⟩ : Set.Iic a)) from
    fun x _y ↦ ⟨fun h ↦ Subtype.coe_le_coe.mp (le_inf h x.property),
      fun h ↦ (Subtype.coe_le_coe.mpr h).trans inf_le_left⟩).toGaloisCoinsertion
      fun _ ↦ Subtype.coe_le_coe.mp inf_le_left

end GaloisCoinsertion

namespace GaloisInsertion

variable {L : Type*} [SemilatticeSup L]

/-- Supremum with `a` is left adjoint to the inclusion of `Set.Ici a`, and this adjunction is a
Galois insertion. -/
def iciSup (a : L) :
    GaloisInsertion (fun x ↦ (⟨x ⊔ a, le_sup_right⟩ : Set.Ici a))
      (Subtype.val : Set.Ici a → L) :=
  (show GaloisConnection (fun x ↦ (⟨x ⊔ a, le_sup_right⟩ : Set.Ici a))
      (Subtype.val : Set.Ici a → L) from
    fun _ y ↦ ⟨fun h ↦ le_sup_left.trans (Subtype.coe_le_coe.mpr h),
      fun h ↦ Subtype.coe_le_coe.mp (sup_le h y.property)⟩).toGaloisInsertion
      fun _ ↦ le_sup_left

end GaloisInsertion
