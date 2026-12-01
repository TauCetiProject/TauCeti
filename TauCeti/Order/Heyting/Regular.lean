/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Heyting.Regular

/-!
# The complete Boolean algebra of regular elements of a frame

Mathlib equips the Heyting-regular elements `Heyting.Regular α` of a Heyting algebra `α` with a
Boolean algebra structure (`Heyting.Regular.instBooleanAlgebra`). When `α` is a frame (a complete
Heyting algebra), this Boolean algebra is complete: infima of regular elements are regular and
are computed in `α`, while suprema are the double-negation regularizations of suprema in `α`.
No atomicity is involved. For the frame of lower sets of a preorder of forcing conditions, this is
the regular-open Boolean completion used in forcing.

The instance extends Mathlib's Boolean algebra, so its order, top, bottom, binary infimum, binary
supremum, and complement are Mathlib's; only `sSup` and `sInf` are added, through the Galois
insertion `Heyting.Regular.gi`.

## Main declarations

* `Heyting.Regular.instCompleteBooleanAlgebra`: the regular elements of a frame form a complete
  Boolean algebra.
* `Heyting.Regular.coe_sSup`, `Heyting.Regular.coe_iSup`: suprema are regularized suprema in `α`.
* `Heyting.Regular.coe_sInf`, `Heyting.Regular.coe_iInf`: infima are infima in `α`.
* `Heyting.Regular.coe_iSup₂`, `Heyting.Regular.coe_iInf₂`: the same for doubly indexed families,
  with a single regularization around the supremum.

## References

* [Francis Borceux, *Handbook of Categorical Algebra III*][borceux-vol3]
-/

public section

namespace Heyting.Regular

variable {α : Type*} {ι : Sort*} {κ : ι → Sort*} [Order.Frame α]

/-- The Heyting-regular elements of a frame form a complete Boolean algebra. The finite Boolean
operations are those of `Heyting.Regular.instBooleanAlgebra`; infima are inherited from `α`
(`Heyting.Regular.coe_sInf`) and suprema are regularized suprema of `α`
(`Heyting.Regular.coe_sSup`). -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (Regular α) where
  __ := (inferInstance : BooleanAlgebra (Regular α))
  __ := gi.liftCompleteLattice

/-- A supremum of regular elements is the regularization of their supremum in `α`. -/
@[simp, norm_cast]
theorem coe_sSup (s : Set (Regular α)) : ((sSup s : Regular α) : α) = (⨆ a ∈ s, (a : α))ᶜᶜ := by
  -- By construction `sSup s` is the regularization of `sSup ((↑) '' s)`.
  rw [← sSup_image]
  rfl

/-- An infimum of regular elements is their infimum in `α`. -/
@[simp, norm_cast]
theorem coe_sInf (s : Set (Regular α)) : ((sInf s : Regular α) : α) = ⨅ a ∈ s, (a : α) := by
  -- By construction `sInf s` is `sInf ((↑) '' s)`, which is regular in a frame.
  rw [← sInf_image]
  rfl

/-- An indexed supremum of regular elements is the regularization of their supremum in `α`. -/
@[simp, norm_cast]
theorem coe_iSup (f : ι → Regular α) : ((⨆ i, f i : Regular α) : α) = (⨆ i, (f i : α))ᶜᶜ := by
  rw [iSup, coe_sSup, iSup_range]

/-- An indexed infimum of regular elements is their infimum in `α`. -/
@[simp, norm_cast]
theorem coe_iInf (f : ι → Regular α) : ((⨅ i, f i : Regular α) : α) = ⨅ i, (f i : α) := by
  rw [iInf, coe_sInf, iInf_range]

/-- A doubly indexed supremum of regular elements is the regularization of their supremum in `α`,
with a single regularization rather than one for each index. It takes priority over
`Heyting.Regular.coe_iSup`, which would regularize twice. -/
@[simp high, norm_cast]
theorem coe_iSup₂ (f : ∀ i, κ i → Regular α) :
    ((⨆ (i) (j), f i j : Regular α) : α) = (⨆ (i) (j), (f i j : α))ᶜᶜ := by
  rw [← coe_toRegular, (gi.gc.l_iSup₂ (f := fun i j ↦ (f i j : α)))]
  simp only [toRegular_coe]

/-- A doubly indexed infimum of regular elements is their infimum in `α`. -/
@[simp, norm_cast]
theorem coe_iInf₂ (f : ∀ i, κ i → Regular α) :
    ((⨅ (i) (j), f i j : Regular α) : α) = ⨅ (i) (j), (f i j : α) := by
  simp only [coe_iInf]

end Heyting.Regular
