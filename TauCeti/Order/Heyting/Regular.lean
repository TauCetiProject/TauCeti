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

Mathlib equips the Heyting-regular elements `Heyting.Regular α` of a Heyting algebra `α`, those
`a` with `aᶜᶜ = a`, with a Boolean algebra structure whose meets are computed in `α` and whose
joins are double-negation regularizations of joins in `α`. This file completes that picture for a
frame (complete Heyting algebra) `α`: the regular elements then form a complete Boolean algebra,
with infima inherited from `α` and suprema the regularizations of suprema in `α`. The structure
is obtained from Mathlib's Galois insertion `Heyting.Regular.gi` between the regularization map
`Heyting.Regular.toRegular` and the coercion, and extends Mathlib's `BooleanAlgebra` instance, so
its finite operations are the existing ones. No atomicity is assumed or produced.

We also record how the regularization map `toRegular : α →o Regular α` interacts with the
operations: it preserves `⊥`, `⊤`, `⊓`, `⊔`, `ᶜ`, `⇨`, and, for a frame, arbitrary suprema, and it
sends only `⊥` to `⊥`.

The main example is the frame of lower sets of a preorder of forcing conditions, whose regular
elements form its regular-open (Boolean) completion.

## Main declarations

* `Heyting.isRegular_sInf`, `Heyting.isRegular_iInf`: infima of regular elements are regular.
* `Heyting.Regular.instCompleteBooleanAlgebra`: for a frame `α`, `Heyting.Regular α` is a complete
  Boolean algebra.
* `Heyting.Regular.coe_sInf`, `Heyting.Regular.coe_sSup`: infima are inherited from `α`, suprema
  are double-negation regularizations of suprema in `α`.
* `Heyting.Regular.toRegular_sSup`, `Heyting.Regular.toRegular_iSup`: regularization preserves
  arbitrary suprema.
* `Heyting.Regular.toRegular_eq_bot_iff`: only `⊥` regularizes to `⊥`.

## References

* P. T. Johnstone, *Stone Spaces*, Cambridge University Press, 1982, Chapter II, on nuclei and
  the double-negation sublocale.
* T. Jech, *Set Theory*, third millennium edition, Springer, 2003, on regular open algebras and
  the Boolean completion of a partial order.
-/

public section

namespace Heyting

variable {ι : Sort*} {α : Type*}

namespace Regular

section HeytingAlgebra

variable [HeytingAlgebra α] {a b : α}

/-- Regularization is left adjoint to the coercion: `toRegular a ≤ b` exactly when `a ≤ b`. -/
theorem toRegular_le_iff {b : Regular α} : toRegular a ≤ b ↔ a ≤ b :=
  gi.gc a b

@[simp]
theorem toRegular_bot : toRegular (⊥ : α) = ⊥ :=
  coe_injective <| by simp

@[simp]
theorem toRegular_top : toRegular (⊤ : α) = ⊤ :=
  coe_injective <| by simp

@[simp]
theorem toRegular_inf (a b : α) : toRegular (a ⊓ b) = toRegular a ⊓ toRegular b :=
  coe_injective <| by simp [compl_compl_inf_distrib]

@[simp]
theorem toRegular_sup (a b : α) : toRegular (a ⊔ b) = toRegular a ⊔ toRegular b :=
  gi.gc.l_sup

@[simp]
theorem toRegular_compl (a : α) : toRegular aᶜ = (toRegular a)ᶜ :=
  coe_injective <| by simp

@[simp]
theorem toRegular_himp (a b : α) : toRegular (a ⇨ b) = toRegular a ⇨ toRegular b :=
  coe_injective <| by simp [compl_compl_himp_distrib]

/-- Only `⊥` regularizes to `⊥`: the regularization of a nonzero element is nonzero. -/
@[simp]
theorem toRegular_eq_bot_iff : toRegular a = ⊥ ↔ a = ⊥ := by
  refine ⟨fun h => le_bot_iff.1 ?_, fun h => h ▸ toRegular_bot⟩
  simpa using toRegular_le_iff.1 h.le

end HeytingAlgebra

end Regular

section Frame

variable [Order.Frame α]

/-- An infimum of regular elements of a frame is regular. -/
theorem isRegular_sInf {s : Set α} (hs : ∀ a ∈ s, IsRegular a) : IsRegular (sInf s) :=
  le_antisymm (le_sInf fun a ha => (hs a ha).eq ▸ compl_anti (compl_anti (sInf_le ha)))
    le_compl_compl

/-- An indexed infimum of regular elements of a frame is regular. -/
theorem isRegular_iInf {f : ι → α} (hf : ∀ i, IsRegular (f i)) : IsRegular (⨅ i, f i) :=
  isRegular_sInf <| Set.forall_mem_range.2 hf

namespace Regular

/-- The regular elements of a frame form a complete Boolean algebra. Infima are inherited from the
frame (`Heyting.Regular.coe_sInf`) and suprema are double-negation regularizations of suprema in
the frame (`Heyting.Regular.coe_sSup`); the finite operations are those of Mathlib's
`BooleanAlgebra (Heyting.Regular α)`. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (Regular α) :=
  { (inferInstance : BooleanAlgebra (Regular α)), gi.liftCompleteLattice with }

-- The complete Boolean algebra structure extends Mathlib's Boolean algebra structure on the nose.
example : (CompleteBooleanAlgebra.toBooleanAlgebra : BooleanAlgebra (Regular α)) =
    (inferInstance : BooleanAlgebra (Regular α)) :=
  rfl

/-- Infima of regular elements are computed in the frame. -/
@[simp, norm_cast]
theorem coe_sInf (s : Set (Regular α)) : ((sInf s : Regular α) : α) = sInf ((↑) '' s) :=
  rfl

/-- Suprema of regular elements are the double-negation regularizations of their suprema in the
frame. -/
@[simp, norm_cast]
theorem coe_sSup (s : Set (Regular α)) : ((sSup s : Regular α) : α) = (sSup ((↑) '' s))ᶜᶜ :=
  rfl

/-- Indexed infima of regular elements are computed in the frame. -/
@[simp, norm_cast]
theorem coe_iInf (f : ι → Regular α) : ((⨅ i, f i : Regular α) : α) = ⨅ i, (f i : α) := by
  simp only [iInf, coe_sInf, ← Set.range_comp, Function.comp_def]

/-- Indexed suprema of regular elements are the double-negation regularizations of their indexed
suprema in the frame. -/
@[simp, norm_cast]
theorem coe_iSup (f : ι → Regular α) : ((⨆ i, f i : Regular α) : α) = (⨆ i, (f i : α))ᶜᶜ := by
  simp only [iSup, coe_sSup, ← Set.range_comp, Function.comp_def]

/-- Regularization preserves arbitrary suprema. -/
theorem toRegular_sSup (s : Set α) : toRegular (sSup s) = ⨆ a ∈ s, toRegular a :=
  gi.gc.l_sSup

/-- Regularization preserves indexed suprema. -/
@[simp]
theorem toRegular_iSup (f : ι → α) : toRegular (⨆ i, f i) = ⨆ i, toRegular (f i) :=
  gi.gc.l_iSup

end Regular

end Frame

end Heyting
