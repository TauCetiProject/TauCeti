/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms

/-!
# The atoms of a product of orders

An atom of a product `∀ i, P i` of partial orders with `⊥` is an atom of one factor, with `⊥` in all
other coordinates (`Pi.isAtom_iff_eq_single` in Mathlib). This file records that such a function is
an atom only if its value in that factor is, and gives the resulting bijection between the atoms of
the product and the atoms of its factors.

## Main definitions

* `TauCeti.sigmaAtomEquiv`: the atoms of a product are the atoms of its factors.

## Main results

* `TauCeti.isAtom_update_bot_iff`: a function that is `⊥` except at `i` is an atom of the product
  exactly when its value at `i` is an atom.
-/

public section

open Function

namespace TauCeti

variable {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)] [∀ i, OrderBot (P i)]
  [DecidableEq ι] {i : ι}

/-- A function that is `⊥` except at `i` is an atom of the product exactly when its value at `i` is
an atom of the factor. -/
@[simp]
theorem isAtom_update_bot_iff {p : P i} :
    IsAtom (Function.update (⊥ : ∀ i, P i) i p) ↔ IsAtom p := by
  refine ⟨fun h => ?_, Pi.isAtom_single⟩
  obtain ⟨k, hk, -⟩ := Pi.isAtom_iff.1 h
  obtain rfl | hki := eq_or_ne k i
  · rwa [update_self] at hk
  · exact absurd (update_of_ne hki p ⊥) hk.1

variable (P) in
/-- The atoms of a product are the atoms of its factors, with `⊥` in all other coordinates. -/
noncomputable def sigmaAtomEquiv : (Σ i, {p : P i // IsAtom p}) ≃ {f : ∀ i, P i // IsAtom f} :=
  .ofBijective (fun x => ⟨Function.update ⊥ x.1 x.2, Pi.isAtom_single x.2.property⟩) <| by
    refine ⟨fun ⟨i, p, hp⟩ ⟨j, q, hq⟩ h => ?_, fun ⟨f, hf⟩ => ?_⟩
    · have h' : Function.update (⊥ : ∀ i, P i) i p = Function.update ⊥ j q := congrArg Subtype.val h
      obtain rfl | hij := eq_or_ne i j
      · obtain rfl := update_injective _ i h'
        rfl
      · have hpi := congrFun h' i
        rw [update_self, update_of_ne hij] at hpi
        exact absurd hpi hp.1
    · obtain ⟨i, p, hp, rfl⟩ := Pi.isAtom_iff_eq_single.1 hf
      exact ⟨⟨i, p, hp⟩, rfl⟩

@[simp]
theorem coe_sigmaAtomEquiv_apply (x : Σ i, {p : P i // IsAtom p}) :
    (sigmaAtomEquiv P x : ∀ i, P i) = Function.update ⊥ x.1 x.2 :=
  (rfl)

end TauCeti
