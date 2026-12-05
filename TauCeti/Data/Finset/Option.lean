/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Option
public import Mathlib.Order.Monotone.Defs

/-!
# Monotone maps on the subsets of `Option α`

A subset of `Option α` is a subset `s` of `α`, embedded through `some`, together with the choice
of whether `none` belongs to it. Accordingly, a monotone map `f` on `Finset (Option α)` is the same
as a pair `g ≤ h` of monotone maps on `Finset α`: `g s = f (s.map some)` and
`h s = f (insertNone s)`. Iterating this over `Option (Fin n) ≃ Fin (n + 1)` describes monotone
Boolean functions of `n + 1` variables through pairs of monotone Boolean functions of `n`
variables, which gives the standard recursion for Dedekind numbers.

## Main definitions

* `Finset.monotoneOptionEquiv`: monotone maps on `Finset (Option α)` correspond to pairs `g ≤ h` of
  monotone maps on `Finset α`.
-/

public section

namespace Finset

variable {α β : Type*} [DecidableEq α] [Preorder β]

/-- Monotone maps on the subsets of `Option α` correspond to pairs `g ≤ h` of monotone maps on the
subsets of `α`: `g` records the values on the subsets not containing `none`, and `h` those on the
subsets containing it. -/
def monotoneOptionEquiv :
    {f : Finset (Option α) → β // Monotone f} ≃
      {p : {g : Finset α → β // Monotone g} × {g : Finset α → β // Monotone g} // p.1 ≤ p.2} where
  toFun f := ⟨(⟨fun s ↦ f.val (s.map .some), f.property.comp fun _ _ ↦ map_subset_map.2⟩,
      ⟨fun s ↦ f.val (insertNone s), f.property.comp insertNone.monotone⟩),
    fun s ↦ f.property fun x hx ↦ by cases x <;> simp_all⟩
  invFun p := ⟨fun s ↦ if none ∈ s then p.val.2.val (eraseNone s) else p.val.1.val (eraseNone s),
    fun s t hst ↦ by
      by_cases hs : none ∈ s
      · simpa [hs, hst hs] using p.val.2.property (eraseNone.monotone hst)
      · by_cases ht : none ∈ t
        · simpa [hs, ht] using
            (p.val.1.property (eraseNone.monotone hst)).trans (p.property (eraseNone t))
        · simpa [hs, ht] using p.val.1.property (eraseNone.monotone hst)⟩
  left_inv f := Subtype.ext <| funext fun s ↦ by
    by_cases hs : none ∈ s
    · simp [hs, insert_eq_of_mem hs]
    · simp [hs]
  right_inv p := by ext <;> simp

@[simp]
theorem monotoneOptionEquiv_apply_fst (f : {f : Finset (Option α) → β // Monotone f})
    (s : Finset α) : (monotoneOptionEquiv f).val.1.val s = f.val (s.map .some) :=
  (rfl)

@[simp]
theorem monotoneOptionEquiv_apply_snd (f : {f : Finset (Option α) → β // Monotone f})
    (s : Finset α) : (monotoneOptionEquiv f).val.2.val s = f.val (insertNone s) :=
  (rfl)

@[simp]
theorem monotoneOptionEquiv_symm_apply_of_none_mem
    (p : {p : {g : Finset α → β // Monotone g} × {g : Finset α → β // Monotone g} // p.1 ≤ p.2})
    {s : Finset (Option α)} (hs : none ∈ s) :
    (monotoneOptionEquiv.symm p).val s = p.val.2.val (eraseNone s) :=
  ite_eq_left hs

@[simp]
theorem monotoneOptionEquiv_symm_apply_of_none_notMem
    (p : {p : {g : Finset α → β // Monotone g} × {g : Finset α → β // Monotone g} // p.1 ≤ p.2})
    {s : Finset (Option α)} (hs : none ∉ s) :
    (monotoneOptionEquiv.symm p).val s = p.val.1.val (eraseNone s) :=
  ite_eq_right hs

end Finset
