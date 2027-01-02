/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice

/-!
# Unimodal functions and sequences

A function that is monotone on `[a, m]` and antitone on `[m, b]` is, on `[a, b]`, at least the
meet of its two end values, which is the smaller one in a linear order
(`MonotoneOn.inf_le_of_antitoneOn`).

A sequence `f : ℕ → α` in a preorder is **unimodal** (`TauCeti.IsUnimodal f`) when there is an
index `j` such that `f` is monotone on `Set.Iic j` and antitone on `Set.Ici j`. In particular,
every antitone sequence and every constant sequence is unimodal.

## Main definitions

* `TauCeti.IsUnimodal`: unimodality of a sequence `ℕ → α` in a preorder.

## Main results

* `MonotoneOn.inf_le_of_antitoneOn`: lower bound `f a ⊓ f b ≤ f r` on `[a, b]` for a function
  monotone on `[a, m]` and antitone on `[m, b]`.
* `TauCeti.isUnimodal_def`: characterization of `TauCeti.IsUnimodal` in terms of a peak index `j`.
* `TauCeti.isUnimodal_of_antitone`: every antitone sequence is unimodal.
* `TauCeti.isUnimodal_const`: every constant sequence is unimodal.
* `TauCeti.IsUnimodal.monotone_comp`: post-composition with a monotone map preserves unimodality.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Section 2.5.
* R. P. Stanley, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry*,
  Ann. New York Acad. Sci. 576 (1989), 500–535.
-/

public section

open Set

/-- If `f` is monotone on `[a, m]` and antitone on `[m, b]`, then `f a ⊓ f b ≤ f r` for every
`r ∈ [a, b]`. The point `m` may lie outside `[a, b]`. -/
theorem MonotoneOn.inf_le_of_antitoneOn {α β : Type*} [LinearOrder α] [SemilatticeInf β]
    {f : α → β} {a m b r : α} (hmono : MonotoneOn f (Icc a m))
    (hanti : AntitoneOn f (Icc m b)) (hr : r ∈ Icc a b) : f a ⊓ f b ≤ f r := by
  rcases le_total r m with hrm | hmr
  · exact inf_le_of_left_le (hmono ⟨le_rfl, hr.1.trans hrm⟩ ⟨hr.1, hrm⟩ hr.1)
  · exact inf_le_of_right_le (hanti ⟨hmr, hr.2⟩ ⟨hmr.trans hr.2, le_rfl⟩ hr.2)

namespace TauCeti

variable {α : Type*} [Preorder α]

/-- A sequence `f : ℕ → α` in a preorder is **unimodal** if it is monotone up to some index `j`
and antitone from `j` onwards. -/
def IsUnimodal (f : ℕ → α) : Prop :=
  ∃ j, MonotoneOn f (Set.Iic j) ∧ AntitoneOn f (Set.Ici j)

/-- A sequence `f : ℕ → α` is unimodal if and only if there is an index `j` such that `f` is
monotone on `Set.Iic j` and antitone on `Set.Ici j`. -/
theorem isUnimodal_def {f : ℕ → α} :
    IsUnimodal f ↔ ∃ j, MonotoneOn f (Set.Iic j) ∧ AntitoneOn f (Set.Ici j) :=
  Iff.rfl

/-- Every antitone sequence is unimodal (peaking at `0`). -/
theorem isUnimodal_of_antitone {f : ℕ → α} (hf : Antitone f) : IsUnimodal f :=
  ⟨0, fun _ ha _ hb _ ↦ by
      rw [Nat.le_zero.1 (Set.mem_Iic.1 ha), Nat.le_zero.1 (Set.mem_Iic.1 hb)],
    hf.antitoneOn _⟩

/-- Every constant sequence is unimodal. -/
@[simp]
theorem isUnimodal_const (a : α) : IsUnimodal (fun _ : ℕ ↦ a) :=
  isUnimodal_of_antitone antitone_const

/-- Applying a monotone map preserves unimodality of a sequence. -/
theorem IsUnimodal.monotone_comp {β : Type*} [Preorder β] {f : ℕ → α} (hf : IsUnimodal f)
    {g : α → β} (hg : Monotone g) : IsUnimodal (g ∘ f) := by
  obtain ⟨j, hinc, hdec⟩ := hf
  exact ⟨j, hg.comp_monotoneOn hinc, hg.comp_antitoneOn hdec⟩

end TauCeti
