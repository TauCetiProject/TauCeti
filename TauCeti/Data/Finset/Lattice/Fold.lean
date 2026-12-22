/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# Maxima and minima over a `Finset` viewed as a type

The maximum `s.sup' hs f` over a nonempty `Finset` equals the maximum of `f` over all elements of
the subtype `↥s` (`Finset.sup'_coe_sort`), and dually for the minimum `s.inf' hs f`
(`Finset.inf'_coe_sort`). These are the `sup'` and `inf'` analogues of Mathlib's
`Finset.prod_coe_sort`, and they let a maximum over a finite subset of an index set be read as a
maximum over a finite type, for instance as a maximum of the coordinates of a vector indexed
by `↥s`.
-/

public section

namespace Finset

/-- The maximum of `f` over all elements of the subtype `↥s` is its maximum over `s`. -/
theorem sup'_coe_sort {α β : Type*} [SemilatticeSup α] {s : Finset β} (hs : s.Nonempty)
    (f : β → α) :
    univ.sup' (univ_nonempty_iff.2 hs.to_subtype) (fun i : s ↦ f i) = s.sup' hs f :=
  le_antisymm (sup'_le _ _ fun i _ ↦ le_sup' f i.prop)
    (sup'_le _ _ fun t ht ↦ le_sup' (fun i : s ↦ f i) (mem_univ ⟨t, ht⟩))

/-- The minimum of `f` over all elements of the subtype `↥s` is its minimum over `s`. -/
theorem inf'_coe_sort {α β : Type*} [SemilatticeInf α] {s : Finset β} (hs : s.Nonempty)
    (f : β → α) :
    univ.inf' (univ_nonempty_iff.2 hs.to_subtype) (fun i : s ↦ f i) = s.inf' hs f :=
  sup'_coe_sort (α := αᵒᵈ) hs f

end Finset
