/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Fin

/-!
# Predecessors in an enumeration of a finite type

An enumeration `σ : ι ≃ Fin (Fintype.card ι)` of a finite type places each element `i` at the
position `σ i`. The elements placed before `i` form the finset `σ.predecessors i`, which has
`σ i` elements (`Equiv.card_predecessors`).
-/

public section

open Finset

variable {ι : Type*} [Fintype ι]

namespace Equiv

/-- The elements placed before `i` in the enumeration `σ`. -/
def predecessors (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) : Finset ι :=
  {j | σ j < σ i}

@[simp]
theorem mem_predecessors {σ : ι ≃ Fin (Fintype.card ι)} {i j : ι} :
    j ∈ σ.predecessors i ↔ σ j < σ i := by
  simp [predecessors]

/-- The predecessors of `i` are the elements whose position, as a natural number, is less than
that of `i`. -/
theorem predecessors_eq_filter_val_lt (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    σ.predecessors i = ({j | (σ j : ℕ) < σ i} : Finset ι) := by
  ext j
  simp only [mem_predecessors, mem_filter, mem_univ, true_and, Fin.lt_def]

theorem notMem_predecessors_self (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    i ∉ σ.predecessors i := by
  simp

/-- An element has as many predecessors as its position. -/
@[simp]
theorem card_predecessors (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    #(σ.predecessors i) = σ i := by
  rw [card_equiv σ (t := Iio (σ i)) (by simp), Fin.card_Iio]

end Equiv
