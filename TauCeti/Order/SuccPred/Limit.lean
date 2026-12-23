/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Limit
import TauCeti.Order.Monotone.Basic

/-!
# Limits as least upper bounds of strictly increasing families

A least upper bound of a strictly increasing family without a last index is not attained. So in a
linear order it is a successor prelimit. If the family is nonempty, it is a successor limit.

## Main results

* `StrictMono.notMem_range_of_isLUB`: a strictly increasing family, over an index type without a
  maximal element, does not attain a least upper bound.
* `StrictMono.isSuccPrelimit_of_isLUB`: a least upper bound of a strictly increasing family, over
  an index type without a maximal element, is a successor prelimit.
* `StrictMono.isSuccLimit_of_isLUB`: it is a successor limit if the index type is nonempty.
-/

public section

variable {ι α : Type*} [Preorder ι] [NoMaxOrder ι]

/-- A least upper bound of a strictly increasing family is not attained, when the index type has no
maximal element. -/
theorem StrictMono.notMem_range_of_isLUB [Preorder α] {f : ι → α} {a : α} (hf : StrictMono f)
    (ha : IsLUB (Set.range f) a) : a ∉ Set.range f :=
  fun ⟨i, hi⟩ => (hf.forall_lt_iff_mem_upperBounds_range.2 ha.1 i).ne hi

variable [LinearOrder α] {f : ι → α} {a : α}

/-- **A least upper bound of a strictly increasing family is a successor prelimit**, when the index
type has no maximal element. -/
theorem StrictMono.isSuccPrelimit_of_isLUB (hf : StrictMono f) (ha : IsLUB (Set.range f) a) :
    Order.IsSuccPrelimit a :=
  ha.isSuccPrelimit_of_notMem (hf.notMem_range_of_isLUB ha)

/-- **A least upper bound of a strictly increasing family is a successor limit**, when the index
type is nonempty and has no maximal element. -/
theorem StrictMono.isSuccLimit_of_isLUB [Nonempty ι] (hf : StrictMono f)
    (ha : IsLUB (Set.range f) a) : Order.IsSuccLimit a :=
  ha.isSuccLimit_of_notMem (Set.range_nonempty f) (hf.notMem_range_of_isLUB ha)
