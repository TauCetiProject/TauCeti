/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Discrete measurable space on integer partitions

`Nat.Partition.instMeasurableSpace` makes every set of partitions measurable.
-/

public section

/-- Integer partitions carry the discrete measurable structure. -/
instance Nat.Partition.instMeasurableSpace (n : ℕ) : MeasurableSpace (Nat.Partition n) := ⊤
