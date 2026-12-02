/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Sets.Compacts

/-!
# The closed unit ball of `ℚ_p` as a compact open set

The closed unit ball `closedBall 0 1` of `ℚ_p`, whose points are the `p`-adic integers, is compact
(`ℚ_p` is proper) and open (`ℚ_p` is ultrametric). This file packages it as an element
`Padic.closedUnitBall` of `TopologicalSpace.CompactOpens ℚ_[p]`, the form in which compact open
sets enter indicator functions and Schwartz–Bruhat spaces.
-/

public noncomputable section

open Metric

namespace Padic

variable (p : ℕ) [Fact p.Prime]

/-- The closed unit ball of `ℚ_p`, that is `ℤ_p`, as a compact open subset of `ℚ_p`. -/
def closedUnitBall : TopologicalSpace.CompactOpens ℚ_[p] :=
  ⟨⟨closedBall 0 1, isCompact_closedBall 0 1⟩, IsUltrametricDist.isOpen_closedBall 0 one_ne_zero⟩

/-- The underlying set of `Padic.closedUnitBall p` is the closed unit ball. -/
@[simp]
theorem coe_closedUnitBall : (closedUnitBall p : Set ℚ_[p]) = closedBall 0 1 := by
  rw [closedUnitBall, TopologicalSpace.CompactOpens.coe_mk, TopologicalSpace.Compacts.coe_mk]

end Padic
