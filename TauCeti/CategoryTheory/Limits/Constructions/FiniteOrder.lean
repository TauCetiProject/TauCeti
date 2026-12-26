/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Limits indexed by finite orders with a greatest element

A diagram with a greatest index lifts to the slice over its value there. The slice
has finite limits when the original category has pullbacks, and its forgetful
functor preserves the limit since the indexing category is connected.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  §5.22.
-/

universe u v w

namespace CategoryTheory.Limits

/-- Pullbacks suffice for limits indexed by a finite order with a greatest element. -/
public theorem hasLimit_of_finite_orderTop {P : Type u} [PartialOrder P] [OrderTop P] [Finite P]
    {C : Type v} [Category.{w} C] [HasPullbacks C] (F : P ⥤ C) : HasLimit F := by
  let := Fintype.ofFinite P
  have : IsConnected P := isConnected_of_isTerminal P isTerminalTop
  have : HasFiniteLimits (Over (F.obj ⊤)) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  let G : P ⥤ Over (F.obj ⊤) := Over.lift F (coconeOfDiagramTerminal isTerminalTop F).ι
  exact HasLimit.mk ⟨_, isLimitOfPreserves (Over.forget _) (limit.isLimit G)⟩

end CategoryTheory.Limits
