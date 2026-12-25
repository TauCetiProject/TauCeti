/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Sequences

/-!
# Closed conditions holding almost everywhere

The constants for which an inequality holds almost everywhere form a closed set: a limit of a
sequence of such constants satisfies it off the union of countably many null sets.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The constants `K` with `b ≤ K c` almost everywhere form a closed set. -/
theorem isClosed_setOf_ae_le_mul {α M : Type*} [FunLike M (Set α) ℝ≥0∞] [OuterMeasureClass M α]
    {μ : M} (b c : α → ℝ) : IsClosed {K : ℝ | ∀ᵐ x ∂μ, b x ≤ K * c x} := by
  refine IsSeqClosed.isClosed fun u K hu hK ↦ ?_
  filter_upwards [ae_all_iff.2 hu] with x hx
  exact ge_of_tendsto' (hK.mul_const (c x)) hx

end TauCeti
