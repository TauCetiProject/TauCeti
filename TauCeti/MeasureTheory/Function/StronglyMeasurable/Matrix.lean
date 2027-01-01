/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi

/-!
# Strong measurability of matrix fields

A field of finite matrices is a.e. strongly measurable exactly when each of its entries is
(`Matrix.aestronglyMeasurable_iff_forall_apply`). The entries may lie in any topological space.
-/

public section

namespace Matrix

open MeasureTheory

/-- A field of finite matrices is a.e. strongly measurable exactly when each of its entries is. -/
theorem aestronglyMeasurable_iff_forall_apply {m n R X : Type*} [Finite m] [Finite n]
    [TopologicalSpace R] [MeasurableSpace X] {μ : Measure X} {a : X → Matrix m n R} :
    AEStronglyMeasurable a μ ↔ ∀ i j, AEStronglyMeasurable (fun x => a x i j) μ :=
  ⟨fun h i j => (continuous_id.matrix_elem i j).comp_aestronglyMeasurable h,
    -- The topology of `Matrix m n R` is by definition the product topology on `m → n → R`.
    fun h => .of_eval fun i => .of_eval (h i)⟩

end Matrix
