/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.Local.FirstOrder

/-!
# Comparison between `MemWkpLoc p Ω 1` and `MemW1pLoc p Ω`

On an open subset `Ω` of a real normed space `E` carrying a measure `μ`, the order-one local
Sobolev class `TauCeti.MemWkpLoc` (using the `MeasureSpace` determined by `μ`) coincides with the
first-order local Sobolev class `TauCeti.MemW1pLoc p Ω u μ`
(`TauCeti.memWkpLoc_one_iff_memW1pLoc`). Keeping this bridge apart from
`TauCeti.Analysis.Sobolev.Local.W1p` avoids loading the global `W1p` space or `TauCeti.eLpNormWkp`
when passing between the two local predicates.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

/-- On open subsets of a real normed space carrying a measure `μ`, the order-one class
`MemWkpLoc p Ω 1` (with respect to the `MeasureSpace` determined by `μ`) is `MemW1pLoc p Ω _ μ`. -/
@[simp]
theorem memWkpLoc_one_iff_memW1pLoc {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {Ω : Opens E} {u : E → F} :
    @MemWkpLoc E _ _ ⟨μ⟩ p Ω 1 F _ _ u ↔ MemW1pLoc p Ω u μ := by
  let : MeasureSpace E := ⟨μ⟩
  simp only [memWkpLoc_succ_iff_of_isOpen, memWkpLoc_zero_iff, memW1pLoc_iff]

end TauCeti
