/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The integer part of the inverse of a vanishing function

If `f` tends to `0` through positive values, then `⌊1 / f⌋` tends to `∞` and is asymptotic to
`1 / f`. This is the usual passage from a small parameter to an integer cutoff.

## Main results

* `TauCeti.tendsto_natFloor_inv_atTop`: `⌊1 / f⌋ → ∞`.
* `TauCeti.tendsto_natFloor_inv_mul_self`: `⌊1 / f⌋ f → 1`.
-/

public section

open Filter Topology

namespace TauCeti

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
  [TopologicalSpace K] [OrderTopology K] {l : Filter ι} {f : ι → K}

/-- If `f` tends to `0` through positive values, then `⌊1 / f⌋` tends to `∞`. -/
theorem tendsto_natFloor_inv_atTop (hf : Tendsto f l (𝓝[>] 0)) :
    Tendsto (fun i ↦ ⌊(f i)⁻¹⌋₊) l atTop :=
  tendsto_nat_floor_atTop.comp hf.inv_tendsto_nhdsGT_zero

/-- If `f` tends to `0` through positive values, then `⌊1 / f⌋ * f` tends to `1`. -/
theorem tendsto_natFloor_inv_mul_self (hf : Tendsto f l (𝓝[>] 0)) :
    Tendsto (fun i ↦ ⌊(f i)⁻¹⌋₊ * f i) l (𝓝 1) :=
  ((tendsto_nat_floor_div_atTop (R := K)).comp hf.inv_tendsto_nhdsGT_zero).congr fun i ↦ by
    simp only [Function.comp_apply, Pi.inv_apply, div_inv_eq_mul]

end TauCeti
