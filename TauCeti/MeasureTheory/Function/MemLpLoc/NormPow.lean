/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Powers of the norm of a locally `Lᵖ` function

If `f` is locally `Lᵖ`, then `‖f‖ ^ k` is locally `L^{p/k}` for every natural number `k`
(`TauCeti.MemLpLoc.norm_pow_div`). For `k = 0` the function is the constant `1`, and the
statement holds for every measure finite on compact sets.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  {μ : Measure X} {p : ℝ≥0∞} {U : Set X} {f : X → F}

/-- The `k`-th power of the norm of a locally `Lᵖ` function is locally `L^{p/k}`. -/
theorem MemLpLoc.norm_pow_div [IsFiniteMeasureOnCompacts μ] (hf : MemLpLoc p U f μ) (k : ℕ) :
    MemLpLoc (p / k) U (fun x ↦ ‖f x‖ ^ k) μ := by
  refine memLpLoc_iff.2 fun K hK hc ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hc.measure_ne_top
    simpa only [pow_zero] using memLp_const (1 : ℝ)
  · simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using
      (memLpLoc_iff.1 hf K hK hc).norm_rpow_div (q := k) (.inr (Nat.cast_ne_zero.2 hk))
        (ENNReal.natCast_ne_top k)

end TauCeti
