/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.Function

/-!
# Convexity of preimages of discs under the complex exponential

The preimage `exp ⁻¹' Metric.eball 0 r` of an open disc centered at the origin under `Complex.exp`
is a left half-plane `{v | ENNReal.ofReal (Real.exp v.re) < r}` (or empty / the whole plane), so
it is `ℝ`-convex (`Complex.convex_exp_preimage_eball`) and in particular preconnected.
-/

public section

open scoped ENNReal

namespace Complex

/-- The preimage of an open disc centered at `0` under `Complex.exp` is `ℝ`-convex. -/
theorem convex_exp_preimage_eball (r : ℝ≥0∞) :
    Convex ℝ (exp ⁻¹' Metric.eball (0 : ℂ) r) := by
  have hs : (exp ⁻¹' Metric.eball (0 : ℂ) r) =
      reLm ⁻¹' {x : ℝ | ENNReal.ofReal (Real.exp x) < r} := by
    ext v
    simp [← ofReal_norm, norm_exp]
  rw [hs]
  refine (Set.OrdConnected.convex ⟨fun x _ y hy t ht ↦ ?_⟩).linear_preimage _
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ht.2)).trans_lt hy

end Complex
