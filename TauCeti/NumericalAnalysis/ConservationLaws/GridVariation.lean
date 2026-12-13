/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.GridFunction
public import TauCeti.Topology.EMetricSpace.BoundedVariation
import Mathlib.Order.SuccPred.Int

/-!
# Grid variation as pointwise variation

The grid variation `TauCeti.gridTV v = ∑ⱼ ‖v (j + 1) - v j‖ₑ` of a grid function `v : ℤ → E` is
Mathlib's (pointwise) variation `eVariationOn v univ` of `v` on the linearly ordered set `ℤ`,
in `ℝ≥0∞` and including the case of infinite variation: a monotone finite sequence of integers
refines to consecutive integers, and the triangle inequality bounds every partition sum by the
sum of the consecutive jumps.

## Main results

* `TauCeti.gridTV_eq_eVariationOn`: `gridTV v = eVariationOn v univ`.

## References

* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, §6.7.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The grid variation of a grid function is its pointwise variation on `ℤ`, finite or not. -/
theorem gridTV_eq_eVariationOn (v : ℤ → E) : gridTV v = eVariationOn v univ := by
  simp only [gridTV_def, eVariationOn.univ_eq_tsum_edist_succ, Order.succ_eq_add_one,
    eDist_eq_eNorm_sub]

end TauCeti
