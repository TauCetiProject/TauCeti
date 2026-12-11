/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.IteratedTailIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.Asymptotics.Integration
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tail asymptotics of iterated improper tail integrals

This file records asymptotic integrability and decay bounds for `TauCeti.iteratedTailIntegral`
that do not depend on oscillatory cancellation.

## Main results

* `TauCeti.integrableOn_Ioi_and_isBigO_iteratedTailIntegral_one_of_isBigO_rpow`: a function
  `g : ℝ → E` locally integrable on `[a, ∞)` with `g =O[atTop] fun t ↦ t ^ (-M)` (`1 < M`) is
  Bochner integrable on `(a, ∞)`, and its first tail integral satisfies
  `iteratedTailIntegral g 1 =O[atTop] fun x ↦ x ^ (-B)` for every `B ≤ M - 1`.
-/

public section

namespace TauCeti

open Asymptotics Filter MeasureTheory Set

/-- Integrability and tail `O(x ^ (-B))` bound for a locally integrable function `g = O(t ^ (-M))`
with `1 < M` and `B ≤ M - 1`. -/
theorem integrableOn_Ioi_and_isBigO_iteratedTailIntegral_one_of_isBigO_rpow
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {a B M : ℝ} (hg_loc : LocallyIntegrableOn g (Ici a))
    (hM : 1 < M) (hBM : B ≤ M - 1) (hg : g =O[atTop] fun t : ℝ ↦ t ^ (-M)) :
    IntegrableOn g (Ioi a) ∧
      iteratedTailIntegral g 1 =O[atTop] fun x : ℝ ↦ x ^ (-B) := by
  have hint_a : IntegrableOn g (Ioi a) :=
    (hg_loc.integrableOn_of_isBigO_atTop hg
      (integrableAtFilter_rpow_atTop_iff.mpr (by linarith))).mono_set Ioi_subset_Ici_self
  have htail : iteratedTailIntegral g 1 =O[atTop] fun x : ℝ ↦ x ^ (-(M - 1)) := by
    refine hg.integral_Ioi_rpow.congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop a] with x hx
      exact (iteratedTailIntegral_one_eq_integral_Ioi
        (hint_a.mono_set (Ioi_subset_Ioi hx))).symm
    · exact Filter.Eventually.of_forall fun x ↦ congrArg (fun r : ℝ ↦ x ^ r) (by ring)
  exact ⟨hint_a, htail.trans (isBigO_rpow_rpow_atTop_of_le (neg_le_neg hBM))⟩

end TauCeti
