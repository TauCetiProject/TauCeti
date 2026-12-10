/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Mixed norms of scalar multiples of unit vectors of `ℓ¹`

Multiplying real functions `a j` by unit vectors `e_(U j)` of `ℓ¹`, at arbitrary indices
`U j`, does not change the `Lʳ` norm of the sum of their pointwise norms
(`TauCeti.eLpNorm_sum_eNorm_smul_lp_single_eq`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Multiplying real functions by unit vectors of `ℓ¹` leaves the `Lʳ` norm of the sum of their
pointwise norms unchanged. -/
theorem eLpNorm_sum_eNorm_smul_lp_single_eq {N : ℕ} (a : ℕ → Ω → ℝ) (U : ℕ → Ω → Fin N)
    (s : Finset ℕ) (r : ℝ≥0∞) :
    eLpNorm (fun ω => ∑ j ∈ s, ‖a j ω • (lp.single 1 (U j ω : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1)‖ₑ) r μ =
      eLpNorm (fun ω => ∑ j ∈ s, ‖a j ω‖ₑ) r μ := by
  congr 1
  ext ω
  refine sum_congr rfl fun j _ => ?_
  have h1 : ‖(lp.single 1 (U j ω : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1)‖ₑ = 1 := by
    rw [← ofReal_norm, lp.norm_single zero_lt_one, norm_one, ENNReal.ofReal_one]
  rw [eNorm_smul, h1, mul_one]

end TauCeti
