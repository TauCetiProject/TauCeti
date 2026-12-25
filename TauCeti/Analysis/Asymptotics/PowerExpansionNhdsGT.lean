/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries

/-!
# Uniqueness of finite power expansions along positive arguments

`TauCeti.eq_zero_of_isBigO_sum_pow_smul` says that a polynomial `∑ k < m, h ^ k • b k` that is
`O(h ^ m)` as `h → 0`, `h ≠ 0`, vanishes. This file proves the same for a real variable that tends
to `0` through positive values only, by substituting `h = x ^ 2`.

## Main results

* `TauCeti.eq_zero_of_isBigO_nhdsGT_sum_pow_smul`: the coefficients vanish.
-/

public section

open Asymptotics Filter Finset
open scoped Topology

namespace TauCeti

/-- If the polynomial `∑ k < m, h ^ k • b k` is `O(h ^ m)` as the real variable `h` tends to `0`
through positive values, then its coefficients vanish. -/
theorem eq_zero_of_isBigO_nhdsGT_sum_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {b : ℕ → E}
    (hb : (fun h : ℝ ↦ ∑ k ∈ range m, h ^ k • b k) =O[𝓝[>] 0] fun h ↦ h ^ m) :
    ∀ k < m, b k = 0 := by
  intro k hk
  have hsum (m : ℕ) (x : ℝ) : ∑ k ∈ range (2 * m), x ^ k • (if Even k then b (k / 2) else 0) =
      ∑ k ∈ range m, (x ^ 2) ^ k • b k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add_one, sum_range_succ, sum_range_succ, ih, sum_range_succ]
      simp [pow_mul]
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      exact sq_pos_of_ne_zero hx
  have h := eq_zero_of_isBigO_sum_pow_smul (𝕜 := ℝ) (m := 2 * m)
    (b := fun k ↦ if Even k then b (k / 2) else 0)
    ((hb.comp_tendsto hsq).congr (fun x ↦ (hsum m x).symm) fun x ↦ (pow_mul x 2 m).symm)
    (2 * k) (by omega)
  simpa using h

end TauCeti
