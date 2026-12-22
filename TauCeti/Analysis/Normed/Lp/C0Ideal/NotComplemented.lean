/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Normed.Lp.C0Ideal
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Indicator
import TauCeti.MeasureTheory.Measure.AddContent.Phillips

/-!
# `c₀` is not complemented in `ℓ^∞`

There is no bounded linear projection `P` of `ℓ^∞` onto its closed subspace `c₀`. For such a `P` the
finitely additive measures `μ n s = (P 1_s) n` on `ℕ` are bounded by `‖P‖`, and
`μ n s → 0` for every `s` since `P 1_s ∈ c₀`. By Phillips' lemma `∑ k, |μ n {k}| → 0`, but
`μ n {n} = 1` since `P` fixes the unit vectors.

## Main statement

* `lp.not_exists_projection_c0Ideal`: `c₀` is not complemented in `ℓ^∞`.

## References

* R. S. Phillips, *On linear transformations*, Trans. Amer. Math. Soc. 48 (1940).
-/

public section

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace lp

/-- **Phillips' theorem**: `c₀` is not complemented in `ℓ^∞`, that is, there is no bounded linear
projection of `ℓ^∞` onto `c₀`. -/
theorem not_exists_projection_c0Ideal :
    ¬ ∃ P : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞,
      (∀ a, P a ∈ c0Ideal fun _ : ℕ => ℂ) ∧ ∀ a ∈ c0Ideal fun _ : ℕ => ℂ, P a = a := by
  rintro ⟨P, hP, hPid⟩
  let φ (n : ℕ) : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] ℂ := evalCLM ℂ (fun _ : ℕ => ℂ) ∞ n ∘L P
  have hφ (n : ℕ) : ‖φ n‖ ≤ ‖P‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun a => (norm_apply_le_norm ENNReal.top_ne_zero (P a) n).trans (P.le_opNorm a)
  have hμ (n : ℕ) (s : Set ℕ) : toAddContent (φ n : _ →ₗ[ℂ] ℂ) s = P (indicatorOne ℂ s) n := by
    rw [toAddContent_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      evalCLM_apply]
  have hB (n : ℕ) (s : Set ℕ) : ‖toAddContent (φ n : _ →ₗ[ℂ] ℂ) s‖ ≤ ‖P‖ :=
    (norm_toAddContent_le (φ n) s).trans (hφ n)
  have hlim := TauCeti.tendsto_tsum_norm_addContent_singleton
    (fun n => toAddContent (φ n : _ →ₗ[ℂ] ℂ)) hB fun s => by
      have := mem_c0Ideal.mp (hP (indicatorOne ℂ s))
      rw [Nat.cofinite_eq_atTop] at this
      simpa only [hμ] using tendsto_zero_iff_norm_tendsto_zero.mpr this
  refine absurd (ge_of_tendsto' hlim fun n => ?_) (by norm_num : ¬ (1 : ℝ) ≤ 0)
  have hmem : indicatorOne ℂ {n} ∈ c0Ideal fun _ : ℕ => ℂ := by
    refine mem_c0Ideal.mpr (tendsto_const_nhds.congr' ?_)
    filter_upwards [(finite_singleton n).compl_mem_cofinite] with k hk
    simp [indicatorOne_apply, show k ≠ n from hk]
  have h1 : ‖toAddContent (φ n : _ →ₗ[ℂ] ℂ) {n}‖ = 1 := by
    rw [hμ, hPid _ hmem]
    simp [indicatorOne_apply]
  rw [← h1]
  exact (TauCeti.summable_norm_addContent_singleton _ (hB n)).le_tsum n
    fun _ _ => norm_nonneg _

end lp
