/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Lp.C0Ideal
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Indicator
import TauCeti.MeasureTheory.Measure.AddContent.Phillips
import TauCeti.MeasureTheory.Measure.AddContent.PointMass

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
projection of `ℓ^∞` onto `c₀`, for real or complex scalars. -/
theorem not_exists_projection_c0Ideal (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ P : lp (fun _ : ℕ => 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ => 𝕜) ∞,
      (∀ a, P a ∈ c0Ideal fun _ : ℕ => 𝕜) ∧ ∀ a ∈ c0Ideal fun _ : ℕ => 𝕜, P a = a := by
  rintro ⟨P, hP, hPid⟩
  let φ (n : ℕ) : lp (fun _ : ℕ => 𝕜) ∞ →L[𝕜] 𝕜 := evalCLM 𝕜 (fun _ : ℕ => 𝕜) ∞ n ∘L P
  have hφ (n : ℕ) : ‖φ n‖ ≤ ‖P‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun a => (norm_apply_le_norm ENNReal.top_ne_zero (P a) n).trans (P.le_opNorm a)
  have hμ (n : ℕ) (s : Set ℕ) : (φ n : _ →ₗ[𝕜] 𝕜).toAddContentℓInfty s =
      P (indicatorOne 𝕜 s) n := by
    simp [φ]
  have hB (n : ℕ) (s : Set ℕ) : ‖(φ n : _ →ₗ[𝕜] 𝕜).toAddContentℓInfty s‖ ≤ ‖P‖ :=
    ((φ n).norm_toAddContentℓInfty_le s).trans (hφ n)
  have hlim := TauCeti.tendsto_tsum_norm_addContent_singleton
    (fun n => (φ n : _ →ₗ[𝕜] 𝕜).toAddContentℓInfty) hB fun s => by
      have := mem_c0Ideal.mp (hP (indicatorOne 𝕜 s))
      rw [Nat.cofinite_eq_atTop] at this
      simpa only [hμ] using tendsto_zero_iff_norm_tendsto_zero.mpr this
  refine absurd (ge_of_tendsto' hlim fun n => ?_) (by norm_num : ¬ (1 : ℝ) ≤ 0)
  have hmem : indicatorOne 𝕜 {n} ∈ c0Ideal fun _ : ℕ => 𝕜 := by
    refine mem_c0Ideal.mpr (tendsto_const_nhds.congr' ?_)
    filter_upwards [(finite_singleton n).compl_mem_cofinite] with k hk
    simp [show k ≠ n from hk]
  have h1 : ‖(φ n : _ →ₗ[𝕜] 𝕜).toAddContentℓInfty {n}‖ = 1 := by
    rw [hμ, hPid _ hmem]
    simp
  rw [← h1]
  exact (summable_norm_addContent_singleton _ (hB n)).le_tsum n
    fun _ _ => norm_nonneg _

end lp
