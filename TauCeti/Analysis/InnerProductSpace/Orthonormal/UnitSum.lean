/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unimodular combinations of an orthonormal family

By Pythagoras, a combination `∑ i ∈ s, c i • v i` of members of an orthonormal family with
coefficients of norm one has norm `√(#s)` (`Orthonormal.norm_sum_smul_eq_sqrt_card`). Along an
orthonormal sequence the partial sums of `∑ c i • v i` therefore have norm `√n` and do not
converge (`Orthonormal.not_tendsto_sum_range_smul`), whatever the unimodular coefficients are.
For instance, independent random signs along an orthonormal sequence give a random series whose
every scalar test converges almost surely although the series itself diverges.
-/

public section

open Filter Finset Topology

namespace Orthonormal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {v : ι → E}

/-- A combination of members of an orthonormal family with coefficients of norm one has norm
the square root of the number of terms. -/
theorem norm_sum_smul_eq_sqrt_card (hv : Orthonormal 𝕜 v) {c : ι → 𝕜} {s : Finset ι}
    (hc : ∀ i ∈ s, ‖c i‖ = 1) : ‖∑ i ∈ s, c i • v i‖ = √(#s : ℝ) := by
  have hs : ∑ i ∈ s, ‖c i‖ ^ 2 = #s := by
    rw [sum_eq_card_nsmul fun i hi ↦ by rw [hc i hi, one_pow], nsmul_one]
  have h := hv.orthogonalFamily.norm_sum c s
  simp only [LinearIsometry.toSpanSingleton_apply, hs] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- Along an orthonormal sequence, the partial sums of a series with coefficients of norm one
have norms `√n` and therefore do not converge. -/
theorem not_tendsto_sum_range_smul {v : ℕ → E} (hv : Orthonormal 𝕜 v) {c : ℕ → 𝕜}
    (hc : ∀ i, ‖c i‖ = 1) (x : E) :
    ¬Tendsto (fun n ↦ ∑ i ∈ range n, c i • v i) atTop (𝓝 x) := by
  intro hx
  have hnorm : Tendsto (fun n : ℕ ↦ ‖∑ i ∈ range n, c i • v i‖) atTop atTop := by
    simp_rw [hv.norm_sum_smul_eq_sqrt_card fun i _ ↦ hc i, card_range]
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact not_isBoundedUnder_of_tendsto_atTop hnorm hx.norm.isBoundedUnder_le

end Orthonormal
