/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Unimodular combinations of an orthonormal family

By Pythagoras, a combination `∑ i ∈ s, c i • v i` of members of an orthonormal family with
coefficients of norm one has norm `√(#s)` (`Orthonormal.norm_sum_smul_eq_sqrt_card`). Along an
orthonormal sequence, the `n`-th partial sum of `∑ c i • v i` therefore has norm `√n`.
Its `k`-th coordinate equals `c k` once `n > k`. Each coordinate thus converges, but the limits
are not the coordinates of any single vector
(`Orthonormal.not_forall_tendsto_inner_sum_range_smul`). Hence the partial sums converge
neither weakly nor in norm.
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

/-- If the coordinates of the partial sums along an orthonormal sequence converge to those
of a single vector, then the coefficients are square summable. -/
theorem summable_norm_sq_of_tendsto_inner_sum_range_smul {v : ℕ → E} (hv : Orthonormal 𝕜 v)
    {c : ℕ → 𝕜} {x : E}
    (h : ∀ k, Tendsto (fun n ↦ inner 𝕜 (v k) (∑ i ∈ range n, c i • v i)) atTop
      (𝓝 (inner 𝕜 (v k) x))) : Summable fun i ↦ ‖c i‖ ^ 2 := by
  have heq (k : ℕ) : inner 𝕜 (v k) x = c k := by
    have hk : Tendsto (fun n ↦ inner 𝕜 (v k) (∑ i ∈ range n, c i • v i)) atTop
        (𝓝 (c k)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop k] with n hn
      exact (hv.inner_right_sum c (mem_range.mpr hn)).symm
    exact tendsto_nhds_unique (h k) hk
  simpa only [heq] using hv.inner_products_summable x

/-- Unimodular partial sums along an orthonormal sequence cannot converge against all
coordinate tests to the coordinates of one vector. In particular, they cannot converge weakly. -/
theorem not_forall_tendsto_inner_sum_range_smul {v : ℕ → E} (hv : Orthonormal 𝕜 v)
    {c : ℕ → 𝕜} (hc : ∀ i, ‖c i‖ = 1) (x : E) :
    ¬∀ k, Tendsto (fun n ↦ inner 𝕜 (v k) (∑ i ∈ range n, c i • v i)) atTop
      (𝓝 (inner 𝕜 (v k) x)) := by
  intro h
  have hs := hv.summable_norm_sq_of_tendsto_inner_sum_range_smul h
  simp [hc, summable_const_iff] at hs

/-- Along an orthonormal sequence, the partial sums of a series with coefficients of norm one
do not converge in norm to any vector. -/
theorem not_tendsto_sum_range_smul {v : ℕ → E} (hv : Orthonormal 𝕜 v) {c : ℕ → 𝕜}
    (hc : ∀ i, ‖c i‖ = 1) (x : E) :
    ¬Tendsto (fun n ↦ ∑ i ∈ range n, c i • v i) atTop (𝓝 x) := by
  intro hx
  exact hv.not_forall_tendsto_inner_sum_range_smul hc x fun k ↦ tendsto_const_nhds.inner hx

end Orthonormal
