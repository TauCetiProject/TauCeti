/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Uniform
import TauCeti.Analysis.Convex.Segment
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riemann sums of Lipschitz functions

For a function `f` that is `K`-Lipschitz on `[a, b]`, the left Riemann sum over the uniform
partition of `[a, b]` into `n` cells differs from `∫_a^b f` by at most `K (b - a)² / n`
(`LipschitzOnWith.norm_smul_sum_sub_integral_le`): on each cell of length `h = (b - a) / n` the
integrand moves by at most `K h` from its value at the left endpoint, so the general
cell-oscillation bound `TauCeti.intervalIntegral.norm_riemannSum_sub_integral_le` applies. The
bound is uniform in every family of functions sharing a Lipschitz constant, which is what turns
pointwise Riemann-sum limits into locally uniform ones, for instance for the normalized Dirichlet
kernels `n⁻¹ ∑_{k<n} e^{2πiku/n} → ∫₀¹ e^{2πitu} dt`.
-/

public section

open MeasureTheory Set Finset
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Riemann sums of a Lipschitz function.** If `f` is `K`-Lipschitz on `[a, b]` and `n ≠ 0`,
the left Riemann sum `h ∑_{k<n} f(a + k h)` with mesh `h = (b - a) / n` is within
`K (b - a)² / n` of `∫_a^b f`. -/
theorem LipschitzOnWith.norm_smul_sum_sub_integral_le {f : ℝ → E} {K : ℝ≥0} {a b : ℝ}
    (hf : LipschitzOnWith K f (Icc a b)) (hab : a ≤ b) {n : ℕ} (hn : n ≠ 0) :
    ‖((b - a) / n) • ∑ k ∈ range n, f (a + k * ((b - a) / n)) - ∫ t in a..b, f t‖ ≤
      K * (b - a) ^ 2 / n := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hN1 : (0 : ℝ) < N + 1 := Nat.cast_add_one_pos N
  have hline (k : ℕ) :
      AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)) = a + k * ((b - a) / (N + 1 : ℝ)) := by
    rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  -- on each cell the integrand stays within `K h` of its value at the left endpoint
  have key := TauCeti.intervalIntegral.norm_riemannSum_sub_integral_le
    (hf.continuousOn.intervalIntegrable_of_Icc hab) N (M := K * ((b - a) / (N + 1 : ℝ)))
    fun k hk t ht ↦ by
      have hsub : uIcc (AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)))
          (AffineMap.lineMap a b (((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ))) ⊆ Icc a b := by
        rw [← uIcc_of_le hab]
        exact uIcc_subset_uIcc
          (TauCeti.lineMap_div_mem_uIcc (Nat.cast_nonneg k) (by exact_mod_cast hk.le))
          (TauCeti.lineMap_div_mem_uIcc (Nat.cast_nonneg _) (by exact_mod_cast hk))
      have hdiff : AffineMap.lineMap a b (((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ)) -
          AffineMap.lineMap a b ((k : ℝ) / (N + 1 : ℝ)) = (b - a) / (N + 1 : ℝ) := by
        rw [hline, hline]
        push_cast
        ring
      refine hf.norm_sub_le_of_le (hsub left_mem_uIcc) (hsub (uIoc_subset_uIcc ht)) ?_
      rw [← dist_eq_norm]
      refine (Real.dist_le_of_mem_uIcc left_mem_uIcc (uIoc_subset_uIcc ht)).trans_eq ?_
      rw [Real.dist_eq, abs_sub_comm, hdiff, abs_of_nonneg (div_nonneg (sub_nonneg.2 hab) hN1.le)]
  simp only [hline] at key
  push_cast
  refine key.trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.2 hab)]
  ring
