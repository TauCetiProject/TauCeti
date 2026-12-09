/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum
import TauCeti.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Uniform convergence of the direct Gaussian lattice series

For a fixed nonzero width, the direct Gaussian lattice series converges uniformly on a set of
centres exactly when that set is bounded. A term whose index is the integer part of the centre
stays bounded away from zero, so uniform convergence forces the integer parts to lie in a finite
set. In particular, the direct series cannot converge uniformly over all real centres.
-/

public section

open Bornology Set

namespace Real

/-- For a nonzero width, the direct Gaussian lattice series is uniformly summable on a set of
centres exactly when the set is bounded. -/
theorem summableUniformlyOn_gaussianLatticeSum_iff {s : ℝ} (hs : s ≠ 0) {S : Set ℝ} :
    SummableUniformlyOn
      (fun n : ℤ ↦ fun c : ℝ ↦ rexp (-((n : ℝ) - c) ^ 2 / (2 * s ^ 2))) S ↔
      IsBounded S := by
  refine ⟨fun h ↦ ?_, fun hS ↦ (hasSumUniformlyOn_gaussianLatticeSum hs hS).summableUniformlyOn⟩
  -- Every centre has a nearby term with a fixed positive lower bound.
  obtain ⟨t, ht⟩ := h.vanishing (Iio_mem_nhds (exp_pos (-(1 : ℝ) / (2 * s ^ 2))))
  refine ((isBounded_biUnion_finset t).mpr fun n _ ↦ Metric.isBounded_Ico (n : ℝ) (n + 1)).subset ?_
  intro c hc
  have hlo := Int.floor_le c
  have hhi := Int.lt_floor_add_one c
  refine mem_iUnion₂.mpr ⟨⌊c⌋, ?_, hlo, hhi⟩
  by_contra hn
  have hsmall := ht {⌊c⌋} (Finset.disjoint_singleton_left.mpr hn) c hc
  simp only [Finset.sum_singleton, mem_Iio, exp_lt_exp] at hsmall
  have hsq : ((⌊c⌋ : ℝ) - c) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_of_nonpos (sub_nonpos.mpr hlo)]
    linarith
  exact (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)).not_gt hsmall

end Real
