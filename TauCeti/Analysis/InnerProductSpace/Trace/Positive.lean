/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension

/-!
# Metric trace of positive semidefinite forms

A symmetric bilinear form on a finite-dimensional real inner product space that is nonnegative on
the diagonal has nonnegative metric trace, and it vanishes when its metric trace is zero: every
unit vector belongs to an orthonormal basis, in which the trace is a sum of nonnegative diagonal
values.

## Main results

* `LinearMap.BilinMap.metricTrace_nonneg`: a form that is nonnegative on the diagonal has
  nonnegative metric trace.
* `LinearMap.BilinMap.eq_zero_of_isSymm_of_metricTrace_eq_zero`: a symmetric form that is
  nonnegative on the diagonal and has zero metric trace is zero.
-/

public section

open Module

namespace LinearMap.BilinMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {B : LinearMap.BilinForm ℝ W}

/-- A bilinear form that is nonnegative on the diagonal has nonnegative metric trace. -/
theorem metricTrace_nonneg (hB : ∀ u, 0 ≤ B u u) : 0 ≤ metricTrace B := by
  rw [metricTrace_eq_sum B (stdOrthonormalBasis ℝ W)]
  exact Finset.sum_nonneg fun i _ => hB _

/-- A bilinear form that is nonnegative on the diagonal and has zero metric trace vanishes on the
diagonal. -/
theorem apply_self_eq_zero_of_metricTrace_eq_zero (hB : ∀ u, 0 ≤ B u u)
    (htr : metricTrace B = 0) (u : W) : B u u = 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ W = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (finrank_pos_iff_exists_ne_zero.mpr ⟨u, hu⟩).ne'
  obtain ⟨b, hb⟩ := TauCeti.exists_orthonormalBasis_fin_apply_zero_eq hn
    (e := ‖u‖⁻¹ • u) (norm_smul_inv_norm hu)
  have hsum := metricTrace_eq_sum B b
  rw [htr] at hsum
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hB (b i)).mp hsum.symm 0
    (Finset.mem_univ _)
  rw [hb] at h0
  have hne : ‖u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hu)
  simpa [hne] using h0

/-- A symmetric bilinear form that is nonnegative on the diagonal and has zero metric trace is
zero. -/
theorem eq_zero_of_isSymm_of_metricTrace_eq_zero (hsymm : B.IsSymm) (hB : ∀ u, 0 ≤ B u u)
    (htr : metricTrace B = 0) : B = 0 := by
  have hdiag := apply_self_eq_zero_of_metricTrace_eq_zero hB htr
  ext u v
  have h := hdiag (u + v)
  simp only [map_add, LinearMap.add_apply, hdiag, zero_add, add_zero] at h
  have hs : B v u = B u v := hsymm.eq v u
  rw [LinearMap.zero_apply, LinearMap.zero_apply]
  linarith

end LinearMap.BilinMap
