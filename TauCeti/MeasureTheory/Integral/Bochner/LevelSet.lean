/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Replacing a weight with values in `[0, 1]` by the indicator of a level set

A measurable weight `w` with values in `[0, 1]` is, up to a uniform error `1 / N`, the average of
the indicators of its level sets `{j / N < w}` for `j < N`. So, for an integrable function `Z`, the
integral `∫ w Z` is at most the integral of `Z` over one of these level sets, up to an arbitrarily
small error (`MeasureTheory.exists_measurableSet_integral_mul_le_setIntegral_add`). The level sets
are measurable for every σ-algebra for which `w` is, and nothing is assumed on the measure. On a
sub-σ-algebra `m` for which conditional expectations exist, the set `{0 < E[Z | m]}` would do, with
no error.
-/

public section

open Finset

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {w Z : Ω → ℝ} {ε : ℝ}

/-- If `w` is an `m`-measurable weight with values in `[0, 1]` and `Z` is integrable, then `∫ w Z`
is at most the integral of `Z` over some `m`-measurable set, up to an arbitrarily small error. -/
theorem exists_measurableSet_integral_mul_le_setIntegral_add (hm : m ≤ mΩ) (hw : Measurable[m] w)
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (hZ : Integrable Z μ) (hε : 0 < ε) :
    ∃ A, MeasurableSet[m] A ∧ ∫ ω, w ω * Z ω ∂μ ≤ ∫ ω in A, Z ω ∂μ + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ ω, |Z ω| ∂μ) / ε)
  have hN0 : (0 : ℝ) < N := (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hε.le).trans_lt hN
  rw [div_lt_iff₀ hε] at hN
  let A (j : ℕ) : Set Ω := {ω | (j : ℝ) < N * w ω}
  have hA (j : ℕ) : MeasurableSet[m] (A j) :=
    measurableSet_lt measurable_const (measurable_const.mul hw)
  have hZA (j : ℕ) : Integrable ((A j).indicator Z) μ := hZ.indicator (hm _ (hA j))
  have hwZ : Integrable (fun ω ↦ w ω * Z ω) μ :=
    hZ.bdd_mul (c := 1) (hw.mono hm le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa [abs_of_nonneg (h0 ω)] using h1 ω)
  -- `N w` differs by at most `1` from the number of level sets containing the point
  have hle (ω : Ω) : N * (w ω * Z ω) ≤ ∑ j ∈ range N, (A j).indicator Z ω + |Z ω| := by
    have hcard : ∑ j ∈ range N, (A j).indicator Z ω = ⌈N * w ω⌉₊ * Z ω := by
      have hfilter : {j ∈ range N | ω ∈ A j} = range ⌈N * w ω⌉₊ := by
        ext j
        simp only [mem_filter, mem_range, A, Set.mem_ofPred_eq, Nat.lt_ceil, and_iff_right_iff_imp]
        exact fun h ↦ by exact_mod_cast h.trans_le (mul_le_of_le_one_right hN0.le (h1 ω))
      simp only [Set.indicator_apply]
      rw [← sum_filter, hfilter, sum_const, card_range, nsmul_eq_mul]
    rw [hcard, ← sub_le_iff_le_add', ← mul_assoc, ← sub_mul]
    refine (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)))
    · linarith [Nat.ceil_lt_add_one (mul_nonneg hN0.le (h0 ω))]
    · linarith [Nat.le_ceil (N * w ω)]
  have hint := integral_mono (hwZ.const_mul (N : ℝ))
    ((integrable_finsetSum _ fun j _ ↦ hZA j).add hZ.abs) hle
  simp only [Pi.add_apply] at hint
  rw [integral_const_mul, integral_add (integrable_finsetSum _ fun j _ ↦ hZA j) hZ.abs,
    integral_finsetSum _ fun j _ ↦ hZA j] at hint
  -- one of the `N` level sets does at least as well as the average
  obtain ⟨j, -, hj⟩ := exists_le_of_sum_le (s := range N) (f := fun _ ↦ ∫ ω, w ω * Z ω ∂μ)
    (g := fun j ↦ ∫ ω, (A j).indicator Z ω ∂μ + ε)
    (nonempty_range_iff.2 fun h ↦ by simp [h] at hN0) (by
      rw [sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
      linarith)
  exact ⟨A j, hA j, by rwa [integral_indicator (hm _ (hA j))] at hj⟩

end MeasureTheory
