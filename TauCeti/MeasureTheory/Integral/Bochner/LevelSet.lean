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
integral `∫ w Z` is at most the integral of `Z` over one of these level sets, up to the error
`(∫ |Z|) / N`, which is arbitrarily small
(`MeasureTheory.exists_measurableSet_integral_mul_le_setIntegral_add`). It is enough that `w` takes
its values in `[0, 1]` almost everywhere. The level sets are measurable for every σ-algebra for
which `w` is, and nothing is assumed on the measure. On a sub-σ-algebra `m` for which conditional
expectations exist, the set `{0 < E[Z | m]}` would do, with no error.

Applied to each term of a finite sum, this extends a bound on the sums `∑ k ∈ s, ∫ ω in A k, Z k ω`,
over all events `A k` measurable for a σ-algebra `m k`, to the sums `∑ k ∈ s, ∫ ω, w k ω * Z k ω`
over all `m k`-measurable weights `w k` with values in `[0, 1]` almost everywhere
(`MeasureTheory.sum_integral_mul_le_of_forall_sum_setIntegral_le`).
-/

public section

open Finset

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {w Z : Ω → ℝ} {ε : ℝ}

/-- If `w` is an `m`-measurable weight with values in `[0, 1]` almost everywhere and `Z` is
integrable, then `∫ w Z` is at most the integral of `Z` over some `m`-measurable set, up to an
arbitrarily small error. -/
theorem exists_measurableSet_integral_mul_le_setIntegral_add (hm : m ≤ mΩ) (hw : Measurable[m] w)
    (h0 : 0 ≤ᵐ[μ] w) (h1 : w ≤ᵐ[μ] 1) (hZ : Integrable Z μ) (hε : 0 < ε) :
    ∃ A, MeasurableSet[m] A ∧ ∫ ω, w ω * Z ω ∂μ ≤ ∫ ω in A, Z ω ∂μ + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ ω, |Z ω| ∂μ) / ε)
  have hN0 : (0 : ℝ) < N := (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hε.le).trans_lt hN
  rw [div_lt_iff₀ hε] at hN
  let A (j : ℕ) : Set Ω := {ω | (j : ℝ) < N * w ω}
  have hA (j : ℕ) : MeasurableSet[m] (A j) :=
    measurableSet_lt measurable_const (measurable_const.mul hw)
  have hZA (j : ℕ) : Integrable ((A j).indicator Z) μ := hZ.indicator (hm _ (hA j))
  have hwZ : Integrable (fun ω ↦ w ω * Z ω) μ :=
    hZ.bdd_mul (c := 1) (hw.mono hm le_rfl).aestronglyMeasurable (by
      filter_upwards [h0, h1] with ω h0 h1
      simpa [abs_of_nonneg h0] using h1)
  -- `N w` differs by at most `1` from the number of level sets containing the point
  have hle : ∀ᵐ ω ∂μ, N * (w ω * Z ω) ≤ ∑ j ∈ range N, (A j).indicator Z ω + |Z ω| := by
    filter_upwards [h0, h1] with ω h0 h1
    have hcard : ∑ j ∈ range N, (A j).indicator Z ω = ⌈N * w ω⌉₊ * Z ω := by
      have hfilter : {j ∈ range N | ω ∈ A j} = range ⌈N * w ω⌉₊ := by
        ext j
        simp only [mem_filter, mem_range, A, Set.mem_ofPred_eq, Nat.lt_ceil, and_iff_right_iff_imp]
        exact fun h ↦ by exact_mod_cast h.trans_le (mul_le_of_le_one_right hN0.le h1)
      simp only [Set.indicator_apply]
      rw [← sum_filter, hfilter, sum_const, card_range, nsmul_eq_mul]
    rw [hcard, ← sub_le_iff_le_add', ← mul_assoc, ← sub_mul]
    refine (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)))
    · linarith [Nat.ceil_lt_add_one (mul_nonneg hN0.le h0)]
    · linarith [Nat.le_ceil (N * w ω)]
  have hint := integral_mono_ae (hwZ.const_mul (N : ℝ))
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

/-- If the sums over `k ∈ s` of the integrals of `Z k` over `m k`-measurable sets are at most `C`,
then so are the sums of the integrals of `w k * Z k`, for `m k`-measurable weights `w k` with values
in `[0, 1]` almost everywhere. -/
theorem sum_integral_mul_le_of_forall_sum_setIntegral_le {κ : Type*} {s : Finset κ}
    {m : κ → MeasurableSpace Ω} {Z w : κ → Ω → ℝ} {C : ℝ} (hm : ∀ k ∈ s, m k ≤ mΩ)
    (hZ : ∀ k ∈ s, Integrable (Z k) μ)
    (h : ∀ A : κ → Set Ω, (∀ k, MeasurableSet[m k] (A k)) →
      ∑ k ∈ s, ∫ ω in A k, Z k ω ∂μ ≤ C)
    (hw : ∀ k ∈ s, Measurable[m k] (w k)) (h0 : ∀ k ∈ s, 0 ≤ᵐ[μ] w k)
    (h1 : ∀ k ∈ s, w k ≤ᵐ[μ] 1) :
    ∑ k ∈ s, ∫ ω, w k ω * Z k ω ∂μ ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : 0 < ε / (#s + 1) := by positivity
  have hA (k : κ) : ∃ A, MeasurableSet[m k] A ∧
      (k ∈ s → ∫ ω, w k ω * Z k ω ∂μ ≤ ∫ ω in A, Z k ω ∂μ + ε / (#s + 1)) := by
    by_cases hk : k ∈ s
    · obtain ⟨A, hA, hle⟩ := exists_measurableSet_integral_mul_le_setIntegral_add (hm k hk)
        (hw k hk) (h0 k hk) (h1 k hk) (hZ k hk) hε'
      exact ⟨A, hA, fun _ ↦ hle⟩
    · exact ⟨∅, @MeasurableSet.empty _ (m k), fun h ↦ absurd h hk⟩
  choose A hA hle using hA
  calc ∑ k ∈ s, ∫ ω, w k ω * Z k ω ∂μ
      ≤ ∑ k ∈ s, (∫ ω in A k, Z k ω ∂μ + ε / (#s + 1)) := sum_le_sum hle
    _ ≤ C + ε := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        refine add_le_add (h A hA) ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end MeasureTheory
