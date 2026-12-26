/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jets of scalar power series

The terms of each normalized derivative are given by `TauCeti.seriesHasseDerivTerm`.
The jet `TauCeti.seriesJet` sums them with a chosen summation filter and restores the
factorial. Inside the radius of convergence it agrees with the iterated derivative of
the sum function. Over the complex numbers, both absolute convergence and convergence
of ordinary partial sums descend from each derivative order to the preceding one.
-/

public section

open scoped ENNReal Topology
open Filter SummationFilter

namespace TauCeti

/-- The `k`-th term of the order-`j` Hasse derivative of the power series with coefficients
`a` and centre `α`, evaluated at `μ`. Over a characteristic-zero field this is the
ordinary differentiated term divided by `j!`. -/
def seriesHasseDerivTerm {R : Type*} [CommRing R] (a : ℕ → R) (α μ : R) (j k : ℕ) : R :=
  a k * (k.choose j : R) * (μ - α) ^ (k - j)

/-- The binomial coefficient in a differentiated term includes the normalization by `j!`. -/
theorem seriesHasseDerivTerm_def {R : Type*} [CommRing R]
    (a : ℕ → R) (α μ : R) (j k : ℕ) :
    seriesHasseDerivTerm a α μ j k = a k * (k.choose j : R) * (μ - α) ^ (k - j) :=
  (rfl)

/-- The jet obtained by summing the termwise differentiated series with respect to `L`.
The corresponding component is zero if that differentiated series fails to sum. -/
noncomputable def seriesJet {R : Type*} [CommRing R] [TopologicalSpace R] (a : ℕ → R) (α : R)
    (L : SummationFilter ℕ) (μ : R) (j : ℕ) : R :=
  (j.factorial : R) * ∑'[L] k, seriesHasseDerivTerm a α μ j k

/-- Each component is the scalar sum multiplied by the factorial of the derivative order. -/
theorem seriesJet_def {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : ℕ → R) (α : R) (L : SummationFilter ℕ) (μ : R) (j : ℕ) :
    seriesJet a α L μ j = (j.factorial : R) * ∑'[L] k, seriesHasseDerivTerm a α μ j k :=
  (rfl)

/-- The order-zero term is the original power series term. -/
@[simp]
theorem seriesHasseDerivTerm_zero_order {R : Type*} [CommRing R]
    (a : ℕ → R) (α μ : R) (k : ℕ) :
    seriesHasseDerivTerm a α μ 0 k = a k * (μ - α) ^ k := by
  simp [seriesHasseDerivTerm_def]

/-- The zeroth component of the jet is the sum of the original power series. -/
@[simp]
theorem seriesJet_zero_order {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : ℕ → R) (α μ : R) (L : SummationFilter ℕ) :
    seriesJet a α L μ 0 = ∑'[L] k, a k * (μ - α) ^ k := by
  simp [seriesJet_def]

/-- Every termwise Hasse derivative is summable strictly inside the scalar radius of
convergence. -/
theorem summable_seriesHasseDerivTerm_of_lt_radius {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a : ℕ → 𝕜) {α μ : 𝕜}
    (h : ‖μ - α‖ₑ < (FormalMultilinearSeries.ofScalars 𝕜 a).radius) (j : ℕ) :
    Summable (seriesHasseDerivTerm a α μ j) := by
  refine (hasSum_choose_mul_mul_pow_changeOrigin_ofScalars h j).summable.congr fun k ↦ ?_
  rw [seriesHasseDerivTerm_def, mul_comm (a k)]

/-- Strictly inside the radius of convergence, the unconditional series jet is the jet
of the scalar sum function. -/
theorem seriesJet_eq_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a : ℕ → 𝕜) {α μ : 𝕜}
    (h : ‖μ - α‖ₑ < (FormalMultilinearSeries.ofScalars 𝕜 a).radius) (j : ℕ) :
    seriesJet a α (unconditional ℕ) μ j =
      iteratedDeriv j (fun z ↦ ∑' k, a k * (z - α) ^ k) μ := by
  rw [seriesJet_def, ← tsum_mul_left,
    iteratedDeriv_comp_sub_const j (fun z ↦ ∑' k, a k * z ^ k) α]
  refine ((hasSum_iteratedDeriv_tsum_mul_pow a h j).congr_fun fun k ↦ ?_).tsum_eq
  rw [seriesHasseDerivTerm_def, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

private theorem seriesHasseDerivTerm_succ_relation (a : ℕ → ℂ) (α μ : ℂ) (j k : ℕ) :
    seriesHasseDerivTerm a α μ j (k + (j + 1)) =
      ((k : ℝ) + 1)⁻¹ •
        ((μ - α) * (j + 1 : ℂ) * seriesHasseDerivTerm a α μ (j + 1) (k + (j + 1))) := by
  have hk : k + (j + 1) - j = k + 1 := by omega
  have hc : ((k + (j + 1)).choose (j + 1) : ℂ) * (j + 1 : ℂ) =
      ((k + (j + 1)).choose j : ℂ) * (k + 1 : ℂ) := by
    have hc := Nat.choose_succ_right_eq (k + (j + 1)) j
    rw [hk] at hc
    exact_mod_cast hc
  simp only [seriesHasseDerivTerm_def, hk, Nat.add_sub_cancel, pow_succ, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    inv_mul_eq_div]
  rw [eq_div_iff (by exact_mod_cast k.succ_ne_zero : (k + 1 : ℂ) ≠ 0)]
  linear_combination - (a (k + (j + 1)) * (μ - α) ^ k * (μ - α)) * hc

/-- Over the complex numbers, absolute summability of the termwise derivative of order
`j + 1` implies absolute summability at order `j`. -/
theorem summable_seriesHasseDerivTerm_of_succ {a : ℕ → ℂ} {α μ : ℂ} {j : ℕ}
    (h : Summable (seriesHasseDerivTerm a α μ (j + 1))) :
    Summable (seriesHasseDerivTerm a α μ j) := by
  apply (summable_nat_add_iff (j + 1)).mp
  simp_rw [seriesHasseDerivTerm_succ_relation]
  have hs := (((summable_nat_add_iff (j + 1)).mpr h).mul_left ((μ - α) * (j + 1 : ℂ))).norm
  refine (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hk : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hk)

/-- If the original series terms tend to zero at a point, its distance to the centre is at
most the scalar radius of convergence. -/
theorem le_radius_of_seriesHasseDerivTerm_zero_tendsto {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {a : ℕ → 𝕜} {α μ : 𝕜}
    (h : Tendsto (seriesHasseDerivTerm a α μ 0) atTop (𝓝 0)) :
    ‖μ - α‖ₑ ≤ (FormalMultilinearSeries.ofScalars 𝕜 a).radius := by
  apply (FormalMultilinearSeries.ofScalars 𝕜 a).le_radius_of_tendsto (l := 0)
  simpa only [seriesHasseDerivTerm_zero_order, FormalMultilinearSeries.ofScalars_norm, coe_nnNorm,
    norm_mul, norm_pow, norm_zero] using h.norm

/-- Over the complex numbers, convergence of ordinary partial sums of the termwise derivative
of order `j + 1` implies convergence at order `j`. -/
theorem conditionallySummable_seriesHasseDerivTerm_of_succ {a : ℕ → ℂ} {α μ : ℂ} {j : ℕ}
    (h : Summable (seriesHasseDerivTerm a α μ (j + 1)) (conditional ℕ)) :
    Summable (seriesHasseDerivTerm a α μ j) (conditional ℕ) := by
  let f := seriesHasseDerivTerm a α μ (j + 1)
  let c := (μ - α) * (j + 1 : ℂ)
  obtain ⟨v, hv⟩ := summable_conditional_nat_iff.mp h
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, f (k + (j + 1))) =
      (∑ k ∈ Finset.range (n + (j + 1)), f k) - ∑ k ∈ Finset.range (j + 1), f k := by
    simpa only [Nat.add_comm (j + 1)] using (Finset.sum_range_add_sub_sum_range f (j + 1) n).symm
  have ht : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c * f (k + (j + 1))) atTop
      (𝓝 (c * (v - ∑ k ∈ Finset.range (j + 1), f k))) := by
    simpa only [← Finset.mul_sum, hsum, Function.comp_apply, f] using
      ((hv.comp (tendsto_add_atTop_nat (j + 1))).sub_const
        (∑ k ∈ Finset.range (j + 1), f k)).const_mul c
  obtain ⟨b, hb⟩ := ht.cauchySeq.isBounded_range.exists_norm_le
  have hanti : Antitone (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) :=
    fun i k hik ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hik 1)
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htail := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hlim
    (fun n ↦ hb _ (Set.mem_range_self n))
  have hentry (k : ℕ) : seriesHasseDerivTerm a α μ j ((j + 1) + k) =
      ((k : ℝ) + 1)⁻¹ • (c * f (k + (j + 1))) := by
    rw [Nat.add_comm (j + 1) k, seriesHasseDerivTerm_succ_relation]
  have hfull : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, seriesHasseDerivTerm a α μ j k) := by
    rw [← cauchySeq_shift (j + 1)]
    have hpartial (n : ℕ) : (∑ k ∈ Finset.range (n + (j + 1)), seriesHasseDerivTerm a α μ j k) =
        (∑ k ∈ Finset.range (j + 1), seriesHasseDerivTerm a α μ j k) +
          ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ • (c * f (k + (j + 1))) := by
      rw [Nat.add_comm n (j + 1), Finset.sum_range_add]
      simp only [hentry]
    simpa only [hpartial] using
      htail.const_add (x := ∑ k ∈ Finset.range (j + 1), seriesHasseDerivTerm a α μ j k)
  exact summable_conditional_nat_iff.mpr (cauchySeq_tendsto_of_complete hfull)

end TauCeti
