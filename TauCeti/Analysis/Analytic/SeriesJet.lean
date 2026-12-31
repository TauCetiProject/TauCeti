/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jets of scalar power series

The terms of each normalized derivative are given by `TauCeti.seriesHasseDerivTerm`.
The jet `TauCeti.seriesJet` sums them with a chosen summation filter and restores the
factorial. Inside the radius of convergence it agrees with the iterated derivative of
the sum function. Over the reals and complexes, both absolute convergence and convergence
of ordinary partial sums descend from each derivative order to the preceding one.
-/

public section

open scoped ENNReal Topology
open Filter SummationFilter

namespace TauCeti

/-- The `k`-th term of the order-`j` Hasse derivative of the power series with coefficients
`a` and centre `α`, evaluated at `μ`. Over a characteristic-zero field this is the
ordinary differentiated term divided by `j!`. -/
def seriesHasseDerivTerm {R : Type*} [Ring R] (a : ℕ → R) (α μ : R) (j k : ℕ) : R :=
  a k * (k.choose j : R) * (μ - α) ^ (k - j)

/-- The binomial coefficient in a differentiated term includes the normalization by `j!`. -/
theorem seriesHasseDerivTerm_def {R : Type*} [Ring R]
    (a : ℕ → R) (α μ : R) (j k : ℕ) :
    seriesHasseDerivTerm a α μ j k = a k * (k.choose j : R) * (μ - α) ^ (k - j) :=
  (rfl)

/-- The jet obtained by summing the termwise differentiated series with respect to `L`.
The corresponding component is zero if that differentiated series fails to sum. -/
noncomputable def seriesJet {R : Type*} [Ring R] [TopologicalSpace R] (a : ℕ → R) (α : R)
    (L : SummationFilter ℕ) (μ : R) (j : ℕ) : R :=
  (j.factorial : R) * ∑'[L] k, seriesHasseDerivTerm a α μ j k

/-- Each component is the scalar sum multiplied by the factorial of the derivative order. -/
theorem seriesJet_def {R : Type*} [Ring R] [TopologicalSpace R]
    (a : ℕ → R) (α : R) (L : SummationFilter ℕ) (μ : R) (j : ℕ) :
    seriesJet a α L μ j = (j.factorial : R) * ∑'[L] k, seriesHasseDerivTerm a α μ j k :=
  (rfl)

/-- A summable Hasse derivative series has sum given by the jet component divided by `j!`. -/
theorem _root_.Summable.hasSum_seriesJet {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜]
    {a : ℕ → 𝕜} {α μ : 𝕜} {j : ℕ} {L : SummationFilter ℕ}
    (h : Summable (seriesHasseDerivTerm a α μ j) L) :
    HasSum (seriesHasseDerivTerm a α μ j) (seriesJet a α L μ j / (j.factorial : 𝕜)) L := by
  rw [seriesJet_def, Nat.cast_comm j.factorial,
    mul_div_cancel_right₀ _ (by exact_mod_cast j.factorial_ne_zero)]
  exact h.hasSum

/-- For an unconditionally summable derivative series, the jet component agrees with the
unconditional jet component along any nontrivial summation filter finer than `atTop`. -/
theorem seriesJet_eq_of_summable {R : Type*} [Ring R] [TopologicalSpace R] [T2Space R]
    {a : ℕ → R} {α μ : R} {j : ℕ} {L : SummationFilter ℕ} [L.LeAtTop] [L.NeBot]
    (h : Summable (seriesHasseDerivTerm a α μ j)) :
    seriesJet a α L μ j = seriesJet a α (unconditional ℕ) μ j := by
  rw [seriesJet_def, seriesJet_def, tsum_eq_of_summable_unconditional h]

/-- The order-zero term is the original power series term. -/
@[simp]
theorem seriesHasseDerivTerm_zero_order {R : Type*} [Ring R]
    (a : ℕ → R) (α μ : R) (k : ℕ) :
    seriesHasseDerivTerm a α μ 0 k = a k * (μ - α) ^ k := by
  simp [seriesHasseDerivTerm_def]

/-- The zeroth component of the jet is the sum of the original power series. -/
@[simp]
theorem seriesJet_zero_order {R : Type*} [Ring R] [TopologicalSpace R]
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

/-- Strictly inside the radius of convergence, the series jet is the jet of the scalar sum
function. This applies both to unconditional summation and to ordinary partial sums. -/
theorem seriesJet_eq_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a : ℕ → 𝕜) {α μ : 𝕜} {L : SummationFilter ℕ} [L.LeAtTop] [L.NeBot]
    (h : ‖μ - α‖ₑ < (FormalMultilinearSeries.ofScalars 𝕜 a).radius) (j : ℕ) :
    seriesJet a α L μ j =
      iteratedDeriv j (fun z ↦ ∑' k, a k * (z - α) ^ k) μ := by
  rw [seriesJet_eq_of_summable (summable_seriesHasseDerivTerm_of_lt_radius a h j), seriesJet_def,
    ← tsum_mul_left,
    iteratedDeriv_comp_sub_const j (fun z ↦ ∑' k, a k * z ^ k) α]
  refine ((hasSum_iteratedDeriv_tsum_mul_pow a h j).congr_fun fun k ↦ ?_).tsum_eq
  rw [seriesHasseDerivTerm_def, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

private theorem seriesHasseDerivTerm_succ_relation {𝕜 : Type*} [RCLike 𝕜]
    (a : ℕ → 𝕜) (α μ : 𝕜) (j k : ℕ) :
    seriesHasseDerivTerm a α μ j (k + (j + 1)) =
      ((k : ℝ) + 1)⁻¹ •
        ((μ - α) * (j + 1 : 𝕜) * seriesHasseDerivTerm a α μ (j + 1) (k + (j + 1))) := by
  have hk : k + (j + 1) - j = k + 1 := by omega
  have hc : ((k + (j + 1)).choose (j + 1) : 𝕜) * (j + 1 : 𝕜) =
      ((k + (j + 1)).choose j : 𝕜) * (k + 1 : 𝕜) := by
    have hc := Nat.choose_succ_right_eq (k + (j + 1)) j
    rw [hk] at hc
    exact_mod_cast hc
  simp only [seriesHasseDerivTerm_def, hk, Nat.add_sub_cancel, pow_succ,
    RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_add, RCLike.ofReal_natCast,
    RCLike.ofReal_one, inv_mul_eq_div]
  rw [eq_div_iff (by exact_mod_cast k.succ_ne_zero : (k + 1 : 𝕜) ≠ 0)]
  linear_combination - (a (k + (j + 1)) * (μ - α) ^ k * (μ - α)) * hc

/-- Absolute summability of the termwise derivative of order `j + 1` implies absolute
summability at order `j`. -/
theorem _root_.Summable.seriesHasseDerivTerm_of_succ {𝕜 : Type*} [RCLike 𝕜]
    {a : ℕ → 𝕜} {α μ : 𝕜} {j : ℕ}
    (h : Summable (seriesHasseDerivTerm a α μ (j + 1))) :
    Summable (seriesHasseDerivTerm a α μ j) := by
  apply (summable_nat_add_iff (j + 1)).mp
  simp_rw [seriesHasseDerivTerm_succ_relation]
  have hs := ((summable_nat_add_iff (j + 1)).mpr h).mul_left ((μ - α) * (j + 1 : 𝕜))
  refine hs.smul_of_norm_bounded (M := 1) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hk : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  exact inv_le_one_of_one_le₀ hk

/-- Convergence of ordinary partial sums of the termwise derivative of order `j + 1`
implies convergence at order `j`. -/
theorem _root_.Summable.conditional_seriesHasseDerivTerm_of_succ {𝕜 : Type*} [RCLike 𝕜]
    {a : ℕ → 𝕜} {α μ : 𝕜} {j : ℕ}
    (h : Summable (seriesHasseDerivTerm a α μ (j + 1)) (conditional ℕ)) :
    Summable (seriesHasseDerivTerm a α μ j) (conditional ℕ) := by
  apply (summable_conditional_nat_add_iff (j + 1)).mp
  simp_rw [seriesHasseDerivTerm_succ_relation]
  have hs := ((summable_conditional_nat_add_iff (j + 1)).mpr h).mul_left ((μ - α) * (j + 1 : 𝕜))
  obtain ⟨_, ht⟩ := summable_conditional_nat_iff.mp hs
  obtain ⟨b, hb⟩ := ht.cauchySeq.isBounded_range.exists_norm_le
  have hanti : Antitone (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) :=
    fun i k hik ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hik 1)
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact summable_conditional_nat_iff.mpr (cauchySeq_tendsto_of_complete
    (hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hlim
      (fun n ↦ hb _ (Set.mem_range_self n))))

end TauCeti
