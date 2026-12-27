/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Dirichlet

/-!
# Splitting the sharp Perron zero sum for zeta

For `x ≥ 1`, the weighted sum over any subset of zeros with `|Im ρ| ≤ T` satisfying
`Re ρ ≤ θ` is at most `C x^θ log(T+2)^2`. The critical-line split applies this bound
with `θ = 1/2`.

The zeros to the left of the critical line contribute an error bounded by the square root
of the cutoff times a logarithmic square. For the other zeros we keep the individual powers
of the cutoff, so they can be summed using zero-density bounds for a family of L-functions.
All sums count zeros with multiplicity, including zeros on the height boundary.

For the sharp Perron kernel see Davenport, *Multiplicative Number Theory*, 3rd ed., §17.
For estimating the terms to the right of the critical line by density in progression
estimates see Gallagher, *A large sieve density estimate near σ = 1*, §4.
-/

public section

open Complex Finset
open scoped Real

namespace TauCeti.LFunctions

/-- The sum of reciprocal norms of nontrivial zeta zeros up to absolute height `T`,
counted with multiplicity, is bounded by an absolute constant times `log (T + 2)^2`.
The weight is not capped near the origin. -/
theorem exists_sum_zetaZeroMult_mul_inv_norm_le :
    ∃ C > (0 : ℝ), ∀ T : ℝ,
      ∑ ρ ∈ zetaZerosWithinHeight T, (zetaZeroMult ρ : ℝ) * ‖ρ‖⁻¹ ≤
        C * Real.log (T + 2) ^ 2 := by
  obtain ⟨A, hA, hcount⟩ := exists_sum_analyticOrderNatAt_LFunction_mul_min_inv_norm_le
  let B := 1 + ∑ ρ ∈ zetaZerosWithinHeight 1, ‖ρ‖⁻¹
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B * A, by positivity, fun T ↦ ?_⟩
  -- Specialize the capped reciprocal bound to the primitive character of conductor one.
  have hχ := hcount (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one T (zetaZerosWithinHeight T) (fun ρ hρ ↦ by
      obtain ⟨hm, ht⟩ := mem_zetaZerosWithinHeight.mp hρ
      exact ⟨Set.Ioo_subset_Icc_self (re_mem_Ioo_of_zetaZeroMult_ne_zero hm), ht⟩)
  rw [DirichletCharacter.LFunction_modOne_eq] at hχ
  have hcap : ∑ ρ ∈ zetaZerosWithinHeight T, (zetaZeroMult ρ : ℝ) * min 1 ‖ρ‖⁻¹ ≤
      A * Real.log (T + 2) ^ 2 := by
    simp only [Nat.cast_one, one_mul] at hχ
    refine le_trans (sum_le_sum fun ρ hρ ↦ le_of_eq ?_) hχ
    rw [zetaZeroMult_eq_analyticOrderNatAt_riemannZeta
      (Gammaℝ_ne_zero_of_re_pos
        (re_mem_Ioo_of_zetaZeroMult_ne_zero (mem_zetaZerosWithinHeight.mp hρ).1).1)]
  -- Only zeros in the fixed unit-height window can have reciprocal weight greater than one.
  have hweight (ρ : ℂ) (hm : zetaZeroMult ρ ≠ 0) : ‖ρ‖⁻¹ ≤ B * min 1 ‖ρ‖⁻¹ := by
    by_cases hn : 1 ≤ ‖ρ‖
    · rw [min_eq_right (inv_le_one_of_one_le₀ hn)]
      exact le_mul_of_one_le_left (by positivity) hB
    · have hp : 0 < ‖ρ‖ := (re_mem_Ioo_of_zetaZeroMult_ne_zero hm).1.trans_le (re_le_norm _)
      have h₁ : ρ ∈ zetaZerosWithinHeight 1 :=
        mem_zetaZerosWithinHeight.mpr ⟨hm, (abs_im_le_norm _).trans (le_of_not_ge hn)⟩
      rw [min_eq_left ((one_le_inv₀ hp).mpr (le_of_not_ge hn)), mul_one]
      exact (single_le_sum (f := fun z : ℂ ↦ ‖z‖⁻¹) (fun _ _ ↦ by positivity) h₁).trans
        (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ∑ ρ ∈ zetaZerosWithinHeight T, B * ((zetaZeroMult ρ : ℝ) * min 1 ‖ρ‖⁻¹) := by
      refine sum_le_sum fun ρ hρ ↦ ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hweight ρ (mem_zetaZerosWithinHeight.mp hρ).1)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcap (by positivity)

/-- Any subset of the zeros through height `T` with `Re ρ ≤ θ` contributes at most
`C x ^ θ log (T + 2)^2` to the sum of absolute values of the sharp Perron terms.
The constant is uniform in the subset, its real-part bound, the height and the cutoff. -/
theorem exists_sum_zetaZeroMult_mul_rpow_div_norm_le :
    ∃ C > (0 : ℝ), ∀ {x θ T : ℝ}, 1 ≤ x → ∀ s : Finset ℂ, s ⊆ zetaZerosWithinHeight T →
      (∀ ρ ∈ s, ρ.re ≤ θ) →
      ∑ ρ ∈ s, (zetaZeroMult ρ : ℝ) * (x ^ ρ.re / ‖ρ‖) ≤ C * x ^ θ * Real.log (T + 2) ^ 2 := by
  obtain ⟨C, hC, hcount⟩ := exists_sum_zetaZeroMult_mul_inv_norm_le
  refine ⟨C, hC, fun {x θ T} hx s hs hθ ↦ ?_⟩
  calc
    _ ≤ ∑ ρ ∈ s, x ^ θ * ((zetaZeroMult ρ : ℝ) * ‖ρ‖⁻¹) := by
      refine sum_le_sum fun ρ hρ ↦ ?_
      rw [div_eq_mul_inv, ← mul_left_comm (zetaZeroMult ρ : ℝ)]
      gcongr
      exact hθ ρ hρ
    _ ≤ x ^ θ * (C * Real.log (T + 2) ^ 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)).trans (hcount T))
        (Real.rpow_nonneg (zero_le_one.trans hx) _)
    _ = _ := by ring

/-- Split the sharp Perron zero sum at `Re ρ = 1/2`. The left part costs at most
`C √x log (T + 2)^2`; the right part retains the individual powers `x ^ Re ρ` with
coefficient at most two, retaining the zero multiplicities in both bounds. -/
theorem exists_norm_sum_zetaZeroMult_mul_cpow_div_le :
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 1 ≤ x → ∀ T : ℝ,
      ‖∑ ρ ∈ zetaZerosWithinHeight T, (zetaZeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        C * √x * Real.log (T + 2) ^ 2 +
          ∑ ρ ∈ (zetaZerosWithinHeight T).filter (fun ρ ↦ 1 / 2 ≤ ρ.re),
            (zetaZeroMult ρ : ℝ) * (2 * x ^ ρ.re) := by
  obtain ⟨C, hC, hcount⟩ := exists_sum_zetaZeroMult_mul_rpow_div_norm_le
  refine ⟨C, hC, fun {x} hx T ↦ ?_⟩
  let S := zetaZerosWithinHeight T
  have hleft : ∑ ρ ∈ S with ¬1 / 2 ≤ ρ.re,
      (zetaZeroMult ρ : ℝ) * (x ^ ρ.re / ‖ρ‖) ≤ C * √x * Real.log (T + 2) ^ 2 := by
    rw [Real.sqrt_eq_rpow]
    exact hcount hx _ (filter_subset _ _) fun ρ hρ ↦ le_of_not_ge (mem_filter.mp hρ).2
  have hright : ∀ ρ : ℂ, 1 / 2 ≤ ρ.re → x ^ ρ.re / ‖ρ‖ ≤ 2 * x ^ ρ.re := by
    intro ρ hρ
    have hn : (1 / 2 : ℝ) ≤ ‖ρ‖ := hρ.trans (re_le_norm _)
    rw [div_eq_mul_inv, mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by norm_num) hn).trans_eq (by norm_num))
      (Real.rpow_nonneg (zero_le_one.trans hx) _)
  calc
    _ ≤ ∑ ρ ∈ S, (zetaZeroMult ρ : ℝ) * (x ^ ρ.re / ‖ρ‖) := by
      simpa only [norm_mul, Complex.norm_natCast, norm_div,
        norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)] using
        (norm_sum_le (s := S) (fun ρ ↦ (zetaZeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)))
    _ ≤ _ := by
      rw [← sum_filter_add_sum_filter_not S (fun ρ ↦ 1 / 2 ≤ ρ.re), add_comm]
      exact add_le_add hleft (sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left
        (hright ρ (mem_filter.mp hρ).2) (Nat.cast_nonneg _))

end TauCeti.LFunctions
