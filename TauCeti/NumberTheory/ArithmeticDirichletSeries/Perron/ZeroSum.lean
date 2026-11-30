/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.IntervalKernel
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm

/-!
# Zero sums for whole-interval Perron formulas

A sum over zeros with real parts at most `σ`, where `σ ≥ 1/2`, is bounded by
`2 X^σ` times their capped reciprocal weight, uniformly in the lower endpoint. The subtraction
in `(X^ρ - a^ρ) / ρ` is essential near `ρ = 0`: integrating the power derivative avoids
separately bounding the two endpoint powers divided by `ρ`.

For the character prime number theorem and its exceptional term, see Iwaniec–Kowalski,
*Analytic Number Theory*, Theorem 5.27. This estimate uses the full interval rather than
summing the zero estimates on dyadic blocks. For Linnik's theorem, one can instead split
at real part `1/2`, keeping the capped reciprocal bound below `1/2` and using the individual
upper endpoint powers for the high zeros. See Iwaniec–Kowalski, *Analytic Number Theory*,
Chapter 18.
-/

public section

namespace TauCeti

open Complex Finset _root_.Real

/-- A subtracted Perron kernel has the capped reciprocal bound even at very small ordinates.
The bound uses no lower bound on the norm of the exponent. -/
theorem norm_subtractedPerron_le {a X σ : ℝ} {ρ : ℂ} (ha : 1 ≤ a) (haX : a ≤ X)
    (hσ : 1 / 2 ≤ σ) (hρ : ρ.re ≤ σ) :
    ‖((X : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤ 2 * X ^ σ * min 1 ‖ρ‖⁻¹ := by
  have ha₀ := zero_lt_one.trans_le ha
  have hX₀ := ha₀.trans_le haX
  have hσ₀ : 0 < σ := by linarith
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · rw [mul_one]
    calc
      _ ≤ (X ^ σ - a ^ σ) / σ := Complex.norm_sub_cpow_div_le_sub_rpow_div ha haX hσ₀.ne' hρ
      _ ≤ X ^ σ / σ := div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hσ₀.le
      _ ≤ 2 * X ^ σ := by
        rw [div_le_iff₀ hσ₀]
        nlinarith [Real.rpow_nonneg hX₀.le σ]
  · rw [norm_div, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_cpow_eq_rpow_re_of_pos hX₀, norm_cpow_eq_rpow_re_of_pos ha₀, two_mul]
    have h := Real.rpow_le_rpow_of_exponent_le (ha.trans haX) hρ
    exact add_le_add h ((Real.rpow_le_rpow_of_exponent_le ha hρ).trans
      (Real.rpow_le_rpow ha₀.le haX hσ₀.le))

/-- Extract the upper endpoint of an exceptional term in a Perron residual. The other
zero contribution `Z` costs `‖Z‖`, and discarding the exceptional lower endpoint costs at
most `2 * ‖e‖ * a`. When `e = 0`, there is no restriction on `β`. -/
theorem norm_add_exceptional_le_of_perron_residual {A Z e : ℂ} {a x β E : ℝ} (ha : 1 ≤ a)
    (hβ : e ≠ 0 → 1 / 2 ≤ β ∧ β ≤ 1)
    (hformula : ‖A + e * (((x ^ β - a ^ β) / β : ℝ) : ℂ) + Z‖ ≤ E) :
    ‖A + e * ((x ^ β / β : ℝ) : ℂ)‖ ≤ E + 2 * ‖e‖ * a + ‖Z‖ := by
  have hL : ‖e * ((a ^ β / β : ℝ) : ℂ)‖ ≤ 2 * ‖e‖ * a := by
    rcases eq_or_ne e 0 with rfl | he
    · simp
    obtain ⟨hβ₀, hβ₁⟩ := hβ he
    have haβ : 0 ≤ a ^ β / β := div_nonneg (rpow_nonneg (zero_le_one.trans ha) β) (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg haβ]
    calc
      _ ≤ ‖e‖ * (2 * a) :=
        mul_le_mul_of_nonneg_left (rpow_div_le_two_mul ha hβ₀ hβ₁) (norm_nonneg e)
      _ = _ := by ring
  have hsplit : A + e * ((x ^ β / β : ℝ) : ℂ) =
      (A + e * (((x ^ β - a ^ β) / β : ℝ) : ℂ) + Z) + e * ((a ^ β / β : ℝ) : ℂ) - Z := by
    push_cast
    ring
  rw [hsplit]
  have h := (norm_add_le _ _).trans (add_le_add hformula hL)
  exact (norm_sub_le _ _).trans (add_le_add_left h _)

end TauCeti

namespace Finset

open Complex Real TauCeti

/-- The weighted whole-interval zero sum is bounded by the capped reciprocal mass of its
spectrum. In particular the left half of the strip can be treated with `σ = 1/2`, without
any logarithmic factor from the kernel itself. -/
theorem norm_sum_subtractedPerron_le (S : Finset ℂ) (m : ℂ → ℕ) {a X σ : ℝ}
    (ha : 1 ≤ a) (haX : a ≤ X) (hσ : 1 / 2 ≤ σ)
    (hS : ∀ ρ ∈ S, ρ.re ≤ σ) :
    ‖∑ ρ ∈ S, (m ρ : ℂ) * (((X : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)‖ ≤
      2 * X ^ σ * ∑ ρ ∈ S, (m ρ : ℝ) * min 1 ‖ρ‖⁻¹ := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ρ hρ ↦ ?_)
  rw [norm_mul, Complex.norm_natCast, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_subtractedPerron_le ha haX hσ (hS ρ hρ))
    (Nat.cast_nonneg _)

/-- In a whole-interval explicit formula, retain the contribution of a real exceptional zero
at the upper endpoint and bound the nonexceptional sum by its capped reciprocal weight. The
coefficient `e` can be set to `0` if there is no exceptional zero, or to `1` for a simple zero.
The lower endpoint of the retained term costs at most `2 * |e| * a`. -/
theorem norm_add_exceptionalTerm_le_of_subtractedPerron (S : Finset ℂ) (m : ℂ → ℕ)
    {P : ℂ} {a X σ β e E : ℝ} (ha : 1 ≤ a) (haX : a ≤ X) (hσ : 1 / 2 ≤ σ)
    (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) (hS : ∀ ρ ∈ S, ρ.re ≤ σ)
    (hP : ‖P + (∑ ρ ∈ S, (m ρ : ℂ) * (((X : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)) +
      ((e * ((X ^ β - a ^ β) / β) : ℝ) : ℂ)‖ ≤ E) :
    ‖P + ((e * (X ^ β / β) : ℝ) : ℂ)‖ ≤
      2 * X ^ σ * (∑ ρ ∈ S, (m ρ : ℝ) * min 1 ‖ρ‖⁻¹) + 2 * |e| * a + E := by
  have h := norm_add_exceptional_le_of_perron_residual (e := (e : ℂ)) ha (fun _ ↦ ⟨hβ₀, hβ₁⟩)
    (by simpa only [← ofReal_mul, add_right_comm P] using hP)
  rw [← ofReal_mul, norm_real, Real.norm_eq_abs] at h
  linarith only [h, S.norm_sum_subtractedPerron_le m ha haX hσ hS]

/-- Split the sum of the norms of the Perron kernels at real part `1/2`, counting multiplicity.
Below `1/2`, use the capped reciprocal weight times `2 * √x`; at and above `1/2`, use
`4 * x ^ ρ.re` for each zero. Neither estimate incurs a logarithmic loss. -/
theorem sum_norm_perron_zero_terms_le_split (S : Finset ℂ) (m : ℂ → ℕ)
    {a x : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) :
    (∑ ρ ∈ S, (m ρ : ℝ) * ‖((x : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖) ≤
      2 * √x * (∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 1 / 2), (m ρ : ℝ) * min 1 ‖ρ‖⁻¹) +
      4 * ∑ ρ ∈ S.filter (fun ρ ↦ 1 / 2 ≤ ρ.re), (m ρ : ℝ) * x ^ ρ.re := by
  rw [← sum_filter_add_sum_filter_not S (fun ρ : ℂ ↦ ρ.re < 1 / 2), mul_sum, mul_sum]
  simp only [not_lt]
  apply add_le_add <;> refine sum_le_sum fun ρ hρ ↦ ?_
  · have h := norm_subtractedPerron_le ha hax le_rfl (mem_filter.mp hρ).2.le
    rw [← Real.sqrt_eq_rpow] at h
    calc
      _ ≤ (m ρ : ℝ) * (2 * √x * min 1 ‖ρ‖⁻¹) := by gcongr
      _ = _ := by ring
  · have h := ρ.norm_cpow_sub_div_le_four_mul_rpow (mem_filter.mp hρ).2
      (zero_le_one.trans ha) hax
    calc
      _ ≤ (m ρ : ℝ) * (4 * x ^ ρ.re) := by gcongr
      _ = _ := by ring

end Finset
