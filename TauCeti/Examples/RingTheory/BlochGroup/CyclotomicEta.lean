/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.ModifiedBloch.CyclotomicEta
public import TauCeti.RingTheory.BlochGroup.ModifiedBloch.SmallField
import Mathlib.Tactic.LinearCombination

/-!
# Eta elements of orders three and five

Over `𝔽₂` the eta element of order three, at `δ = 1`, is not zero: it is the class of the degenerate
symbol `[0]`, which generates a group of order three. So the degenerate symbols cannot be left out
of the eta sum.

Let `φ` be an element of a field with `φ² = φ + 1`, such as the golden ratio. At order five the two
loop parameters are `φ - 1 = ζ + ζ⁻¹` and `-φ = ζ² + ζ⁻²`, for `ζ = exp (2πi / 5)` in the complex
numbers. The eta sums are `[∞] + 2 [0] + 2 [-φ]` and `[∞] + 2 [0] + 2 [φ - 1]`, and the class of the
second one is four times the class of the first one.
-/

public section

open FreeAddCommGroup OnePoint

namespace TauCeti.Examples

/-- The eta element of order three over `𝔽₂` is not zero. -/
example (h : qInt (ZMod 2) 1 3 = 0) : cyclotomicEta 3 (1 : ZMod 2) h ≠ 0 := by
  rw [cyclotomicEta_three]
  intro h0
  rw [← projExteriorBlochGroupZModTwoEquiv_apply_one, EmbeddingLike.map_eq_zero_iff] at h0
  exact absurd h0 (by decide)

variable {F : Type*} [Field F] {φ : F}

/-- The quantum integer `[5]` vanishes at `δ = φ - 1`. -/
theorem qInt_five_golden (hφ : φ ^ 2 = φ + 1) : qInt F (φ - 1) 5 = 0 := by
  simp only [qInt_add_two, zero_add, qInt_one, qInt_zero]
  linear_combination (φ ^ 2 - 3 * φ + 1) * hφ

/-- The quantum integer `[5]` vanishes at `δ = -φ`. -/
theorem qInt_five_golden' (hφ : φ ^ 2 = φ + 1) : qInt F (-φ) 5 = 0 := by
  simp only [qInt_add_two, zero_add, qInt_one, qInt_zero]
  linear_combination (φ ^ 2 + φ - 1) * hφ

private theorem ne_zero_and_sub_one_ne_zero (hφ : φ ^ 2 = φ + 1) : φ ≠ 0 ∧ φ - 1 ≠ 0 := by
  constructor
  · rintro rfl
    simp at hφ
  · intro h
    obtain rfl : φ = 1 := sub_eq_zero.1 h
    simp at hφ

/-- The eta sum of order five at `δ = φ - 1`. -/
theorem cyclotomicEtaSum_five_golden (hφ : φ ^ 2 = φ + 1) :
    cyclotomicEtaSum 5 (φ - 1) =
      of ∞ + 2 • of ((0 : F) : OnePoint F) + 2 • of ((-φ : F) : OnePoint F) := by
  have h3 : qInt F (φ - 1) 3 ^ 2 = (φ - 1) ^ 2 := by
    simp only [qInt_add_two, zero_add, qInt_one, qInt_zero]
    linear_combination (φ ^ 2 - 3 * φ + 1) * hφ
  have h4 : qInt F (φ - 1) 4 ^ 2 = 1 := by
    simp only [qInt_add_two, zero_add, qInt_one, qInt_zero]
    linear_combination (φ ^ 4 - 5 * φ ^ 3 + 7 * φ ^ 2 - 2 * φ) * hφ
  have hv : projDiv (((φ - 1) ^ 2 - 1 : F) : OnePoint F) (((φ - 1) ^ 2 : F) : OnePoint F) =
      ((-φ : F) : OnePoint F) := by
    have h0 : (φ - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_zero_and_sub_one_ne_zero hφ).2
    rw [coe_projDiv_coe _ h0, (div_eq_iff h0).2]
    linear_combination φ * hφ
  simp only [cyclotomicEtaSum_def, Finset.sum_range_succ, Finset.sum_range_zero,
    cyclotomicEtaArg_zero, cyclotomicEtaArg_one]
  simp only [cyclotomicEtaArg_def, qInt_two, h3, h4, hv, sub_self,
    coe_projDiv_coe _ one_ne_zero, div_one]
  abel

/-- The eta sum of order five at `δ = -φ`. -/
theorem cyclotomicEtaSum_five_golden' (hφ : φ ^ 2 = φ + 1) :
    cyclotomicEtaSum 5 (-φ) =
      of ∞ + 2 • of ((0 : F) : OnePoint F) + 2 • of ((φ - 1 : F) : OnePoint F) := by
  have h3 : qInt F (-φ) 3 ^ 2 = (-φ) ^ 2 := by
    simp only [qInt_add_two, zero_add, qInt_one, qInt_zero]
    linear_combination (φ ^ 2 + φ - 1) * hφ
  have h4 : qInt F (-φ) 4 ^ 2 = 1 := by
    simp only [qInt_add_two, zero_add, qInt_one, qInt_zero]
    linear_combination (φ ^ 4 + φ ^ 3 - 2 * φ ^ 2 - φ + 1) * hφ
  have hv : projDiv (((-φ) ^ 2 - 1 : F) : OnePoint F) (((-φ) ^ 2 : F) : OnePoint F) =
      ((φ - 1 : F) : OnePoint F) := by
    have h0 : (-φ) ^ 2 ≠ 0 := pow_ne_zero 2 (neg_ne_zero.2 (ne_zero_and_sub_one_ne_zero hφ).1)
    rw [coe_projDiv_coe _ h0, (div_eq_iff h0).2]
    linear_combination (1 - φ) * hφ
  simp only [cyclotomicEtaSum_def, Finset.sum_range_succ, Finset.sum_range_zero,
    cyclotomicEtaArg_zero, cyclotomicEtaArg_one]
  simp only [cyclotomicEtaArg_def, qInt_two, h3, h4, hv, sub_self,
    coe_projDiv_coe _ one_ne_zero, div_one]
  abel

/-- Doubling the root multiplies the eta element of order five by four. -/
theorem cyclotomicEta_five_golden (hφ : φ ^ 2 = φ + 1) :
    cyclotomicEta 5 (-φ) (qInt_five_golden' hφ) =
      4 • cyclotomicEta 5 (φ - 1) (qInt_five_golden hφ) := by
  have hC : (Polynomial.Chebyshev.C F (2 : ℕ)).eval (φ - 1) = -φ := by
    simp only [Nat.cast_ofNat, Polynomial.Chebyshev.C_two, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    linear_combination hφ
  have h := cyclotomicEta_eval_C (k := 2) (qInt_five_golden hφ) (by decide)
  simpa only [hC, Nat.reducePow] using h

end TauCeti.Examples
