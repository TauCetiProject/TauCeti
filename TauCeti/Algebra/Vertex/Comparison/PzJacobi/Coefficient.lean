/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Binomial
public import Mathlib.Algebra.Field.NegOnePow
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The three expansions of HLZ III, Definition 4.2, equation (4.4).
The mode conventions are those of the maintained Lean_VOA LogTensorPzJacobiModes
and LogTensorPzBaseJacobi at 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. -/

public section

noncomputable section

namespace TauCeti.VertexOperator.Pz

/-- The complex mode that contributes to the fixed pair of Laurent exponents
and fixed output weight before inserting the expansion index. -/
@[expose] def jacobiIndex (d m n : ℤ) (a b c : ℂ) : ℂ := d + a + b - m - n - c - 2

/-- The x₀ and x₁ exponents uniquely determine the native modes after the
three binomial expansions. The iterate also determines the delta exponent. -/
theorem jacobi_laurent_exponents (m n h q : ℤ) (i : ℕ) :
    ((-q - 1 = -n - 1 ∧ q - i - h - 1 = -m - 1) ↔
      q = n ∧ h = m + n - i) ∧
    (((i : ℤ) - h - 1 = -n - 1 ∧ q - i = -m - 1) ↔
      q = (i : ℤ) - m - 1 ∧ h = n + i) ∧
    ((-q - 1 = -n - 1 ∧ (i : ℤ) - h - 1 = -m - 1) ↔
      q = n ∧ h = m + i) := by
  exact ⟨by omega, by omega, by omega⟩

/-- The output mode has index m+n−i and acts on the completed weight c−d+m+n−i+1.
The two input modes have indices n+i and m+i respectively. -/
theorem jacobi_shifted_indices (d m n : ℤ) (a b c : ℂ) (i : ℕ) :
    a + b - (c - d + ((m + n - (i : ℤ) : ℤ) : ℂ) + 1) - 1 =
      jacobiIndex d m n a b c + (i : ℂ) ∧
    (a + d - ((n + (i : ℤ) : ℤ) : ℂ) - 1) + b - c - 1 =
      jacobiIndex d m n a b c + ((m - (i : ℤ) : ℤ) : ℂ) ∧
    a + (b + d - ((m + (i : ℤ) : ℤ) : ℂ) - 1) - c - 1 =
      jacobiIndex d m n a b c + ((n - (i : ℤ) : ℤ) : ℂ) := by
  push_cast
  unfold jacobiIndex
  exact ⟨by ring, by ring, by ring⟩

/-- The iterate expansion first gives top index i−m−1. Reflecting the
signed integer binomial gives the coefficient with top index m. -/
theorem iterate_signed_choose (m : ℤ) (i : ℕ) :
    (-1 : ℂ) ^ i * Ring.choose ((i : ℤ) - m - 1 : ℤ) i = Ring.choose m i := by
  have h : (Int.negOnePow i).val * Ring.choose ((i : ℤ) - m - 1) i = Ring.choose m i := by
    conv_rhs =>
      rw [show m = -(((i : ℤ) - m - 1) - i + 1) by ring, Ring.choose_neg, Units.smul_def,
        show (i : ℤ) - m - 1 - i + 1 + i - 1 = (i : ℤ) - m - 1 by ring, zsmul_eq_mul]
    rfl
  have hc : (↑((Int.negOnePow i).val) : ℂ) * ↑(Ring.choose ((i : ℤ) - m - 1) i) =
      ↑(Ring.choose m i) := by exact_mod_cast h
  simpa only [Int.cast_negOnePow, zpow_natCast, TauCeti.Ring.choose_intCast] using hc

/-- The right delta has denominator −x₀ and its numerator expands −x₁.
Both signs are required at arbitrary integral exponent n. -/
theorem right_signed_choose (n : ℤ) (i : ℕ) :
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ i * Ring.choose n i =
      (-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]

/-- Multiplying a branch-evaluated block by the corresponding delta power
gives the same phase on all three sides, including negative delta powers. -/
theorem delta_zpow_mul_branch (l r : ℂ) (s : ℤ) :
    Complex.exp l ^ s * Complex.exp (-(l * (r + (s : ℂ) + 1))) =
      Complex.exp (-(l * (r + 1))) := by
  rw [← Complex.exp_intCast_mul, ← Complex.exp_add]
  congr 1
  ring

/-- Outside, iterate, and right shifts all have a common nonzero factor. -/
theorem jacobi_branch_factors (z l r : ℂ) (hz : Complex.exp l = z) (m n : ℤ) (i : ℕ) :
    (∀ s ∈ [((i : ℤ)), m - i, n - i],
      z ^ s * Complex.exp (-(l * (r + (s : ℂ) + 1))) =
        Complex.exp (-(l * (r + 1)))) ∧
    Complex.exp (-(l * (r + 1))) ≠ 0 := by
  exact ⟨fun s _ ↦ hz ▸ delta_zpow_mul_branch l r s, Complex.exp_ne_zero _⟩

end TauCeti.VertexOperator.Pz
