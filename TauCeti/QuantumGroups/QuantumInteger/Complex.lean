/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Nat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

/-!
# SU(2) characters and complex quantum dimensions

The character insertion in a Seifert integral is a finite sum of exponentials.
`prod_su2Character_eq_sum` combines any finite family of insertions into a single
sum, so Gaussian integration can be applied term by term. The Weyl denominator
identity `sinh_mul_su2Character` also applies at zeros of the denominator.

For the Chern–Simons parameter convention of a negative imaginary coupling
(negative of the convention in Brini, Eynard and Mariño, *Torus knots and mirror
symmetry*, §4), the dimension parameter at shifted level ℓ is exp(πi/ℓ).
The last results identify exactly which colors have zero dimension there.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- Character of the irreducible SU(2) representation of dimension `n` on the
complexified torus with eigenvalues `exp z` and `exp (-z)`. Color zero gives zero. -/
def su2Character (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, exp (((n : ℂ) - 1 - 2 * j) * z)

theorem su2Character_def (n : ℕ) (z : ℂ) :
    su2Character n z = ∑ j ∈ Finset.range n, exp (((n : ℂ) - 1 - 2 * j) * z) := by
  rfl

/-- Every weight is integral, so no choice of logarithm enters the evaluation. -/
theorem su2Character_eq_quantumNat (n : ℕ) (z : ℂ) :
    su2Character n z = quantumNat n (exp (-z)) := by
  rw [su2Character_def, quantumNat_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← exp_intCast_mul]
  congr 1
  push_cast
  ring

@[simp] theorem su2Character_zero (z : ℂ) : su2Character 0 z = 0 := by
  simp [su2Character_eq_quantumNat]

@[simp] theorem su2Character_one (z : ℂ) : su2Character 1 z = 1 := by
  simp [su2Character_eq_quantumNat]

@[simp] theorem su2Character_two (z : ℂ) : su2Character 2 z = 2 * cosh z := by
  simp [su2Character_eq_quantumNat, exp_neg, two_cosh]

@[simp] theorem su2Character_zero_right (n : ℕ) : su2Character n 0 = n := by
  simp [su2Character_eq_quantumNat]

@[simp] theorem su2Character_neg (n : ℕ) (z : ℂ) : su2Character n (-z) = su2Character n z := by
  simp [su2Character_eq_quantumNat, exp_neg]

/-- Weyl's character formula with the denominator cleared, valid on the entire torus. -/
theorem sinh_mul_su2Character (n : ℕ) (z : ℂ) :
    sinh z * su2Character n z = sinh (n * z) := by
  rw [su2Character_eq_quantumNat, exp_neg, quantumNat_inv]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [← mul_assoc, two_sinh, two_sinh, exp_neg, sub_inv_mul_quantumNat]
  rw [exp_neg, exp_natCast_mul, inv_pow]

/-- Expand the character product over independent choices of one weight per color. -/
theorem prod_su2Character_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (ns : ι → ℕ) (z : ℂ) :
    ∏ i, su2Character (ns i) z =
      ∑ m : ∀ i, Fin (ns i), exp ((∑ i, ((ns i : ℂ) - 1 - 2 * (m i).val)) * z) := by
  simp_rw [su2Character_def, ← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  simp_rw [Finset.sum_mul, exp_sum]

/-- At coupling `g`, a color has zero quantum dimension precisely when the
exponential of the coupling raised to that color is one, away from exp(g) = 1. -/
theorem quantumNat_exp_neg_div_two_eq_zero_iff (n : ℕ) {g : ℂ} (hg : exp g ≠ 1) :
    quantumNat n (exp (-g / 2)) = 0 ↔ exp (n * g) = 1 := by
  have hs : exp (g / 2) ^ 2 = exp g := by rw [sq, ← exp_add, add_halves]
  rw [neg_div, exp_neg, quantumNat_inv, quantumNat_eq_zero_iff n (exp_ne_zero _)
    (by rw [hs]; exact hg), hs, exp_natCast_mul]

/-- The fundamental color requires exactly the exclusion of exp(2g) = 1
once exp(g) = 1 has been excluded. -/
theorem quantumNat_two_exp_neg_div_two_ne_zero_iff {g : ℂ} (hg : exp g ≠ 1) :
    quantumNat 2 (exp (-g / 2)) ≠ 0 ↔ exp (2 * g) ≠ 1 := by
  simpa using not_congr (quantumNat_exp_neg_div_two_eq_zero_iff 2 hg)

/-- At any real coupling every positive color has nonzero dimension. -/
theorem quantumNat_exp_neg_div_two_ne_zero {n : ℕ} (hn : 0 < n) (g : ℝ) :
    quantumNat n (exp (-(g : ℂ) / 2)) ≠ 0 := by
  by_cases hg : g = 0
  · simp [hg, hn.ne']
  have h (x : ℝ) (hx : x ≠ 0) : exp x ≠ 1 := by
    rw [← ofReal_exp, Ne, ofReal_eq_one, Real.exp_eq_one_iff]
    exact hx
  rw [Ne, quantumNat_exp_neg_div_two_eq_zero_iff n (h g hg), ← ofReal_natCast, ← ofReal_mul]
  exact h _ (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hg)

/-- At shifted level ℓ greater than one the vanishing colors are the multiples of ℓ. -/
theorem quantumNat_exp_pi_mul_I_div_eq_zero_iff (n : ℕ) {ℓ : ℕ} (hℓ : 1 < ℓ) :
    quantumNat n (exp (π * I / ℓ)) = 0 ↔ ℓ ∣ n := by
  have hs : exp (π * I / ℓ) ^ 2 = exp (2 * π * I / ℓ) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have hr := isPrimitiveRoot_exp ℓ (by omega)
  rw [quantumNat_eq_zero_iff n (exp_ne_zero _) (by rw [hs]; exact hr.ne_one hℓ),
    hs, hr.pow_eq_one_iff_dvd]

/-- All integrable colors at level `k` have nonzero quantum dimension. -/
theorem quantumNat_ne_zero_of_mem_alcove {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 1) :
    quantumNat n (exp (π * I / (k + 2 : ℂ))) ≠ 0 := by
  have h := quantumNat_exp_pi_mul_I_div_eq_zero_iff n (ℓ := k + 2) (by omega)
  push_cast at h
  exact mt h.mp (Nat.not_dvd_of_pos_of_lt hn (by omega))

end TauCeti
