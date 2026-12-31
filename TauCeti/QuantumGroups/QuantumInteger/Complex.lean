/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Nat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

/-!
# Complex quantum dimensions

At coupling `g` the quantum dimension of the `n`-dimensional color is
`quantumNat n (exp (-g / 2))`. At level k, with shifted level ℓ = k + 2,
we take g = -2πi/ℓ, so the parameter is exp(πi/ℓ). Brini, Eynard and Mariño,
*Torus knots and mirror symmetry*, §4, use the opposite sign for g.
The last results identify exactly which colors have zero dimension at this level.

On the unit circle the symmetric quantum integer is a ratio of sines: at `q = exp (θ i)`,
`[n]_q = sin (n θ) / sin θ` (`TauCeti.quantumInteger_exp_mul_I`).
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- At coupling `g`, a color has zero quantum dimension precisely when the
exponential of the coupling raised to that color is one, away from exp(g) = 1. -/
theorem quantumNat_exp_neg_div_two_eq_zero_iff (n : ℕ) {g : ℂ} (hg : exp g ≠ 1) :
    quantumNat n (exp (-g / 2)) = 0 ↔ exp (n * g) = 1 := by
  have hs : exp (g / 2) ^ 2 = exp g := by rw [sq, ← exp_add, add_halves]
  rw [neg_div, exp_neg, quantumNat_inv, quantumNat_eq_zero_iff n (exp_ne_zero _)
    (by rw [hs]; exact hg), hs, exp_natCast_mul]

/-- If exp(g) ≠ 1, the two-dimensional color has nonzero quantum dimension
if and only if exp(2g) ≠ 1. -/
theorem quantumNat_two_exp_neg_div_two_ne_zero_iff {g : ℂ} (hg : exp g ≠ 1) :
    quantumNat 2 (exp (-g / 2)) ≠ 0 ↔ exp (2 * g) ≠ 1 := by
  simpa using not_congr (quantumNat_exp_neg_div_two_eq_zero_iff 2 hg)

/-- At any real coupling every positive color has nonzero dimension. -/
theorem quantumNat_exp_neg_ofReal_div_two_ne_zero {n : ℕ} (hn : 0 < n) (g : ℝ) :
    quantumNat n (exp (-(g : ℂ) / 2)) ≠ 0 := by
  have h := quantumNat_pos (Real.exp_pos (-g / 2)) hn
  have h' := ofReal_ne_zero.mpr h.ne'
  rw [← ofRealHom_eq_coe, map_quantumNat] at h'
  simpa only [ofRealHom_eq_coe, ofReal_exp, ofReal_div, ofReal_neg, ofReal_ofNat] using h'

/-- At shifted level ℓ greater than one the vanishing colors are the multiples of ℓ. -/
theorem quantumNat_exp_pi_mul_I_div_eq_zero_iff (n : ℕ) {ℓ : ℕ} (hℓ : 1 < ℓ) :
    quantumNat n (exp (π * I / ℓ)) = 0 ↔ ℓ ∣ n := by
  have hs : exp (π * I / ℓ) ^ 2 = exp (2 * π * I / ℓ) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  apply quantumNat_eq_zero_iff_dvd n (exp_ne_zero _) _ hℓ.ne'
  rw [hs]
  exact isPrimitiveRoot_exp ℓ (by omega)

/-- All colors in the integrable alcove at level `k` have nonzero quantum dimension. -/
theorem quantumNat_exp_pi_mul_I_div_add_two_ne_zero {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 1) :
    quantumNat n (exp (π * I / (k + 2 : ℂ))) ≠ 0 := by
  have h := quantumNat_exp_pi_mul_I_div_eq_zero_iff n (ℓ := k + 2) (by omega)
  push_cast at h
  exact mt h.mp (Nat.not_dvd_of_pos_of_lt hn (by omega))

/-- **Quantum integers on the unit circle**: at `q = exp (θ i)` the symmetric quantum integer is the
ratio of sines `[n]_q = sin (n θ) / sin θ`. This also holds when `sin θ = 0`, where both sides are
`0`. -/
theorem quantumInteger_exp_mul_I (θ : ℝ) (n : ℤ) :
    quantumInteger (exp (θ * I)) n = ((Real.sin (n * θ) / Real.sin θ : ℝ) : ℂ) := by
  have hdiff (x : ℝ) : exp (x * I) - exp ((-x : ℝ) * I) = 2 * I * (Real.sin x : ℂ) := by
    rw [exp_mul_I, exp_mul_I, ofReal_neg, cos_neg, sin_neg, ofReal_sin]
    ring
  have hpow (m : ℤ) : exp (θ * I) ^ m = exp (((m * θ : ℝ) : ℂ) * I) := by
    rw [← exp_intCast_mul]
    push_cast
    ring_nf
  have hinv : (exp (θ * I))⁻¹ = exp ((-θ : ℝ) * I) := by
    rw [← exp_neg, ofReal_neg, neg_mul]
  rw [quantumInteger_def, hpow, hpow, hinv, Int.cast_neg, neg_mul, hdiff, hdiff,
    ofReal_div, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero I_ne_zero)]

end TauCeti
