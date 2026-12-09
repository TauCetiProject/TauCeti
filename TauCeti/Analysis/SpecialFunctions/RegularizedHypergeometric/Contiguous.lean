/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Data.Nat.Cast.Basic

/-!
# Gauss's contiguous relations on the unit disk

Two Gauss hypergeometric functions are contiguous when one of their parameters differs by `±1`
and the other two agree. Gauss's contiguous relations express `F(a, b; c; z)` linearly, with
coefficients polynomial in `(a, b, c, z)`, through any two functions contiguous to it. This file
proves the relations DLMF 15.5.11–15.5.14 and 15.5.16–15.5.18 on the open unit disk `‖z‖ < 1`:

* for the regularized function `𝐅(a, b; c; z) = Complex.regularizedGaussHGFun a b c z`, for all
  complex parameters `a`, `b`, `c`;
* for `F(a, b; c; z) = ₂F₁ a b c z`, when none of the third parameters occurring in the relation
  is a nonpositive integer, except that DLMF 15.5.12 holds for all real or complex parameters.

The remaining relation of the family, DLMF 15.5.15, is
`Complex.regularizedGaussHGFun_eq_sub_mul_add_mul`.

Each regularized relation is a linear combination of the two shifts
`Complex.regularizedGaussHGFun_eq_sub_mul_add_mul` (DLMF 15.5.15) and
`Complex.regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul` (DLMF 15.5.16_5) and of the
differential relations `Complex.mul_deriv_regularizedGaussHGFun_add_mul_eq` (DLMF 15.5.4) and
`Complex.mul_one_sub_mul_deriv_regularizedGaussHGFun` (DLMF 15.5.19), so no parameter is excluded.

## Main results

Regularized forms, for all `a`, `b`, `c` and `‖z‖ < 1`:

* `Complex.regularizedGaussHGFun_contiguous_15_5_11`:
  `(c - a) 𝐅(a - 1) + (2 a - c + (b - a) z) 𝐅 + a (z - 1) 𝐅(a + 1) = 0`.
* `Complex.regularizedGaussHGFun_contiguous_15_5_12`:
  `(b - a) 𝐅 + a 𝐅(a + 1) - b 𝐅(b + 1) = 0`.
* `Complex.regularizedGaussHGFun_contiguous_15_5_13`:
  `(c - a - b) 𝐅 + a (1 - z) 𝐅(a + 1) - (c - b) 𝐅(b - 1) = 0`.
* `Complex.regularizedGaussHGFun_contiguous_15_5_14`:
  `(a + (b - c) z) 𝐅 - a (1 - z) 𝐅(a + 1) + (c - a) (c - b) z 𝐅(c + 1) = 0`.
* `Complex.regularizedGaussHGFun_contiguous_15_5_16`:
  `(1 - z) 𝐅 - 𝐅(a - 1) + (c - b) z 𝐅(c + 1) = 0`.
* `Complex.regularizedGaussHGFun_contiguous_15_5_17`:
  `(a - 1 + (b + 1 - c) z) 𝐅 + (c - a) 𝐅(a - 1) - (1 - z) 𝐅(c - 1) = 0`.
* `Complex.regularizedGaussHGFun_contiguous_15_5_18`:
  `(z - 1) 𝐅(c - 1) + (c - 1 - (2 c - a - b - 1) z) 𝐅 + (c - a) (c - b) z 𝐅(c + 1) = 0`.

The forms for `₂F₁`, as printed in DLMF, are
`Complex.ordinaryHypergeometric_contiguous_15_5_11`, …,
`Complex.ordinaryHypergeometric_contiguous_15_5_18`, with DLMF 15.5.12 generalized to real or
complex inputs as `TauCeti.ordinaryHypergeometric_contiguous_15_5_12`.

## References

* F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, §15.5(ii),
  (15.5.11)–(15.5.18), <https://dlmf.nist.gov/15.5#ii>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  §2.5, pp. 94–97.

The statements for `₂F₁` follow B. Braams, `lean-DLMF`, files
`DLMF/Hypergeometric/Contiguous.lean` (`contiguous_a`) and `DLMF/Hypergeometric/Derivatives.lean`
(<https://github.com/bjbraams/lean-DLMF>), where each is likewise obtained as a linear
combination of two differential relations.
-/

public section

noncomputable section

namespace Complex

/-! ### Regularized forms -/

/-- Gauss's contiguous relation DLMF 15.5.12 for the regularized function on the open unit disk,
for all complex `a`, `b`, `c`: `(b - a) 𝐅(a, b; c; z) + a 𝐅(a + 1, b; c; z) - b 𝐅(a, b + 1; c; z)`
vanishes. -/
theorem regularizedGaussHGFun_contiguous_15_5_12 (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (b - a) * regularizedGaussHGFun a b c z + a * regularizedGaussHGFun (a + 1) b c z -
      b * regularizedGaussHGFun a (b + 1) c z = 0 := by
  have h₁ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hz
  have h₂ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul b a c hz
  rw [regularizedGaussHGFun_symm b a, regularizedGaussHGFun_symm b (a + 1),
    regularizedGaussHGFun_symm (b + 1) (a + 1)] at h₂
  linear_combination b * h₁ - a * h₂

/-- Gauss's contiguous relation DLMF 15.5.13 for the regularized function on the open unit disk,
for all complex `a`, `b`, `c`:
`(c - a - b) 𝐅(a, b; c; z) + a (1 - z) 𝐅(a + 1, b; c; z) - (c - b) 𝐅(a, b - 1; c; z)` vanishes. -/
theorem regularizedGaussHGFun_contiguous_15_5_13 (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (c - a - b) * regularizedGaussHGFun a b c z +
      a * (1 - z) * regularizedGaussHGFun (a + 1) b c z -
      (c - b) * regularizedGaussHGFun a (b - 1) c z = 0 := by
  have h₁ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hz
  have h₂ := regularizedGaussHGFun_contiguous_15_5_12 a b c hz
  have h₃ := mul_one_sub_mul_deriv_regularizedGaussHGFun a b c hz
  rw [deriv_regularizedGaussHGFun a b c hz] at h₃
  linear_combination h₃ - (1 - z) * (b * h₁ - h₂)

/-- Gauss's contiguous relation DLMF 15.5.11 for the regularized function on the open unit disk,
for all complex `a`, `b`, `c`: `(c - a) 𝐅(a - 1, b; c; z) + (2 a - c + (b - a) z) 𝐅(a, b; c; z) +
a (z - 1) 𝐅(a + 1, b; c; z)` vanishes. -/
theorem regularizedGaussHGFun_contiguous_15_5_11 (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (c - a) * regularizedGaussHGFun (a - 1) b c z +
      (2 * a - c + (b - a) * z) * regularizedGaussHGFun a b c z +
      a * (z - 1) * regularizedGaussHGFun (a + 1) b c z = 0 := by
  have h₁ := regularizedGaussHGFun_contiguous_15_5_12 a b c hz
  have h₂ := regularizedGaussHGFun_contiguous_15_5_13 b a c hz
  rw [regularizedGaussHGFun_symm b a, regularizedGaussHGFun_symm (b + 1) a,
    regularizedGaussHGFun_symm b (a - 1)] at h₂
  linear_combination -h₂ - (1 - z) * h₁

/-- Gauss's contiguous relation DLMF 15.5.16 for the regularized function on the open unit disk,
for all complex `a`, `b`, `c`:
`(1 - z) 𝐅(a, b; c; z) - 𝐅(a - 1, b; c; z) + (c - b) z 𝐅(a, b; c + 1; z)` vanishes. -/
theorem regularizedGaussHGFun_contiguous_15_5_16 (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) * regularizedGaussHGFun a b c z - regularizedGaussHGFun (a - 1) b c z +
      (c - b) * z * regularizedGaussHGFun a b (c + 1) z = 0 := by
  -- the relation with the roles of `a` and `b` exchanged needs no symmetry
  have key (a b : ℂ) : (1 - z) * regularizedGaussHGFun a b c z -
      regularizedGaussHGFun a (b - 1) c z + (c - a) * z * regularizedGaussHGFun a b (c + 1) z =
        0 := by
    have h₁ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a (b - 1) c hz
    rw [sub_add_cancel] at h₁
    linear_combination -h₁ - z * regularizedGaussHGFun_eq_sub_mul_add_mul a b c hz
  have h := key b a
  rwa [regularizedGaussHGFun_symm b a, regularizedGaussHGFun_symm b (a - 1),
    regularizedGaussHGFun_symm b a] at h

/-- Gauss's contiguous relation DLMF 15.5.14 for the regularized function on the open unit disk,
for all complex `a`, `b`, `c`: `(a + (b - c) z) 𝐅(a, b; c; z) - a (1 - z) 𝐅(a + 1, b; c; z) +
(c - a) (c - b) z 𝐅(a, b; c + 1; z)` vanishes. -/
theorem regularizedGaussHGFun_contiguous_15_5_14 (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (a + (b - c) * z) * regularizedGaussHGFun a b c z -
      a * (1 - z) * regularizedGaussHGFun (a + 1) b c z +
      (c - a) * (c - b) * z * regularizedGaussHGFun a b (c + 1) z = 0 := by
  linear_combination (c - a) * regularizedGaussHGFun_contiguous_15_5_16 a b c hz +
    regularizedGaussHGFun_contiguous_15_5_11 a b c hz

/-- Gauss's contiguous relation DLMF 15.5.17 for the regularized function on the open unit disk,
for all complex `a`, `b`, `c`: `(a - 1 + (b + 1 - c) z) 𝐅(a, b; c; z) +
(c - a) 𝐅(a - 1, b; c; z) - (1 - z) 𝐅(a, b; c - 1; z)` vanishes. -/
theorem regularizedGaussHGFun_contiguous_15_5_17 (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (a - 1 + (b + 1 - c) * z) * regularizedGaussHGFun a b c z +
      (c - a) * regularizedGaussHGFun (a - 1) b c z -
      (1 - z) * regularizedGaussHGFun a b (c - 1) z = 0 := by
  have h₁ := mul_deriv_regularizedGaussHGFun_add_mul_eq a b (c - 1) hz
  rw [sub_add_cancel, deriv_regularizedGaussHGFun a b c hz] at h₁
  have h₂ := mul_one_sub_mul_deriv_regularizedGaussHGFun a b c hz
  rw [deriv_regularizedGaussHGFun a b c hz] at h₂
  linear_combination (1 - z) * h₁ - h₂ + regularizedGaussHGFun_contiguous_15_5_13 a b c hz +
    regularizedGaussHGFun_contiguous_15_5_11 a b c hz

/-- Gauss's contiguous relation DLMF 15.5.18 for the regularized function on the open unit disk,
for all complex `a`, `b`, `c`: `(z - 1) 𝐅(a, b; c - 1; z) +
(c - 1 - (2 c - a - b - 1) z) 𝐅(a, b; c; z) + (c - a) (c - b) z 𝐅(a, b; c + 1; z)` vanishes. -/
theorem regularizedGaussHGFun_contiguous_15_5_18 (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (z - 1) * regularizedGaussHGFun a b (c - 1) z +
      (c - 1 - (2 * c - a - b - 1) * z) * regularizedGaussHGFun a b c z +
      (c - a) * (c - b) * z * regularizedGaussHGFun a b (c + 1) z = 0 := by
  linear_combination regularizedGaussHGFun_contiguous_15_5_17 a b c hz +
    (c - a) * regularizedGaussHGFun_contiguous_15_5_16 a b c hz

/-! ### Forms for `₂F₁` -/

/-- **Gauss's contiguous relation DLMF 15.5.11** on the open unit disk, for `c` not a
nonpositive integer. -/
theorem ordinaryHypergeometric_contiguous_15_5_11 {a b c z : ℂ} (hc : ∀ j : ℕ, c ≠ -j)
    (hz : ‖z‖ < 1) :
    (c - a) * ₂F₁ (a - 1) b c z + (2 * a - c + (b - a) * z) * ₂F₁ a b c z +
      a * (z - 1) * ₂F₁ (a + 1) b c z = 0 := by
  simp only [← Gamma_mul_regularizedGaussHGFun hc]
  linear_combination Gamma c * regularizedGaussHGFun_contiguous_15_5_11 a b c hz

end Complex

namespace TauCeti

/-- **Gauss's contiguous relation DLMF 15.5.12** on the open unit disk, for all real or complex
parameters, including the terminating series at nonpositive integral `c`. -/
theorem ordinaryHypergeometric_contiguous_15_5_12 {𝕂 : Type*} [RCLike 𝕂] {a b c z : 𝕂}
    (hz : ‖z‖ < 1) :
    (b - a) * ₂F₁ a b c z + a * ₂F₁ (a + 1) b c z - b * ₂F₁ a (b + 1) c z = 0 := by
  have hsum := (((TauCeti.hasSum_ordinaryHypergeometric a b c hz).mul_left (b - a)).add
    ((TauCeti.hasSum_ordinaryHypergeometric (a + 1) b c hz).mul_left a)).sub
    ((TauCeti.hasSum_ordinaryHypergeometric a (b + 1) c hz).mul_left b)
  refine hsum.unique (HasSum.congr_fun hasSum_zero fun n => ?_)
  simp only [smul_eq_mul, ordinaryHypergeometricCoefficient]
  linear_combination
    ((n.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 n).eval b *
      ((ascPochhammer 𝕂 n).eval c)⁻¹ * z ^ n) * ascPochhammer_eval_succ n a -
    ((n.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 n).eval a *
      ((ascPochhammer 𝕂 n).eval c)⁻¹ * z ^ n) * ascPochhammer_eval_succ n b

end TauCeti

namespace Complex

/-- **Gauss's contiguous relation DLMF 15.5.13** on the open unit disk, for `c` not a
nonpositive integer. -/
theorem ordinaryHypergeometric_contiguous_15_5_13 {a b c z : ℂ} (hc : ∀ j : ℕ, c ≠ -j)
    (hz : ‖z‖ < 1) :
    (c - a - b) * ₂F₁ a b c z + a * (1 - z) * ₂F₁ (a + 1) b c z -
      (c - b) * ₂F₁ a (b - 1) c z = 0 := by
  simp only [← Gamma_mul_regularizedGaussHGFun hc]
  linear_combination Gamma c * regularizedGaussHGFun_contiguous_15_5_13 a b c hz

/-- **Gauss's contiguous relation DLMF 15.5.14** on the open unit disk, for `c` not a
nonpositive integer. -/
theorem ordinaryHypergeometric_contiguous_15_5_14 {a b c z : ℂ} (hc : ∀ j : ℕ, c ≠ -j)
    (hz : ‖z‖ < 1) :
    c * (a + (b - c) * z) * ₂F₁ a b c z - a * c * (1 - z) * ₂F₁ (a + 1) b c z +
      (c - a) * (c - b) * z * ₂F₁ a b (c + 1) z = 0 := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ j : ℕ, c + 1 ≠ -j := by
    simpa only [Nat.cast_one] using TauCeti.add_natCast_ne_neg_natCast hc 1
  simp only [← Gamma_mul_regularizedGaussHGFun hc, ← Gamma_mul_regularizedGaussHGFun hc1,
    Gamma_add_one c hc0]
  linear_combination c * Gamma c * regularizedGaussHGFun_contiguous_15_5_14 a b c hz

/-- **Gauss's contiguous relation DLMF 15.5.16** on the open unit disk, for `c` not a
nonpositive integer. -/
theorem ordinaryHypergeometric_contiguous_15_5_16 {a b c z : ℂ} (hc : ∀ j : ℕ, c ≠ -j)
    (hz : ‖z‖ < 1) :
    c * (1 - z) * ₂F₁ a b c z - c * ₂F₁ (a - 1) b c z +
      (c - b) * z * ₂F₁ a b (c + 1) z = 0 := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ j : ℕ, c + 1 ≠ -j := by
    simpa only [Nat.cast_one] using TauCeti.add_natCast_ne_neg_natCast hc 1
  simp only [← Gamma_mul_regularizedGaussHGFun hc, ← Gamma_mul_regularizedGaussHGFun hc1,
    Gamma_add_one c hc0]
  linear_combination c * Gamma c * regularizedGaussHGFun_contiguous_15_5_16 a b c hz

/-- **Gauss's contiguous relation DLMF 15.5.17** on the open unit disk, for `c - 1` not a
nonpositive integer. -/
theorem ordinaryHypergeometric_contiguous_15_5_17 {a b c z : ℂ} (hc : ∀ j : ℕ, c - 1 ≠ -j)
    (hz : ‖z‖ < 1) :
    (a - 1 + (b + 1 - c) * z) * ₂F₁ a b c z + (c - a) * ₂F₁ (a - 1) b c z -
      (c - 1) * (1 - z) * ₂F₁ a b (c - 1) z = 0 := by
  have hc1 : c - 1 ≠ 0 := by simpa using hc 0
  have hΓ : Gamma c = (c - 1) * Gamma (c - 1) := by
    rw [← Gamma_add_one (c - 1) hc1, sub_add_cancel]
  have hc' : ∀ j : ℕ, c ≠ -j := by
    simpa only [Nat.cast_one, sub_add_cancel] using TauCeti.add_natCast_ne_neg_natCast hc 1
  simp only [← Gamma_mul_regularizedGaussHGFun hc, ← Gamma_mul_regularizedGaussHGFun hc', hΓ]
  linear_combination (c - 1) * Gamma (c - 1) * regularizedGaussHGFun_contiguous_15_5_17 a b c hz

/-- **Gauss's contiguous relation DLMF 15.5.18** on the open unit disk, for `c - 1` not a
nonpositive integer. -/
theorem ordinaryHypergeometric_contiguous_15_5_18 {a b c z : ℂ} (hc : ∀ j : ℕ, c - 1 ≠ -j)
    (hz : ‖z‖ < 1) :
    c * (c - 1) * (z - 1) * ₂F₁ a b (c - 1) z +
      c * (c - 1 - (2 * c - a - b - 1) * z) * ₂F₁ a b c z +
      (c - a) * (c - b) * z * ₂F₁ a b (c + 1) z = 0 := by
  have hc' : ∀ j : ℕ, c ≠ -j := by
    simpa only [Nat.cast_one, sub_add_cancel] using TauCeti.add_natCast_ne_neg_natCast hc 1
  linear_combination c * ordinaryHypergeometric_contiguous_15_5_17 (a := a) (b := b) hc hz +
    (c - a) * ordinaryHypergeometric_contiguous_15_5_16 (a := a) (b := b) hc' hz

end Complex
