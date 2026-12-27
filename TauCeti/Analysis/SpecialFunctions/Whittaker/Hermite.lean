/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Hermite

/-!
# The Hermite polynomials as Whittaker functions

The Whittaker forms of the Hermite cases of Kummer's and Tricomi's functions
(`TauCeti/Analysis/SpecialFunctions/Hypergeometric/Kummer/Tricomi/Hermite.lean`). With the
physicists' Hermite polynomials written through Mathlib's probabilists' polynomials as
`H_n(z) = √2ⁿ He_n(√2 z)`, and principal powers throughout:

* `M_{¼+n,−¼}(z²) = (-1)ⁿ n! / (2n)! · e^{−z²/2} z^{1/2} H_{2n}(z)` (DLMF 13.18.14);
* `M_{¾+n,¼}(z²) = (-1)ⁿ n! / (2 (2n + 1)!) · e^{−z²/2} z^{1/2} H_{2n+1}(z)` (DLMF 13.18.15);
* `W_{¼+½n,¼}(z²) = 2⁻ⁿ e^{−z²/2} z^{1/2} H_n(z)` (DLMF 13.18.16).

The definitions of `Complex.whittakerM` and `Complex.whittakerW` carry the principal power
`(z²)^{½+μ}`, which agrees with `z^{1+2μ}` for `−π/2 < arg z ≤ π/2`, so the three identities are
stated in that range (at `z = 0` both sides vanish). Outside it they fail in general: at `n = 2`,
`z = −0.8 + 0.3i` the right side of 13.18.16 is `i` times the left side. The forms follow from
DLMF 13.6.16–13.6.18 (`Complex.Gamma_one_half_mul_regularizedHGFun_neg_natCast_eq_hermite`,
`Complex.Gamma_three_halves_mul_regularizedHGFun_neg_natCast_eq_hermite` and
`Complex.kummerU_three_halves_eq_hermite`) by the definitions DLMF 13.14.2–13.14.3.

## Main results

* `Complex.whittakerM_neg_one_quarter_sq_eq_hermite`: DLMF 13.18.14.
* `Complex.whittakerM_one_quarter_sq_eq_hermite`: DLMF 13.18.15.
* `Complex.whittakerW_one_quarter_sq_eq_hermite`: DLMF 13.18.16.

## References

* NIST Digital Library of Mathematical Functions, §13.18(v), <https://dlmf.nist.gov/13.18.v>.
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer, 1969, (2.28a,b), pp. 23–24.
-/

public section

open Polynomial
open scoped Nat Real

namespace Complex

/-- **DLMF 13.18.14**: `M_{¼+n,−¼}(z²) = (-1)ⁿ n! / (2n)! · e^{−z²/2} z^{1/2} H_{2n}(z)` for
`−π/2 < arg z ≤ π/2`, with `H_n(z) = √2ⁿ He_n(√2 z)`. -/
theorem whittakerM_neg_one_quarter_sq_eq_hermite (n : ℕ) {z : ℂ} (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    whittakerM (1 / 4 + n) (-1 / 4) (z ^ 2) =
      (-1) ^ n * n ! / (2 * n)! * exp (-z ^ 2 / 2) * z ^ (1 / 2 : ℂ) *
        ((√2 : ℂ) ^ (2 * n) * aeval (√2 * z) (hermite (2 * n))) := by
  have h := Gamma_one_half_mul_regularizedHGFun_neg_natCast_eq_hermite n z
  rw [whittakerM_def, show (1 : ℂ) + 2 * (-1 / 4) = 1 / 2 by norm_num,
    show (1 / 2 : ℂ) + -1 / 4 - (1 / 4 + n) = -n by ring,
    show (1 / 2 : ℂ) + -1 / 4 = 1 / 4 by norm_num,
    ← cpow_ofNat_mul' (x := z) (n := 2) (by linarith) (by linarith),
    show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num, ← neg_div]
  linear_combination exp (-z ^ 2 / 2) * z ^ (1 / 2 : ℂ) * h

/-- **DLMF 13.18.15**:
`M_{¾+n,¼}(z²) = (-1)ⁿ n! / (2 (2n + 1)!) · e^{−z²/2} z^{1/2} H_{2n+1}(z)` for
`−π/2 < arg z ≤ π/2`, with `H_n(z) = √2ⁿ He_n(√2 z)`. -/
theorem whittakerM_one_quarter_sq_eq_hermite (n : ℕ) {z : ℂ} (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    whittakerM (3 / 4 + n) (1 / 4) (z ^ 2) =
      (-1) ^ n * n ! / (2 * (2 * n + 1)!) * exp (-z ^ 2 / 2) * z ^ (1 / 2 : ℂ) *
        ((√2 : ℂ) ^ (2 * n + 1) * aeval (√2 * z) (hermite (2 * n + 1))) := by
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num [whittakerM_def]
  have h := Gamma_three_halves_mul_regularizedHGFun_neg_natCast_eq_hermite n hz
  have hp : z ^ (3 / 2 : ℂ) = z ^ (1 / 2 : ℂ) * z := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, cpow_add _ _ hz, cpow_one]
  rw [whittakerM_def, show (1 : ℂ) + 2 * (1 / 4) = 3 / 2 by norm_num,
    show (1 / 2 : ℂ) + 1 / 4 - (3 / 4 + n) = -n by ring,
    show (1 / 2 : ℂ) + 1 / 4 = 3 / 4 by norm_num,
    ← cpow_ofNat_mul' (x := z) (n := 2) (by linarith) (by linarith),
    show (2 : ℂ) * (3 / 4) = 3 / 2 by norm_num, hp, ← neg_div]
  have hf : ((2 * n + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [show Gamma (3 / 2) * exp (-z ^ 2 / 2) * (z ^ (1 / 2 : ℂ) * z) *
      regularizedHGFun {-(n : ℂ)} {3 / 2} (z ^ 2) = exp (-z ^ 2 / 2) * (z ^ (1 / 2 : ℂ) * z) *
      (Gamma (3 / 2) * regularizedHGFun {-(n : ℂ)} {3 / 2} (z ^ 2)) by ring, h]
  field_simp

/-- **DLMF 13.18.16**: `W_{¼+½n,¼}(z²) = 2⁻ⁿ e^{−z²/2} z^{1/2} H_n(z)` for
`−π/2 < arg z ≤ π/2`, with `H_n(z) = √2ⁿ He_n(√2 z)`. -/
theorem whittakerW_one_quarter_sq_eq_hermite (n : ℕ) {z : ℂ} (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    whittakerW (1 / 4 + n / 2) (1 / 4) (z ^ 2) =
      2⁻¹ ^ n * exp (-z ^ 2 / 2) * z ^ (1 / 2 : ℂ) *
        ((√2 : ℂ) ^ n * aeval (√2 * z) (hermite n)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num [whittakerW_def]
  have hp : z ^ (3 / 2 : ℂ) = z ^ (1 / 2 : ℂ) * z := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, cpow_add _ _ hz, cpow_one]
  rw [whittakerW_def, show (1 : ℂ) + 2 * (1 / 4) = 3 / 2 by norm_num,
    show (1 / 2 : ℂ) + 1 / 4 - (1 / 4 + n / 2) = 1 / 2 - n / 2 by ring,
    show (1 / 2 : ℂ) + 1 / 4 = 3 / 4 by norm_num,
    ← cpow_ofNat_mul' (x := z) (n := 2) (by linarith) (by linarith),
    show (2 : ℂ) * (3 / 4) = 3 / 2 by norm_num, hp, kummerU_three_halves_eq_hermite n hz h₁ h₂]
  field_simp

end Complex
