/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq

/-!
# Poisson's integral for the modified Bessel function `I_ν`

For `Re ν > −1/2` and every complex `z`, with the principal power `(z/2)^ν`,

`I_ν(z) = 2(z/2)^ν/(√π Γ(ν + ½)) ∫₀¹ (1 − t²)^{ν−1/2} cosh(zt) dt`

(DLMF 10.32.2, with the integral over `[−1, 1]` folded onto `[0, 1]`). It follows from the power
series of `cosh` by term-by-term integration against the weight `(1 − t²)^{ν−1/2}`, whose even
moments are Beta integrals, compared with the power series of `I_ν`.

## Main results

* `Complex.besselI_eq_integral`: Poisson's integral of `I_ν` over `[0, 1]`.

The result corresponds to `besselI_eq_poisson_integral` in `DLMF/Bessel/Elementary.lean` of
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), stated there over `[−1, 1]`
with `e^{zt}` on the slit plane; the proof here is written for the Tau Ceti API, as for Poisson's
integrals of the Struve functions, with AI assistance (Claude).

## References

* *NIST Digital Library of Mathematical Functions*, §10.32, <https://dlmf.nist.gov/10.32>.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.7.5)–(4.7.6), p. 204.
-/

public section

noncomputable section

open MeasureTheory
open scoped Nat Real

namespace Complex

/-- **Poisson's integral for `I_ν`** (DLMF 10.32.2): for `Re ν > −1/2` and every `z`, with the
principal power, `I_ν(z) = 2(z/2)^ν/(√π Γ(ν + ½)) ∫₀¹ (1 − t²)^{ν−1/2} cosh(zt) dt`. -/
theorem besselI_eq_integral {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    besselI ν z = 2 * (z / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (z * t) := by
  have hs : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  have hS := hasSum_integral_one_sub_sq_cpow_mul hs (c := fun k => z ^ (2 * k) / (2 * k)!)
    (fun k => 2 * k) fun t _ => (hasSum_cosh (z * t)).congr_fun fun k => by rw [mul_pow]; ring
  simp_rw [integral_one_sub_sq_cpow_mul_pow hs] at hS
  refine (hasSum_besselI ν z).unique ((hS.mul_left _).congr_fun fun k => ?_)
  have : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG : Gamma (ν + 1 / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re, div_ofNat_re, one_re]; linarith)
  have hG2 : Gamma (ν + 1 + k) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by
      simp only [add_re, one_re, natCast_re]; linarith [k.cast_nonneg (α := ℝ)])
  have : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have : (((2 * k)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (2 * k).factorial_ne_zero
  -- `Γ(k + ½) = (2k)! √π / (4ᵏ k!)`
  rw [show (((2 * k : ℕ) : ℂ) + 1) / 2 = k + 1 / 2 by push_cast; ring,
    show (k : ℂ) + 1 / 2 + (ν - 1 / 2 + 1) = ν + 1 + k by ring,
    show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, Gamma_natCast_add_half_eq_factorial,
    show (4 : ℂ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
  -- Hide the Gamma values and the power from `field_simp`, which would rewrite their arguments.
  generalize Gamma (ν + 1 / 2) = G at hG ⊢
  generalize Gamma (ν + 1 + k) = G2 at hG2 ⊢
  generalize (z / 2) ^ ν = P
  simp only [div_pow, ← pow_mul]
  field_simp

end Complex
