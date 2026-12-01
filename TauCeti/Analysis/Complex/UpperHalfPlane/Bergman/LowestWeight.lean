/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The norm of the lowest weight vector of `A²_n`

For a natural number `n ≥ 2`, the function `(z + i) ^ (-n)` lies in the weighted Bergman space
`A²_n` of the upper half-plane for `y ^ (n - 2) dx dy` (main's
`TauCeti.memLp_add_I_pow_inv_upperHalfPlaneWeightedMeasure`), where it spans the lowest weight
of the holomorphic discrete series of weight `n`. Its square norm is

`∫ |z + i| ^ (-2 n) y ^ (n - 2) dx dy = π / ((n - 1) 4 ^ (n - 1))`

(`TauCeti.lintegral_enorm_inv_add_I_pow_sq_upperHalfPlaneWeightedMeasure`).

With `b = y + 1`, the `x`-integral is `∫ (x ^ 2 + b ^ 2) ^ (-n) dx = b ^ (1 - 2 n) Β(1/2, n - 1/2)`
(Tau Ceti's `TauCeti.integral_one_add_sq_div_rpow`), and the `y`-integral is Euler's second beta
integral `∫₀^∞ y ^ (n - 2) (1 + y) ^ (1 - 2 n) dy = Β(n - 1, n)`
(`TauCeti.integral_rpow_mul_one_add_rpow`). Legendre's duplication formula
`Γ(n - 1/2) Γ(n) = 2 ^ (2 - 2 n) √π Γ(2 n - 1)` (Mathlib's `Real.Gamma_mul_Gamma_add_half`) gives
`Β(1/2, n - 1/2) Β(n - 1, n) = π / ((n - 1) 4 ^ (n - 1))`.

The reproducing kernel vector `K_i` of the point `i` in `A²_n` spans the lowest weight, so it is
a multiple of `(z + i) ^ (-n)`, and then `K(i, i) = |2 i| ^ (-2 n) / ‖(z + i) ^ (-n)‖²`. With the
value above this is `(n - 1) / (4 π)`, the formal degree `d_n` that VonNeumannAlgebras Layer 9
records for the holomorphic discrete series in its Haar normalization.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (the holomorphic discrete series of `PSL₂(ℝ)` and its formal degree).
-/

public section

open MeasureTheory Set Complex ProbabilityTheory
open scoped ENNReal Real

namespace TauCeti

/-- **The beta product for the lowest weight vector**:
`Β(1/2, n - 1/2) Β(n - 1, n) = π / ((n - 1) 4 ^ (n - 1))` for real `n > 1`, written with
`4 ^ (n - 1) = 2 ^ (2 n - 2)`. -/
private theorem beta_one_half_mul_beta_sub_one {n : ℝ} (hn : 1 < n) :
    beta (1 / 2) (n - 1 / 2) * beta (n - 1) n = π / ((n - 1) * 2 ^ (2 * n - 2)) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (n - 1 / 2)
  rw [show n - 1 / 2 + 1 / 2 = n by ring, show 2 * (n - 1 / 2) = 2 * n - 1 by ring,
    show 1 - (2 * n - 1) = -(2 * n - 2) by ring] at hdup
  have hn1 : 0 < n - 1 := by linarith
  have hΓn : Real.Gamma n = (n - 1) * Real.Gamma (n - 1) := by
    rw [← Real.Gamma_add_one hn1.ne', sub_add_cancel]
  have hΓn1 : 0 < Real.Gamma (n - 1) := Real.Gamma_pos_of_pos hn1
  have hΓ2 : 0 < Real.Gamma (2 * n - 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : (2 : ℝ) ^ (-(2 * n - 2)) * 2 ^ (2 * n - 2) = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  simp only [beta, Real.Gamma_one_half_eq, show 1 / 2 + (n - 1 / 2) = n by ring,
    show n - 1 + n = 2 * n - 1 by ring]
  have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  rw [hΓn] at hdup
  rw [hΓn, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (√π * Real.Gamma (n - 1) * (n - 1) * 2 ^ (2 * n - 2)) * hdup +
    (Real.Gamma (2 * n - 1) * Real.Gamma (n - 1) * (n - 1) * 2 ^ (-(2 * n - 2)) *
      2 ^ (2 * n - 2)) * hsq +
    (Real.Gamma (2 * n - 1) * Real.Gamma (n - 1) * (n - 1) * π) * h2

/-- The Cauchy-type kernel `(x ^ 2 + b ^ 2) ^ (-n)` is `b ^ (-2 n) (1 + x ^ 2 / b ^ 2) ^ (-n)`. -/
private theorem inv_sq_add_sq_pow_eq {b : ℝ} (hb : 0 < b) (n : ℕ) (x : ℝ) :
    ((x ^ 2 + b ^ 2) ^ n)⁻¹ = (b ^ 2) ^ (-(n : ℝ)) * (1 + x ^ 2 / b ^ 2) ^ (-(n : ℝ)) := by
  have hb2 : 0 < b ^ 2 := by positivity
  rw [← Real.mul_rpow hb2.le (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hb2.ne',
    Real.rpow_neg (by positivity), Real.rpow_natCast, add_comm]

/-- `∫ (x ^ 2 + b ^ 2) ^ (-n) dx = b ^ (1 - 2 n) Β(1/2, n - 1/2)` for `b > 0` and `n ≥ 1`, with
integrability. -/
private theorem integral_inv_sq_add_sq_pow {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ ((x ^ 2 + b ^ 2) ^ n)⁻¹) ∧
      ∫ x : ℝ, ((x ^ 2 + b ^ 2) ^ n)⁻¹ = b ^ (1 - 2 * (n : ℝ)) * beta (1 / 2) (n - 1 / 2) := by
  have hs : (1 / 2 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb2 : 0 < b ^ 2 := by positivity
  simp_rw [inv_sq_add_sq_pow_eq hb n]
  refine ⟨(integrable_one_add_sq_div_rpow hb2 hs).const_mul _, ?_⟩
  rw [integral_const_mul, integral_one_add_sq_div_rpow hb2 hs, Real.sqrt_sq hb.le, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb.le, ← Real.rpow_add_one hb.ne']
  push_cast
  ring_nf

/-- The weighted integrand at `z = x + i y`: `y ^ (n - 2) |z + i| ^ (-2 n)`. -/
private theorem ofReal_rpow_mul_enorm_inv_add_I_pow_sq (n : ℕ) (z : ℂ) :
    ENNReal.ofReal (z.im ^ ((n : ℝ) - 2)) * ‖((z + I) ^ n)⁻¹‖ₑ ^ 2 =
      ENNReal.ofReal (z.im ^ ((n : ℝ) - 2) * ((z.re ^ 2 + (z.im + 1) ^ 2) ^ n)⁻¹) := by
  have hsq : ‖z + I‖ ^ 2 = z.re ^ 2 + (z.im + 1) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp [sq]
  have hnorm : ‖((z + I) ^ n)⁻¹‖ ^ 2 = ((z.re ^ 2 + (z.im + 1) ^ 2) ^ n)⁻¹ := by
    simp only [norm_inv, norm_pow, ← hsq]
    ring
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm,
    ← ENNReal.ofReal_mul' (by positivity)]

/-- The `x`-integral of the weighted integrand at height `y > 0`. -/
private theorem lintegral_slice_eq {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x : ℝ, ENNReal.ofReal (y ^ ((n : ℝ) - 2) * ((x ^ 2 + (y + 1) ^ 2) ^ n)⁻¹) =
      ENNReal.ofReal (beta (1 / 2) (n - 1 / 2) *
        (y ^ (((n : ℝ) - 1) - 1) * (1 + y) ^ (-(((n : ℝ) - 1) + n)))) := by
  obtain ⟨hint, hval⟩ := integral_inv_sq_add_sq_pow (b := y + 1) (by linarith) hn
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (ae_of_all _ fun x ↦ by positivity), integral_const_mul, hval]
  congr 1
  rw [add_comm y 1, show ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 by ring,
    show -(((n : ℝ) - 1) + n) = 1 - 2 * n by ring]
  ring

/-- **The norm of the lowest weight vector of `A²_n`**: for `n ≥ 2`,
`∫ |z + i| ^ (-2 n) y ^ (n - 2) dx dy = π / ((n - 1) 4 ^ (n - 1))`. -/
theorem lintegral_enorm_inv_add_I_pow_sq_upperHalfPlaneWeightedMeasure {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ z, ‖((z + I) ^ n)⁻¹‖ₑ ^ 2 ∂upperHalfPlaneWeightedMeasure ((n : ℝ) - 2) =
      ENNReal.ofReal (π / ((n - 1) * 4 ^ (n - 1))) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  set F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (p.2 ^ ((n : ℝ) - 2) * ((p.1 ^ 2 + (p.2 + 1) ^ 2) ^ n)⁻¹) with hF
  have hFm : Measurable F := by fun_prop
  -- move to `ℝ × ℝ` and integrate over `x` first
  have hset : UpperHalfPlane.upperHalfPlaneSet = (univ : Set ℝ) ×ℂ Ioi (0 : ℝ) := by
    ext z
    simp [UpperHalfPlane.upperHalfPlaneSet, mem_reProdIm]
  have htrans : ∫⁻ z in (univ : Set ℝ) ×ℂ Ioi (0 : ℝ), F (measurableEquivRealProd z) =
      ∫⁻ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), F p := by
    have h := (volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
      measurableEquivRealProd.symm.measurableEmbedding (fun z ↦ F (measurableEquivRealProd z))
      ((univ : Set ℝ) ×ℂ Ioi (0 : ℝ))).symm
    simp only [MeasurableEquiv.apply_symm_apply] at h
    exact h
  rw [upperHalfPlaneWeightedMeasure_def, lintegral_weightedAreaMeasure (by fun_prop) (by fun_prop),
    coe_upperHalfPlaneOpens, hset]
  simp_rw [ofReal_rpow_mul_enorm_inv_add_I_pow_sq]
  rw [show (fun z : ℂ ↦ ENNReal.ofReal (z.im ^ ((n : ℝ) - 2) *
      ((z.re ^ 2 + (z.im + 1) ^ 2) ^ n)⁻¹)) = fun z ↦ F (measurableEquivRealProd z) from rfl,
    htrans, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    ← lintegral_prod_swap,
    lintegral_prod (fun p : ℝ × ℝ ↦ F p.swap) (hFm.comp measurable_swap).aemeasurable]
  simp only [Prod.swap_prod_mk, hF]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦
      lintegral_slice_eq (by omega) hy,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_rpow_mul_one_add_rpow (by linarith) (by linarith)).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y (hy : 0 < y) ↦
        mul_nonneg (ProbabilityTheory.beta_pos (by norm_num) (by linarith)).le
          (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg (by linarith) _)))),
    integral_const_mul, integral_rpow_mul_one_add_rpow (by linarith) (by linarith),
    beta_one_half_mul_beta_sub_one hn1]
  congr 2
  rw [show (2 : ℝ) * n - 2 = ((2 * (n - 1) : ℕ) : ℝ) by push_cast [show 1 ≤ n by omega]; ring,
    Real.rpow_natCast, pow_mul]
  norm_num

end TauCeti
