/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman
import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman.Nonzero
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The norm of the lowest weight vector of `A²_n`

For `α > -1` and a natural number `m` with `α + 2 < 2 m`, the function `(z + i) ^ (-m)` is square
integrable on the upper half-plane for `y ^ α dx dy`
(`TauCeti.memLp_add_I_pow_inv_upperHalfPlaneWeightedMeasure`), and its square norm is a product of
two beta values,

`∫ |z + i| ^ (-2 m) y ^ α dx dy = Β(1/2, m - 1/2) Β(α + 1, 2 m - α - 2)`

(`TauCeti.lintegral_enorm_add_I_pow_inv_sq_upperHalfPlaneWeightedMeasure`). With `b = y + 1`, the
`x`-integral is `∫ (x ^ 2 + b ^ 2) ^ (-m) dx = b ^ (1 - 2 m) Β(1/2, m - 1/2)`
(`TauCeti.integral_sq_add_sq_rpow`), and the `y`-integral is Euler's second beta integral
`∫₀^∞ y ^ α (1 + y) ^ (1 - 2 m) dy = Β(α + 1, 2 m - α - 2)`
(`TauCeti.integral_rpow_mul_one_add_rpow`).

For a natural number `n ≥ 2`, the weight `α = n - 2` and the power `m = n` give the weighted
Bergman space `A²_n`, where `(z + i) ^ (-n)` spans the lowest weight of the holomorphic discrete
series of weight `n`. Legendre's duplication formula
(`ProbabilityTheory.beta_one_half_mul_beta_sub_one`) evaluates its square norm as

`∫ |z + i| ^ (-2 n) y ^ (n - 2) dx dy = π / ((n - 1) 4 ^ (n - 1))`

(`TauCeti.lintegral_enorm_add_I_pow_inv_sq_upperHalfPlaneWeightedMeasure_natCast_sub_two`).

The reproducing kernel vector `K_i` of the point `i` in `A²_n` spans the lowest weight, so it is
a multiple of `(z + i) ^ (-n)`, and then `K(i, i) = |2 i| ^ (-2 n) / ‖(z + i) ^ (-n)‖²`. With the
value above this is `(n - 1) / (4 π)`, the formal degree of the holomorphic discrete series of
weight `n` for the Haar measure `dx dy / y ^ 2` on the upper half-plane.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (the holomorphic discrete series of `PSL₂(ℝ)` and its formal degree).
-/

public section

open MeasureTheory Set Complex ProbabilityTheory
open scoped ENNReal Real

namespace TauCeti

/-- The `x`-integral of the weighted integrand `y ^ α |z + i| ^ (-2 m)` at height `y > 0`, in the
shape of the integrand of Euler's second beta integral. -/
private theorem lintegral_slice_eq (α : ℝ) {m : ℕ} (hm : (1 / 2 : ℝ) < m) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x : ℝ, ENNReal.ofReal (y ^ α * ((x ^ 2 + (y + 1) ^ 2) ^ m)⁻¹) =
      ENNReal.ofReal (beta (1 / 2) (m - 1 / 2) *
        (y ^ (α + 1 - 1) * (1 + y) ^ (-(α + 1 + (2 * m - α - 2))))) := by
  have hb : y + 1 ≠ 0 := by linarith
  have hinv : ∀ x : ℝ, ((x ^ 2 + (y + 1) ^ 2) ^ m)⁻¹ = (x ^ 2 + (y + 1) ^ 2) ^ (-(m : ℝ)) :=
    fun x ↦ by rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp_rw [hinv]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_sq_add_sq_rpow hb hm).const_mul _)
    (ae_of_all _ fun x ↦ by positivity), integral_const_mul, integral_sq_add_sq_rpow hb hm,
    abs_of_pos (by linarith : 0 < y + 1)]
  congr 1
  rw [add_comm 1 y, show α + 1 - 1 = α by ring,
    show -(α + 1 + (2 * (m : ℝ) - α - 2)) = 1 - 2 * m by ring]
  ring

/-- **The square norm of `(z + i) ^ (-m)` for `y ^ α dx dy`**: for `α > -1` and `α + 2 < 2 m`,
`∫ |z + i| ^ (-2 m) y ^ α dx dy = Β(1/2, m - 1/2) Β(α + 1, 2 m - α - 2)`. -/
theorem lintegral_enorm_add_I_pow_inv_sq_upperHalfPlaneWeightedMeasure {α : ℝ} (hα : -1 < α)
    {m : ℕ} (hm : α + 2 < 2 * m) :
    ∫⁻ z, ‖((z + I) ^ m)⁻¹‖ₑ ^ 2 ∂upperHalfPlaneWeightedMeasure α =
      ENNReal.ofReal (beta (1 / 2) (m - 1 / 2) * beta (α + 1) (2 * m - α - 2)) := by
  have hm1 : (1 / 2 : ℝ) < m := by linarith
  set F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (p.2 ^ α * ((p.1 ^ 2 + (p.2 + 1) ^ 2) ^ m)⁻¹) with hF
  have hFm : Measurable F := by fun_prop
  have hint (z : ℂ) :
      ENNReal.ofReal (z.im ^ α) * ‖((z + I) ^ m)⁻¹‖ₑ ^ 2 = F (measurableEquivRealProd z) := by
    rw [enorm_add_I_pow_inv_sq, ← ENNReal.ofReal_mul' (by positivity), hF,
      measurableEquivRealProd_apply]
  -- move to `ℝ × ℝ` and integrate over `x` first
  rw [upperHalfPlaneWeightedMeasure_def, lintegral_weightedAreaMeasure (by fun_prop) (by fun_prop),
    coe_upperHalfPlaneOpens, ← reProdIm_univ_Ioi_zero]
  simp_rw [hint]
  refine (volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    measurableEquivRealProd.measurableEmbedding F (univ ×ˢ Ioi 0)).trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    ← lintegral_prod_swap,
    lintegral_prod (fun p : ℝ × ℝ ↦ F p.swap) (hFm.comp measurable_swap).aemeasurable]
  simp only [Prod.swap_prod_mk, hF]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ lintegral_slice_eq α hm1 hy,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_rpow_mul_one_add_rpow (a := α + 1) (b := 2 * m - α - 2) (by linarith)
        (by linarith)).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y (hy : 0 < y) ↦
        mul_nonneg (beta_pos (by norm_num) (by linarith)).le
          (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg (by linarith) _)))),
    integral_const_mul, integral_rpow_mul_one_add_rpow (by linarith) (by linarith)]

/-- **The norm of the lowest weight vector of `A²_n`**: for `n ≥ 2`,
`∫ |z + i| ^ (-2 n) y ^ (n - 2) dx dy = π / ((n - 1) 4 ^ (n - 1))`. -/
theorem lintegral_enorm_add_I_pow_inv_sq_upperHalfPlaneWeightedMeasure_natCast_sub_two {n : ℕ}
    (hn : 2 ≤ n) :
    ∫⁻ z, ‖((z + I) ^ n)⁻¹‖ₑ ^ 2 ∂upperHalfPlaneWeightedMeasure ((n : ℝ) - 2) =
      ENNReal.ofReal (π / ((n - 1) * 4 ^ (n - 1))) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  rw [lintegral_enorm_add_I_pow_inv_sq_upperHalfPlaneWeightedMeasure (by linarith) (by linarith),
    show (n : ℝ) - 2 + 1 = n - 1 by ring, show 2 * (n : ℝ) - (n - 2) - 2 = n by ring,
    beta_one_half_mul_beta_sub_one hn1]
  congr 2
  rw [show (2 : ℝ) * n - 2 = ((2 * (n - 1) : ℕ) : ℝ) by push_cast [show 1 ≤ n by omega]; ring,
    Real.rpow_natCast, pow_mul]
  norm_num

end TauCeti
