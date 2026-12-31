/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Approximation.BernsteinEllipse
import TauCeti.Analysis.Complex.Sqrt

/-!
# The Bernstein–Walsh inequality on `[-1, 1]`

The Joukowski map `w ↦ (w + w⁻¹) / 2` sends the exterior of the closed unit disc onto the
complement of `[-1, 1]`. With principal square roots, `w = z + √(z - 1) √(z + 1)` is the
preimage of `z` of absolute value at least one, for every `z ∈ ℂ`; its absolute value is one
exactly on `[-1, 1]`. With this explicit branch, the growth estimate for polynomials at
Joukowski images takes the pointwise form
`|p(z)| ≤ ‖p‖_{[-1,1]} |z + √(z - 1) √(z + 1)| ^ deg p`. The product `√(z - 1) √(z + 1)` cannot
be replaced by the principal root `√(z ^ 2 - 1)`, which selects the preimage inside the unit disc
when `z` lies off `[-1, 1]` and has negative real part.

The formulas for `√w` and `1 ± w⁻¹` convert expressions in the Joukowski variable to
principal powers of `z ± 1`.

## Main results

* `Complex.sqrt_add_one_add_sqrt_sub_one_ne_zero`: `√(z + 1) + √(z - 1) ≠ 0`.
* `Complex.sqrt_add_sqrt_mul_sqrt`: `√w = (√(z + 1) + √(z - 1)) / √2`.
* `Complex.one_sub_inv_add_sqrt_mul_sqrt`, `Complex.one_add_inv_add_sqrt_mul_sqrt`:
  `1 ± w⁻¹ = 2 √(z ± 1) / (√(z + 1) + √(z - 1))`.
* `Complex.joukowski_add_sqrt_mul_sqrt`: the Joukowski image of `z + √(z - 1) √(z + 1)` is `z`.
* `Complex.one_le_norm_add_sqrt_mul_sqrt`: `1 ≤ |z + √(z - 1) √(z + 1)|`.
* `Complex.norm_add_sqrt_mul_sqrt_eq_one_iff`: equality holds exactly for `z ∈ [-1, 1]`.
* `Polynomial.norm_eval_le_mul_norm_joukowski_pow`: the Bernstein–Walsh inequality on `[-1, 1]`.

## References

* S. V. Borodachov, D. P. Hardin, E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, (4.6.4), p. 179.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Chapter 8.
-/

public section

namespace Complex

/-- The Joukowski map sends `z + √(z - 1) √(z + 1)` to `z`. -/
theorem joukowski_add_sqrt_mul_sqrt (z : ℂ) :
    (z + sqrt (z - 1) * sqrt (z + 1) + (z + sqrt (z - 1) * sqrt (z + 1))⁻¹) / 2 = z := by
  have hmul : (z + sqrt (z - 1) * sqrt (z + 1)) * (z - sqrt (z - 1) * sqrt (z + 1)) = 1 := by
    linear_combination -sqrt (z + 1) ^ 2 * sq_sqrt (z - 1) - (z - 1) * sq_sqrt (z + 1)
  rw [← eq_inv_of_mul_eq_one_right hmul]
  ring

/-- The sum of principal roots in the Joukowski formulas never vanishes. -/
theorem sqrt_add_one_add_sqrt_sub_one_ne_zero (x : ℂ) :
    sqrt (x + 1) + sqrt (x - 1) ≠ 0 := by
  rw [Ne, sqrt_add_sqrt_eq_zero_iff]
  rintro ⟨h₁, h₂⟩
  exact two_ne_zero (α := ℂ) (by linear_combination h₁ - h₂)

/-- For `w = x + √(x - 1) √(x + 1)`, we have
`1 - w⁻¹ = 2 √(x - 1) / (√(x + 1) + √(x - 1))`. -/
theorem one_sub_inv_add_sqrt_mul_sqrt (x : ℂ) :
    1 - (x + sqrt (x - 1) * sqrt (x + 1))⁻¹ =
      2 * sqrt (x - 1) / (sqrt (x + 1) + sqrt (x - 1)) := by
  have ha := sq_sqrt (x + 1)
  have hb := sq_sqrt (x - 1)
  have hw := joukowski_add_sqrt_mul_sqrt x
  set a := sqrt (x + 1)
  set b := sqrt (x - 1)
  apply (eq_div_iff (sqrt_add_one_add_sqrt_sub_one_ne_zero x)).2
  linear_combination -2 * (a + b) * hw + b * ha + a * hb

/-- For `w = x + √(x - 1) √(x + 1)`, we have
`1 + w⁻¹ = 2 √(x + 1) / (√(x + 1) + √(x - 1))`. -/
theorem one_add_inv_add_sqrt_mul_sqrt (x : ℂ) :
    1 + (x + sqrt (x - 1) * sqrt (x + 1))⁻¹ =
      2 * sqrt (x + 1) / (sqrt (x + 1) + sqrt (x - 1)) := by
  have h := one_sub_inv_add_sqrt_mul_sqrt x
  have hsum := sqrt_add_one_add_sqrt_sub_one_ne_zero x
  rw [eq_div_iff hsum] at h ⊢
  linear_combination -h

/-- For `w = x + √(x - 1) √(x + 1)`, we have
`√w = (√(x + 1) + √(x - 1)) / √2`. -/
theorem sqrt_add_sqrt_mul_sqrt (x : ℂ) :
    sqrt (x + sqrt (x - 1) * sqrt (x + 1)) = (sqrt (x + 1) + sqrt (x - 1)) / √2 := by
  have hs := arg_sqrt_add_sqrt_mem_Ioc (x + 1) (x - 1)
  have hw : x + sqrt (x - 1) * sqrt (x + 1) = (sqrt (x + 1) + sqrt (x - 1)) ^ 2 / 2 := by
    linear_combination -(sq_sqrt (x + 1) + sq_sqrt (x - 1)) / 2
  rw [hw, ← ofReal_ofNat, sqrt_div_ofReal _ zero_le_two, ← cpow_one_half_eq_sqrt, one_div,
    pow_cpow_ofNat_inv hs.1 hs.2]

/-- For every `z`, the Joukowski preimage `z + √(z - 1) √(z + 1)` of `z` lies outside the open
unit disc. -/
theorem one_le_norm_add_sqrt_mul_sqrt (z : ℂ) : 1 ≤ ‖z + sqrt (z - 1) * sqrt (z + 1)‖ := by
  set a := sqrt (z - 1) with ha
  set b := sqrt (z + 1) with hb
  have ha2 : a ^ 2 = z - 1 := sq_sqrt _
  have hb2 : b ^ 2 = z + 1 := sq_sqrt _
  have him : 0 ≤ a.im * b.im := by
    rcases le_or_gt 0 z.im with h | h
    · exact mul_nonneg (sqrt_im_nonneg (by simpa using h)) (sqrt_im_nonneg (by simpa using h))
    · rw [ha, hb, sqrt, sqrt, cpow_inv_two_im_eq_neg_sqrt (by simpa using h),
        cpow_inv_two_im_eq_neg_sqrt (by simpa using h), neg_mul_neg]
      positivity
  have hre : 0 ≤ (a * (starRingEnd ℂ) b).re := by
    have := mul_nonneg (sqrt_re_nonneg (z - 1)) (sqrt_re_nonneg (z + 1))
    rw [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add]
    exact add_nonneg this him
  have hfoci : 2 ≤ ‖z + 1‖ + ‖z - 1‖ := by
    have := norm_sub_le (z + 1) (z - 1)
    rwa [show z + 1 - (z - 1) = 2 by ring, Complex.norm_two] at this
  have hnorm : ‖a + b‖ ^ 2 = ‖z - 1‖ + ‖z + 1‖ + 2 * (a * (starRingEnd ℂ) b).re := by
    rw [Complex.sq_norm, normSq_add, ← Complex.sq_norm, ← Complex.sq_norm,
      ← norm_pow, ← norm_pow, ha2, hb2]
  have hw : z + a * b = (a + b) ^ 2 / 2 := by linear_combination -(ha2 + hb2) / 2
  rw [hw, norm_div, norm_pow, Complex.norm_two, hnorm]
  linarith

/-- The Joukowski preimage `z + √(z - 1) √(z + 1)` of `z` lies on the unit circle exactly when
`z` is a real number in `[-1, 1]`. -/
theorem norm_add_sqrt_mul_sqrt_eq_one_iff {z : ℂ} :
    ‖z + sqrt (z - 1) * sqrt (z + 1)‖ = 1 ↔ ∃ x ∈ Set.Icc (-1 : ℝ) 1, (x : ℂ) = z := by
  have hJ := joukowski_add_sqrt_mul_sqrt z
  have h1 := one_le_norm_add_sqrt_mul_sqrt z
  constructor
  · intro h
    rw [inv_eq_conj h, ← re_eq_add_conj] at hJ
    exact ⟨_, abs_le.mp ((abs_re_le_norm _).trans_eq h), hJ⟩
  · rintro ⟨x, hx, rfl⟩
    refine h1.antisymm' (le_of_forall_gt fun ρ hρ ↦ ?_)
    rw [← TauCeti.joukowski_mem_bernsteinEllipse_iff hρ.le h1, hJ]
    exact TauCeti.ofReal_mem_bernsteinEllipse_of_mem_Icc hρ hx

end Complex

/-- The **Bernstein–Walsh inequality** on `[-1, 1]`: a complex polynomial `p` satisfies
`|p(z)| ≤ ‖p‖_{[-1,1]} |z + √(z - 1) √(z + 1)| ^ deg p` at every `z ∈ ℂ`, with principal square
roots, where `‖p‖_{[-1,1]}` is the supremum of `|p|` on `[-1, 1]`. -/
theorem Polynomial.norm_eval_le_mul_norm_joukowski_pow (p : Polynomial ℂ) (z : ℂ) :
    ‖p.eval z‖ ≤ (⨆ x : Set.Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖) *
      ‖z + (z - 1) ^ (1 / 2 : ℂ) * (z + 1) ^ (1 / 2 : ℂ)‖ ^ p.natDegree := by
  have hbdd : BddAbove (Set.range fun x : Set.Icc (-1 : ℝ) 1 ↦ ‖p.eval (x : ℂ)‖) :=
    (isCompact_range (p.continuous.comp Complex.continuous_ofReal |>.comp
      continuous_subtypeVal).norm).bddAbove
  have h := p.norm_eval_joukowski_le_of_one_le_norm le_rfl (fun x hx ↦ le_ciSup hbdd ⟨x, hx⟩)
    (Complex.one_le_norm_add_sqrt_mul_sqrt z)
  rw [Complex.joukowski_add_sqrt_mul_sqrt, mul_comm] at h
  simpa only [Complex.sqrt, one_div] using h
