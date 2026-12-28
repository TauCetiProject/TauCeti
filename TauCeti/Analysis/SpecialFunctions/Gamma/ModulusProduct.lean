/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.Field
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.BalancedProduct
import TauCeti.Analysis.SpecialFunctions.Gamma.Conjugation

/-!
# The modulus of `Γ` on vertical lines

This file proves the infinite product for `Γ(x)² / |Γ(x + iy)|²` (DLMF 5.8.3), the resulting
monotonicity of `|Γ(x + iy)| / Γ(x)` in `x > 0`, and the values of `|Γ|²` on the lines
`Re z = 0` and `Re z = 1` (DLMF 5.4.3).

## Main results

* `TauCeti.norm_GammaSeq_div_GammaSeq_add_mul_I_sq`: the partial products of DLMF 5.8.3 as
  `|GammaSeq x n / GammaSeq (x + iy) n|²`.
* `TauCeti.hasProd_Gamma_norm_quotient`: for real `x ∉ {0, −1, −2, …}` and real `y`,
  `∏_{k ≥ 0} (1 + y²/(x + k)²) = Γ(x)² / |Γ(x + iy)|²` (DLMF 5.8.3).
* `TauCeti.norm_Gamma_add_mul_I_le`: `|Γ(x + iy)| ≤ Γ(x)/Γ(x′) · |Γ(x′ + iy)|` for
  `0 < x ≤ x′`.
* `TauCeti.Gamma_add_re_div_norm_Gamma_add_le`: `Γ(x + Re z)/|Γ(x + z)| ≤ Γ(Re z)/|Γ(z)|` for
  `Re z > 0` and `x ≥ 0`.
* `Real.norm_Gamma_mul_I_sq`: `|Γ(iy)|² = π / (y sinh(πy))` (DLMF 5.4.3).
* `TauCeti.norm_Gamma_one_add_mul_I_sq`: `|Γ(1 + iy)|² = πy / sinh(πy)` for `y ≠ 0`.
* `Nat.norm_Gamma_natCast_add_one_add_mul_I_sq`: the product formula for `|Γ(ℓ + 1 + iy)|²`.

## Implementation notes

The partial products and infinite product of 5.8.3 specialize the balanced product identities
`TauCeti.prod_range_prod_div_eq_GammaSeq` and `TauCeti.hasProd_balanced` to a conjugate pair.
The values on vertical lines come from the reflection formula `Complex.Gamma_mul_Gamma_one_sub` and
`Γ(conj z) = conj Γ(z)`.

The proofs of DLMF 5.8.3 and 5.4.3 are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Gamma/Products.lean` and
`DLMF/Gamma/SpecialValues.lean`. The product for `|Γ(ℓ + 1 + iy)|²` is adapted from
`DLMF/Coulomb/Basic/Properties.lean` (`norm_Gamma_nat_add_one_add_I_mul_sq`) in the same project.
-/

public section

open Filter Finset

open scoped Topology Real ComplexConjugate

noncomputable section

namespace TauCeti

open Complex

private theorem balanced_modulus_sum (x y : ℝ) :
    ∑ i : Fin 2, ![((x : ℂ) + y * I), ((x : ℂ) - y * I)] i =
      ∑ _ : Fin 2, (x : ℂ) := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_add_sub_cancel]

private theorem balanced_modulus_factor {x : ℝ} (hx : ∀ n : ℕ, x ≠ -(n : ℝ))
    (y : ℝ) (k : ℕ) :
    ∏ i : Fin 2, ((![((x : ℂ) + y * I), ((x : ℂ) - y * I)] i + k) / (x + k)) =
      ((1 + y ^ 2 / (x + k) ^ 2 : ℝ) : ℂ) := by
  have hxk : (x + k : ℝ) ≠ 0 := fun h ↦ hx k (eq_neg_of_add_eq_zero_left h)
  have hconj : conj ((x : ℂ) + y * I + k) = (x : ℂ) - y * I + k := by simp [sub_eq_add_neg]
  have hnorm : ‖(x : ℂ) + y * I + k‖ ^ 2 = (x + k) ^ 2 + y ^ 2 := by
    rw [add_right_comm, ← ofReal_natCast, ← ofReal_add, Complex.sq_norm, normSq_add_mul_I]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_mul_div_comm,
    ← hconj, mul_conj, normSq_eq_norm_sq, hnorm]
  push_cast
  have : (x : ℂ) + k ≠ 0 := by exact_mod_cast hxk
  field_simp

/-- The partial products of DLMF 5.8.3 are the squared moduli of quotients of Gauss sequences:
`|GammaSeq x n / GammaSeq (x + iy) n|² = ∏_{k ≤ n} (1 + y²/(x + k)²)` for `n > 0`. -/
theorem norm_GammaSeq_div_GammaSeq_add_mul_I_sq {x : ℝ} (hx : ∀ n : ℕ, x ≠ -(n : ℝ)) (y : ℝ)
    {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq x n / GammaSeq (x + y * I) n‖ ^ 2 =
      ∏ k ∈ range (n + 1), (1 + y ^ 2 / (x + k) ^ 2) := by
  have h := congrArg norm (prod_range_prod_div_eq_GammaSeq
    (a := ![((x : ℂ) + y * I), ((x : ℂ) - y * I)])
    (b := fun _ : Fin 2 ↦ (x : ℂ)) (balanced_modulus_sum x y) hn)
  have hpair : ‖GammaSeq ((x : ℂ) - y * I) n‖ = ‖GammaSeq ((x : ℂ) + y * I) n‖ := by
    simpa [sub_eq_add_neg] using congrArg norm (GammaSeq_conj ((x : ℂ) + y * I) n)
  have hval :
      ‖(GammaSeq x n * GammaSeq x n) /
        (GammaSeq (x + y * I) n * GammaSeq (x - y * I) n)‖ =
      ‖GammaSeq x n / GammaSeq (x + y * I) n‖ ^ 2 := by
    simp only [norm_div, norm_mul, hpair, ← pow_two, div_pow, norm_pow]
  have hnorm (k : ℕ) : ‖((1 + y ^ 2 / (x + k) ^ 2 : ℝ) : ℂ)‖ =
      1 + y ^ 2 / (x + k) ^ 2 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [balanced_modulus_factor hx, norm_prod, hnorm] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hval] at h
  exact h.symm

/-- **DLMF 5.8.3.** For real `x` that is not a nonpositive integer and real `y`, the product
`∏_{k ≥ 0} (1 + y²/(x + k)²)` converges to `Γ(x)² / |Γ(x + iy)|²`. -/
theorem hasProd_Gamma_norm_quotient {x : ℝ} (hx : ∀ n : ℕ, x ≠ -(n : ℝ)) (y : ℝ) :
    HasProd (fun k : ℕ => 1 + y ^ 2 / (x + k) ^ 2)
      (Real.Gamma x ^ 2 / ‖Gamma ((x : ℂ) + y * I)‖ ^ 2) := by
  have h := HasProd.norm (hasProd_balanced
    (![((x : ℂ) + y * I), ((x : ℂ) - y * I)])
    (fun _ : Fin 2 ↦ (x : ℂ)) (balanced_modulus_sum x y))
  have hpair : ‖Gamma ((x : ℂ) - y * I)‖ = ‖Gamma ((x : ℂ) + y * I)‖ := by
    simpa [sub_eq_add_neg] using congrArg norm (Gamma_conj ((x : ℂ) + y * I))
  have hval : ‖(∏ _ : Fin 2, Gamma (x : ℂ)) *
      (∏ i : Fin 2, Gamma (![((x : ℂ) + y * I), ((x : ℂ) - y * I)] i))⁻¹‖ =
      Real.Gamma x ^ 2 / ‖Gamma ((x : ℂ) + y * I)‖ ^ 2 := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Gamma_ofReal,
      ← pow_two, ← div_eq_mul_inv, norm_div, norm_mul, norm_pow, hpair, norm_real,
      Real.norm_eq_abs, sq_abs]
  have hnorm (k : ℕ) : ‖∏ i : Fin 2,
      (![((x : ℂ) + y * I), ((x : ℂ) - y * I)] i + k) / (x + k)‖ =
      1 + y ^ 2 / (x + k) ^ 2 := by
    rw [balanced_modulus_factor hx, norm_real, Real.norm_of_nonneg (by positivity)]
  simpa only [hnorm, hval] using h

/-- The modulus of `Γ` on a horizontal line, compared at two real parts: for `0 < x ≤ x′`,
`|Γ(x + iy)| ≤ Γ(x)/Γ(x′) · |Γ(x′ + iy)|`. This is the termwise comparison of the products in
DLMF 5.8.3. -/
theorem norm_Gamma_add_mul_I_le {x x' : ℝ} (hx : 0 < x) (hxx' : x ≤ x') (y : ℝ) :
    ‖Gamma ((x : ℂ) + y * I)‖ ≤ Real.Gamma x / Real.Gamma x' * ‖Gamma ((x' : ℂ) + y * I)‖ := by
  have hx' : 0 < x' := hx.trans_le hxx'
  have hne : ∀ {u : ℝ}, 0 < u → Gamma ((u : ℂ) + y * I) ≠ 0 := fun hu =>
    Gamma_ne_zero_of_re_pos (by simpa using hu)
  have hG' := Real.Gamma_pos_of_pos hx'
  have hN := norm_pos_iff.mpr (hne hx)
  have hN' := norm_pos_iff.mpr (hne hx')
  -- the termwise comparison of the two products
  have hle : Real.Gamma x' ^ 2 / ‖Gamma ((x' : ℂ) + y * I)‖ ^ 2 ≤
      Real.Gamma x ^ 2 / ‖Gamma ((x : ℂ) + y * I)‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto'
      (hasProd_Gamma_norm_quotient (Real.ne_neg_natCast_of_pos hx') y)
      (hasProd_Gamma_norm_quotient (Real.ne_neg_natCast_of_pos hx) y) fun s => ?_
    refine prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
    have h1 : (x + k) ^ 2 ≤ (x' + k) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
  have hsq : (‖Gamma ((x : ℂ) + y * I)‖ * Real.Gamma x') ^ 2 ≤
      (Real.Gamma x * ‖Gamma ((x' : ℂ) + y * I)‖) ^ 2 := by
    nlinarith
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  rw [div_mul_eq_mul_div, le_div_iff₀ hG']
  exact this

/-- Along a horizontal line the ratio `Γ(x + Re z)/|Γ(x + z)|` is largest at `x = 0`: for
`Re z > 0` and `x ≥ 0`, `Γ(x + Re z)/|Γ(x + z)| ≤ Γ(Re z)/|Γ(z)|`. -/
theorem Gamma_add_re_div_norm_Gamma_add_le {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 ≤ x) :
    Real.Gamma (x + z.re) / ‖Gamma (x + z)‖ ≤ Real.Gamma z.re / ‖Gamma z‖ := by
  have hxz : 0 < x + z.re := by positivity
  have h := norm_Gamma_add_mul_I_le hz (le_add_of_nonneg_left hx) z.im
  have harg : ((x + z.re : ℝ) : ℂ) + z.im * I = x + z := by
    push_cast
    rw [add_assoc, re_add_im]
  rw [re_add_im, harg, div_mul_eq_mul_div, le_div_iff₀ (Real.Gamma_pos_of_pos hxz)] at h
  rw [div_le_div_iff₀ (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simpa using hxz)))
    (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos hz))]
  linarith

/-- **DLMF 5.4.3.** `|Γ(iy)|² = π / (y sinh(πy))` for real `y`. At `y = 0` both sides are `0`,
since `Γ(0) = 0` and division by zero is `0`. -/
theorem _root_.Real.norm_Gamma_mul_I_sq (y : ℝ) :
    ‖Complex.Gamma (y * I)‖ ^ 2 = π / (y * Real.sinh (π * y)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hz : (y : ℂ) * I ≠ 0 := mul_ne_zero hy' I_ne_zero
  have hnorm : Gamma (y * I) * Gamma (-(y * I)) = (‖Gamma (y * I)‖ : ℂ) ^ 2 := by
    have hconj : conj ((y : ℂ) * I) = -(y * I) := by simp
    rw [← hconj, Gamma_conj, mul_conj, normSq_eq_norm_sq, ofReal_pow]
  have hrefl := Gamma_mul_Gamma_one_sub (y * I)
  have h1 : Gamma (1 - y * I) = -(y * I) * Gamma (-(y * I)) := by
    rw [← Gamma_add_one (-(y * I)) (neg_ne_zero.mpr hz)]
    ring_nf
  have hsin : sin (π * (y * I)) = I * Real.sinh (π * y) := by
    rw [show (π : ℂ) * (y * I) = ((π * y : ℝ) : ℂ) * I by push_cast; ring, sin_mul_I,
      ← ofReal_sinh, mul_comm]
  have hsinh : (Real.sinh (π * y) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hy)
  rw [h1, hsin, eq_div_iff (mul_ne_zero I_ne_zero hsinh)] at hrefl
  have hsq : ((‖Gamma (y * I)‖ ^ 2 : ℝ) : ℂ) = ((π / (y * Real.sinh (π * y)) : ℝ) : ℂ) := by
    rw [ofReal_pow, ← hnorm, ofReal_div, ofReal_mul, eq_div_iff (mul_ne_zero hy' hsinh)]
    linear_combination hrefl +
      Gamma (y * I) * Gamma (-(y * I)) * y * Real.sinh (π * y) * I_sq
  exact_mod_cast hsq

/-- `|Γ(1 + iy)|² = πy / sinh(πy)` for real `y ≠ 0` (DLMF 5.4.3 with the recurrence). The
value at `y = 0` is `Γ(1)² = 1`. -/
theorem norm_Gamma_one_add_mul_I_sq {y : ℝ} (hy : y ≠ 0) :
    ‖Gamma (1 + y * I)‖ ^ 2 = π * y / Real.sinh (π * y) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  rw [add_comm, Gamma_add_one _ (mul_ne_zero hy' I_ne_zero), norm_mul, mul_pow,
    Real.norm_Gamma_mul_I_sq y, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, sq_abs]
  field_simp

/-- `|Γ(ℓ + 1 + iη)|² = |Γ(1 + iη)|² ∏_{k=1}^{ℓ} (η² + k²)`. -/
theorem _root_.Nat.norm_Gamma_natCast_add_one_add_mul_I_sq (ℓ : ℕ) (η : ℝ) :
    ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ ^ 2 =
      ‖Gamma (1 + η * I)‖ ^ 2 * ∏ k ∈ Finset.Icc 1 ℓ, (η ^ 2 + (k : ℝ) ^ 2) := by
  have hp (n : ℕ) : ‖(ascPochhammer ℂ n).eval (1 + η * I)‖ ^ 2 =
      ∏ k ∈ Finset.Icc 1 n, (η ^ 2 + (k : ℝ) ^ 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, norm_mul, mul_pow, ih,
        Finset.prod_Icc_succ_top (by omega)]
      congr 1
      rw [Complex.sq_norm, show 1 + η * I + n = (((n : ℝ) + 1 : ℝ) : ℂ) + η * I by push_cast; ring,
        Complex.normSq_add_mul_I, Nat.cast_succ]
      ring
  -- Put the Gamma argument in the order used by the vertical-line API.
  have harg : (ℓ : ℂ) + 1 + η * I = 1 + η * I + ℓ := by ring
  rw [harg, Gamma_add_natCast_eq_ascPochhammer_eval_mul
    (ne_neg_natCast_of_re_pos (by simp : (0 : ℝ) < (1 + η * I : ℂ).re)) ℓ, norm_mul, mul_pow, hp]
  ring

end TauCeti
