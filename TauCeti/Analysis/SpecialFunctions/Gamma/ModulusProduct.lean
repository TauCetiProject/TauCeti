/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Basic.Complex.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The modulus of `Γ` on vertical lines

This file proves the infinite product for `Γ(x)² / |Γ(x + iy)|²` (DLMF 5.8.3), the resulting
monotonicity of `|Γ(x + iy)| / Γ(x)` in `x > 0`, and the values of `|Γ|²` on the lines
`Re z = 0` and `Re z = 1` (DLMF 5.4.3).

## Main results

* `TauCeti.GammaSeq_one_add_mul_I_eq_norm_mul_exp`: the polar form of Euler’s sequence at `1 + iη`.
* `TauCeti.norm_GammaSeq_div_GammaSeq_add_mul_I_sq`: the partial products of DLMF 5.8.3 as
  `|GammaSeq x n / GammaSeq (x + iy) n|²`.
* `TauCeti.hasProd_Gamma_norm_quotient`: for real `x ∉ {0, −1, −2, …}` and real `y`,
  `∏_{k ≥ 0} (1 + y²/(x + k)²) = Γ(x)² / |Γ(x + iy)|²` (DLMF 5.8.3).
* `TauCeti.norm_Gamma_add_mul_I_le`: `|Γ(x + iy)| ≤ Γ(x)/Γ(x′) · |Γ(x′ + iy)|` for
  `0 < x ≤ x′`.
* `Real.norm_Gamma_mul_I_sq`: `|Γ(iy)|² = π / (y sinh(πy))` (DLMF 5.4.3).
* `TauCeti.norm_Gamma_one_add_mul_I_sq`: `|Γ(1 + iy)|² = πy / sinh(πy)` for `y ≠ 0`.
* `TauCeti.norm_Gamma_natCast_add_one_add_mul_I_sq`: the product formula for `|Γ(ℓ + 1 + iy)|²`.

## Implementation notes

The partial products of 5.8.3 are exactly `|GammaSeq x n / GammaSeq (x + iy) n|²`, so the
product follows from Euler's limit `Complex.GammaSeq_tendsto_Gamma`. The values on vertical
lines come from the reflection formula `Complex.Gamma_mul_Gamma_one_sub` and
`Γ(conj z) = conj Γ(z)`.

The proofs of DLMF 5.8.3 and 5.4.3 are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Gamma/Products.lean` and
`DLMF/Gamma/SpecialValues.lean`. The product for `|Γ(ℓ + 1 + iy)|²` is adapted from
`DLMF/Coulomb/Basic/Properties.lean` (`norm_Gamma_nat_add_one_add_I_mul_sq`) in the same project.
The Euler-sequence polar form is adapted from `DLMF/Coulomb/RhoEtaEquation.lean`
(`GammaSeq_one_add_I_mul_eq_polar`) there.
-/

public section

open Filter Finset

open scoped Topology Real Nat ComplexConjugate

noncomputable section

namespace TauCeti

open Complex

/-- The polar form of Euler's sequence at `1 + iη`: `GammaSeq (1 + iη) n` has the phase
`η log n − ∑_{j ≤ n} arctan(η/(j + 1))` (at `n = 0` the sequence vanishes). -/
theorem GammaSeq_one_add_mul_I_eq_norm_mul_exp (η : ℝ) (n : ℕ) :
    GammaSeq (1 + η * I) n = ‖GammaSeq (1 + η * I) n‖ * exp ((η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1)) : ℝ) * I) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : (1 + η * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    simp [GammaSeq, zero_cpow h0]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hpow : (n : ℂ) ^ (1 + η * I) = n * exp ((η * Real.log n : ℝ) * I) := by
    rw [cpow_add _ _ hn0, cpow_one]
    rw [cpow_def_of_ne_zero hn0, ← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have hP : (∏ j ∈ Finset.range (n + 1), (‖(j : ℂ) + 1 + η * I‖ : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ =>
      ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => by
        simpa [h] using re_natCast_add_one_add_mul_I_pos j η)
  set r : ℝ := n * n ! / ∏ j ∈ Finset.range (n + 1), ‖(j : ℂ) + 1 + η * I‖ with hr
  have hG : GammaSeq (1 + η * I) n = r * exp ((η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1)) : ℝ) * I) := by
    have hfac (j : ℕ) : (1 + η * I + j : ℂ) =
        (‖(j : ℂ) + 1 + η * I‖ : ℂ) *
          exp ((Real.arctan (η / ((j : ℝ) + 1)) : ℂ) * I) := by
      -- Euler's product orders each factor as `1 + iη + j`; align it with `j + 1 + iη`.
      simpa only [add_comm, add_left_comm, add_assoc] using
        (norm_mul_exp_arctan_natCast_add_one_add_mul_I j η).symm
    rw [GammaSeq, hpow, Finset.prod_congr rfl fun j _ => hfac j]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    simp only [ofReal_sub, sub_mul, ofReal_sum, Finset.sum_mul, exp_sub]
    rw [hr]
    push_cast
    field_simp
  rw [hG, norm_mul, norm_exp_ofReal_mul_I]
  simp [Real.norm_of_nonneg (by positivity : 0 ≤ r)]

/-- The partial products of DLMF 5.8.3 are the squared moduli of quotients of Gauss sequences:
`|GammaSeq x n / GammaSeq (x + iy) n|² = ∏_{k ≤ n} (1 + y²/(x + k)²)` for `n > 0`. -/
theorem norm_GammaSeq_div_GammaSeq_add_mul_I_sq {x : ℝ} (hx : ∀ n : ℕ, x ≠ -(n : ℝ)) (y : ℝ)
    {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq x n / GammaSeq (x + y * I) n‖ ^ 2 =
      ∏ k ∈ range (n + 1), (1 + y ^ 2 / (x + k) ^ 2) := by
  have hxk : ∀ k : ℕ, (x + k : ℝ) ≠ 0 := fun k h => hx k (eq_neg_of_add_eq_zero_left h)
  have hA : (0 : ℝ) < (n : ℝ) ^ x * n.factorial := by positivity
  have hre : ((x : ℂ) + y * I).re = x := by simp
  simp only [GammaSeq, norm_div, norm_mul, norm_natCast_cpow_of_pos hn, hre, ofReal_re,
    norm_natCast]
  rw [div_div_div_cancel_left₀ _ _ hA.ne', norm_prod, norm_prod, div_pow, ← prod_pow,
    ← prod_pow, ← prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  have h1 : ‖(x : ℂ) + y * I + j‖ ^ 2 = (x + j) ^ 2 + y ^ 2 := by
    rw [add_right_comm, ← ofReal_natCast, ← ofReal_add, Complex.sq_norm, normSq_add_mul_I]
  have h2 : ‖(x : ℂ) + j‖ ^ 2 = (x + j) ^ 2 := by
    rw [← ofReal_natCast, ← ofReal_add, norm_real, Real.norm_eq_abs, sq_abs]
  rw [h1, h2]
  have := hxk j
  field_simp

/-- **DLMF 5.8.3.** For real `x` that is not a nonpositive integer and real `y`, the product
`∏_{k ≥ 0} (1 + y²/(x + k)²)` converges to `Γ(x)² / |Γ(x + iy)|²`. -/
theorem hasProd_Gamma_norm_quotient {x : ℝ} (hx : ∀ n : ℕ, x ≠ -(n : ℝ)) (y : ℝ) :
    HasProd (fun k : ℕ => 1 + y ^ 2 / (x + k) ^ 2)
      (Real.Gamma x ^ 2 / ‖Gamma ((x : ℂ) + y * I)‖ ^ 2) := by
  -- `∑ y²/(x + k)²` converges by the shifted `p`-series test with `p = 2`.
  have hsum : Summable fun k : ℕ => y ^ 2 / (x + k) ^ 2 :=
    (((Real.summable_one_div_nat_add_rpow x 2).2 one_lt_two).mul_left (y ^ 2)).congr fun k => by
      rw [Real.rpow_two, sq_abs, add_comm, mul_one_div]
  have hmul := Real.multipliable_one_add_of_summable hsum
  -- Both sides are limits of the same Gauss sequences.
  have hlim : Tendsto (fun n : ℕ => ‖GammaSeq x n / GammaSeq (x + y * I) n‖ ^ 2)
      atTop (𝓝 (‖Gamma x / Gamma (x + y * I)‖ ^ 2)) :=
    (((GammaSeq_tendsto_Gamma _).div (GammaSeq_tendsto_Gamma _)
      (Gamma_ne_zero fun k h => hx k (by simpa using congrArg re h))).norm).pow 2
  have hval : ‖Gamma x / Gamma (x + y * I)‖ ^ 2 =
      Real.Gamma x ^ 2 / ‖Gamma ((x : ℂ) + y * I)‖ ^ 2 := by
    rw [Gamma_ofReal, norm_div, norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  rw [← hval, hmul.hasProd_iff_tendsto_nat]
  exact (tendsto_add_atTop_iff_nat 1).mp (hlim.congr' ((eventually_gt_atTop 0).mono
    fun n hn => norm_GammaSeq_div_GammaSeq_add_mul_I_sq hx y hn))

/-- The modulus of `Γ` on a horizontal line, compared at two real parts: for `0 < x ≤ x′`,
`|Γ(x + iy)| ≤ Γ(x)/Γ(x′) · |Γ(x′ + iy)|`. This is the termwise comparison of the products in
DLMF 5.8.3. -/
theorem norm_Gamma_add_mul_I_le {x x' : ℝ} (hx : 0 < x) (hxx' : x ≤ x') (y : ℝ) :
    ‖Gamma ((x : ℂ) + y * I)‖ ≤ Real.Gamma x / Real.Gamma x' * ‖Gamma ((x' : ℂ) + y * I)‖ := by
  have hx' : 0 < x' := hx.trans_le hxx'
  have hnot : ∀ {u : ℝ}, 0 < u → ∀ n : ℕ, u ≠ -(n : ℝ) := fun hu =>
    Real.ne_neg_natCast_of_neg_one_lt_of_ne_zero (neg_one_lt_zero.trans hu) hu.ne'
  have hne : ∀ {u : ℝ}, 0 < u → Gamma ((u : ℂ) + y * I) ≠ 0 := fun hu =>
    Gamma_ne_zero_of_re_pos (by simpa using hu)
  have hG' := Real.Gamma_pos_of_pos hx'
  have hN := norm_pos_iff.mpr (hne hx)
  have hN' := norm_pos_iff.mpr (hne hx')
  -- the termwise comparison of the two products
  have hle : Real.Gamma x' ^ 2 / ‖Gamma ((x' : ℂ) + y * I)‖ ^ 2 ≤
      Real.Gamma x ^ 2 / ‖Gamma ((x : ℂ) + y * I)‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto' (hasProd_Gamma_norm_quotient (hnot hx') y)
      (hasProd_Gamma_norm_quotient (hnot hx) y) fun s => ?_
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

/-- The Gamma recurrence along the vertical lines through positive natural numbers. -/
theorem Gamma_natCast_succ_add_one_add_mul_I (ℓ : ℕ) (η : ℝ) :
    Gamma (((ℓ + 1 : ℕ) : ℂ) + 1 + η * I) =
      ((ℓ : ℂ) + 1 + η * I) * Gamma ((ℓ : ℂ) + 1 + η * I) := by
  -- Align the cast successor with the argument of the Gamma recurrence.
  rw [show ((ℓ + 1 : ℕ) : ℂ) + 1 + η * I = ((ℓ : ℂ) + 1 + η * I) + 1 by push_cast; ring]
  exact Gamma_add_one _ (fun h => by simpa [h] using re_natCast_add_one_add_mul_I_pos ℓ η)

/-- `|Γ(ℓ + 1 + iη)|² = |Γ(1 + iη)|² ∏_{k=1}^{ℓ} (η² + k²)`. -/
theorem norm_Gamma_natCast_add_one_add_mul_I_sq (ℓ : ℕ) (η : ℝ) :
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
      simpa [add_comm, add_left_comm, add_assoc] using
        norm_natCast_add_one_add_mul_I_sq n η
  have hz (k : ℕ) : (1 + η * I : ℂ) ≠ -(k : ℂ) := by
    intro h
    have : (1 : ℝ) = -(k : ℝ) := by simpa using congrArg re h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hG := (div_eq_iff (Gamma_ne_zero hz)).mp
    (Gamma_add_nat_div_Gamma_eq (n := ℓ) (1 + η * I) hz)
  -- Put the Gamma argument in the order used by the vertical-line API.
  have harg : (ℓ : ℂ) + 1 + η * I = 1 + η * I + ℓ := by ring
  rw [harg, hG, norm_mul, mul_pow, hp]
  ring

end TauCeti
