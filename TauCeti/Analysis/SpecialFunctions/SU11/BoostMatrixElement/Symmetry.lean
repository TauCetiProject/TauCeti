/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Binomial

/-!
# Transposition and reflection of the degree for `𝔓^τ_{mn}(cosh t)`

For `τ ∈ ℂ`, real `n` and `m = n + k` with `k ∈ ℤ`, the matrix elements `𝔓^τ_{mn}(cosh t)` of
the boosts of `SU(1,1)` (`TauCeti.SU11.boostMatrixElement`) satisfy two symmetries, stated with
reciprocal Gamma functions so that they hold at the poles too (Vilenkin–Klimyk, §6.5.5):

* **transposition**,
  `𝔓^τ_{mn} / (Γ(τ + n + 1) Γ(τ − n + 1)) = 𝔓^τ_{nm} / (Γ(τ + m + 1) Γ(τ − m + 1))`;
* **reflection of the degree**,
  `𝔓^{−τ−1}_{mn} / (Γ(τ − m + 1) Γ(τ + m + 1)) = (−1)^k 𝔓^τ_{mn} / (Γ(τ − n + 1) Γ(τ + n + 1))`.

## Main results

* `TauCeti.SU11.boostMatrixElement_swap`: transposition of the weights.
* `TauCeti.SU11.boostMatrixElement_reflect_swap`: reflection with exchanged weights.
* `TauCeti.SU11.boostMatrixElement_reflect`: reflection `τ ↦ −τ − 1` of the degree.
* `TauCeti.SU11.conj_boostMatrixElement_of_degree_re_eq_neg_half`: on the principal line
  `Re τ = −1/2`, `conj 𝔓^τ_{n+k,n} = (−1)^k 𝔓^τ_{n,n+k}`.
* `TauCeti.SU11.boostMatrixElement_diagonal_im_eq_zero_of_degree_re_eq_neg_half`:
  on the principal line `Re τ = −1/2`, the diagonal matrix elements `𝔓^τ_{mm}` are real.

## Implementation notes

For a natural shift `k`, both sides are read off the `tanh²` form
`𝔓^τ_{n+k,n} = cosh(t/2)^{2τ} (−(τ − n))^{(k)} / k! · (−tanh(t/2))^k ₂F₁(−τ + n + k, −τ − n; k + 1;
tanh²(t/2))` (`TauCeti.SU11.boostMatrixElement_add_natCast_eq_ordinaryHypergeometric`), where the
Pochhammer factor combines with the reciprocal Gamma functions. Transposition then follows from the
symmetry of `₂F₁` in its upper parameters, after sign reversal `𝔓^τ_{n,n+k} = 𝔓^τ_{−n,−n−k}`;
reflection follows from Euler's transformation
`₂F₁(a, b; c; x) = (1 − x)^{c−a−b} ₂F₁(c − a, c − b; c; x)` for `|x| < 1` and `c ∉ −ℕ`
(here `c = k + 1`), with
`1 − tanh²(t/2) = cosh⁻²(t/2)`.
Euler's transformation is obtained from Pfaff's transformation
(`Complex.regularizedGaussHGFun_pfaff`) applied twice on a real segment, and continued to the unit
disc by the identity theorem. Negative shifts reduce to natural ones by sign reversal.

The statements and the route through the hypergeometric form follow
`SFVK/SU11/MatrixElementSpecialFunctions.lean` of B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), adapted to the Tau Ceti API.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.5.
* NIST Digital Library of Mathematical Functions, 15.8.1, <https://dlmf.nist.gov/15.8>.
-/

public section

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate Nat Real Topology

namespace TauCeti.SU11

/-! ### The `tanh²` form with reciprocal Gamma factors -/

/-- The `tanh²` form, with the Pochhammer factor absorbed into `1 / Γ(τ − n + 1)`:
`𝔓^τ_{n+k,n} / Γ(τ − n + 1) = cosh(t/2)^{2τ} tanh(t/2)^k / (k! Γ(τ − n − k + 1)) ₂F₁(…)`. -/
private theorem boostMatrixElement_mul_inv_Gamma_sub (τ : ℂ) (n t : ℝ) (k : ℕ) :
    boostMatrixElement τ (n + k) n t * (Gamma (τ - n + 1))⁻¹ =
      (Real.cosh (t / 2) : ℂ) ^ (2 * τ) * ((Real.tanh (t / 2) : ℂ) ^ k * (k ! : ℂ)⁻¹ *
        (Gamma (τ - (n + k : ℝ) + 1))⁻¹ *
          ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2)) := by
  -- `(−a)^{(k)} (−1)^k / Γ(a + 1) = 1 / Γ(a − k + 1)` with `a = τ − n`
  have hΓ := inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast (τ - n - k + 1) k
  have harg : τ - n - k + 1 + k = τ - n + 1 := by ring
  rw [harg] at hΓ
  have hshift : τ - ((n + k : ℝ) : ℂ) + 1 = τ - n - k + 1 := by push_cast; ring
  rw [hshift]
  have hpoch : (ascPochhammer ℂ k).eval (-(τ - n)) =
      (-1) ^ k * (ascPochhammer ℂ k).eval (τ - n - k + 1) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer]
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [boostMatrixElement_add_natCast_eq_ordinaryHypergeometric,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer, hpoch, hΓ, neg_pow]
  linear_combination ((Real.cosh (t / 2) : ℂ) ^ (2 * τ) * (k ! : ℂ)⁻¹ *
    (ascPochhammer ℂ k).eval (τ - n - k + 1) * (Gamma (τ - n + 1))⁻¹ *
      (Real.tanh (t / 2) : ℂ) ^ k *
        ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2)) * hsign

/-! ### Transposition -/

/-- Sign reversal expresses the transposed element at a natural shift. -/
private theorem boostMatrixElement_swap_eq_neg_shift (τ : ℂ) (n : ℝ) (k : ℕ) (t : ℝ) :
    boostMatrixElement τ n (n + k) t =
      boostMatrixElement τ (-(n + k) + k) (-(n + k)) t := by
  have h := boostMatrixElement_neg_neg τ (n + k) (-(k : ℤ)) t
  have hshift : n + (k : ℝ) + ((-(k : ℤ) : ℤ) : ℝ) = n := by simp
  have hneg : -(n + (k : ℝ)) + k = -n := by ring
  rw [hshift] at h
  rw [← h, hneg]

/-- The `₂F₁` of the `tanh²` form at weight `−(n + k)` equals the one at weight `n`, by the
symmetry of `₂F₁` in its upper parameters. -/
private theorem ordinaryHypergeometric_neg_shift_eq (τ : ℂ) (n : ℝ) (k : ℕ) (x : ℂ) :
    ₂F₁ (-(τ - ((-(n + k) : ℝ) : ℂ)) + k) (-(τ + ((-(n + k) : ℝ) : ℂ))) (k + 1 : ℂ) x =
      ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) x := by
  rw [TauCeti.ordinaryHypergeometric_symm]
  congr 1 <;> push_cast <;> ring

/-- Transposition for a natural shift `k`. -/
private theorem boostMatrixElement_swap_natCast (τ : ℂ) (n : ℝ) (k : ℕ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t * ((Gamma (τ + n + 1))⁻¹ * (Gamma (τ - n + 1))⁻¹) =
      boostMatrixElement τ n (n + k) t *
        ((Gamma (τ + (n + k : ℝ) + 1))⁻¹ * (Gamma (τ - (n + k : ℝ) + 1))⁻¹) := by
  have h₁ := boostMatrixElement_mul_inv_Gamma_sub τ n t k
  have h₂ := boostMatrixElement_mul_inv_Gamma_sub τ (-(n + k)) t k
  have hF := ordinaryHypergeometric_neg_shift_eq τ n k ((Real.tanh (t / 2) : ℂ) ^ 2)
  rw [hF] at h₂
  rw [boostMatrixElement_swap_eq_neg_shift]
  have e₁ : τ - ((-(n + k) : ℝ) : ℂ) + 1 = τ + ((n + k : ℝ) : ℂ) + 1 := by push_cast; ring
  have e₂ : τ - (((-(n + k) + k : ℝ) : ℂ)) + 1 = τ + n + 1 := by
    push_cast
    ring
  rw [e₁, e₂] at h₂
  linear_combination (Gamma (τ + n + 1))⁻¹ * h₁ - (Gamma (τ - ((n + k : ℝ) : ℂ) + 1))⁻¹ * h₂

/-- **Transposition** (Vilenkin–Klimyk, §6.5.5): for `τ ∈ ℂ`, real `n`, `m = n + k` with
`k ∈ ℤ`, and real `t`,
`𝔓^τ_{mn} / (Γ(τ + n + 1) Γ(τ − n + 1)) = 𝔓^τ_{nm} / (Γ(τ + m + 1) Γ(τ − m + 1))`, with
reciprocal Gamma functions, so that both sides vanish at the poles. -/
theorem boostMatrixElement_swap (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t * ((Gamma (τ + n + 1))⁻¹ * (Gamma (τ - n + 1))⁻¹) =
      boostMatrixElement τ n (n + k) t *
        ((Gamma (τ + (n + k : ℝ) + 1))⁻¹ * (Gamma (τ - (n + k : ℝ) + 1))⁻¹) := by
  obtain ⟨l, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa only [Int.cast_natCast] using boostMatrixElement_swap_natCast τ n l t
  · have h := boostMatrixElement_swap_natCast τ (n - l) l t
    simp only [sub_add_cancel] at h
    simp only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
    rw [ofReal_sub] at h ⊢
    linear_combination -h

/-! ### Reflection of the degree -/

/-- For `cosh(t/2)`, `cosh(t/2)^{−2τ−2} ₂F₁(τ + 1 + n + k, τ + 1 − n; k + 1; tanh²(t/2))` equals
`cosh(t/2)^{2τ} ₂F₁(−τ + n + k, −τ − n; k + 1; tanh²(t/2))`, by Euler's transformation and
`1 − tanh²(t/2) = cosh⁻²(t/2)`. -/
private theorem cosh_cpow_mul_ordinaryHypergeometric_reflect (τ : ℂ) (n t : ℝ) (k : ℕ) :
    (Real.cosh (t / 2) : ℂ) ^ (2 * (-τ - 1)) *
        ₂F₁ (-(-τ - 1 - n) + k) (-(-τ - 1 + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2) =
      (Real.cosh (t / 2) : ℂ) ^ (2 * τ) *
        ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2) := by
  have hc : ∀ j : ℕ, (k + 1 : ℂ) ≠ -j :=
    ne_neg_natCast_of_re_pos (by simp only [add_re, natCast_re, one_re]; positivity)
  have hz : ‖(Real.tanh (t / 2) : ℂ) ^ 2‖ < 1 := by
    simpa only [norm_pow, norm_real, Real.norm_eq_abs, sq_abs] using Real.tanh_sq_lt_one (t / 2)
  -- the upper parameters after Euler's transformation, up to order
  have hsymm : ₂F₁ (k + 1 - (-(-τ - 1 - n) + k)) (k + 1 - -(-τ - 1 + n)) (k + 1 : ℂ)
      ((Real.tanh (t / 2) : ℂ) ^ 2) =
      ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2) := by
    rw [TauCeti.ordinaryHypergeometric_symm]
    congr 1 <;> ring
  -- `cosh(t/2)^{−2τ−2} (1 − tanh²(t/2))^{−2τ−1} = cosh(t/2)^{2τ}`
  have hc0 : 0 < Real.cosh (t / 2) := Real.cosh_pos _
  have h1z : 1 - (Real.tanh (t / 2) : ℂ) ^ 2 = ((Real.cosh (t / 2) ^ 2)⁻¹ : ℝ) := by
    exact_mod_cast (Real.one_sub_tanh_sq (t / 2) |>.trans (one_div _))
  have hpower (w : ℂ) : (((Real.cosh (t / 2) ^ 2)⁻¹ : ℝ) : ℂ) ^ w =
      (Real.cosh (t / 2) : ℂ) ^ (-(2 * w)) := by
    rw [ofReal_inv, inv_cpow_ofReal_nonneg (sq_nonneg _), ← cpow_neg,
      ← Real.rpow_natCast, ← cpow_mul_ofReal_nonneg hc0.le]
    norm_num
  rw [ordinaryHypergeometric_euler _ _ hc hz, hsymm, ← mul_assoc, h1z, hpower,
    ← cpow_add _ _ (ofReal_ne_zero.mpr hc0.ne')]
  congr 2
  ring

/-- Unweighted reflection for a natural shift, with the weights exchanged. -/
private theorem boostMatrixElement_reflect_swap_natCast (τ : ℂ) (n : ℝ) (k : ℕ) (t : ℝ) :
    boostMatrixElement (-τ - 1) (n + k) n t =
      (-1 : ℂ) ^ k * boostMatrixElement τ n (n + k) t := by
  have hCF := cosh_cpow_mul_ordinaryHypergeometric_reflect τ n t k
  have hM : Ring.multichoose (-(τ - ((-(n + k) : ℝ) : ℂ))) k =
      (-1 : ℂ) ^ k * Ring.multichoose (-(-τ - 1 - n)) k := by
    have harg : -(τ - ((-(n + k) : ℝ) : ℂ)) = -(τ + n + k) := by push_cast; ring
    have hshift : τ + n + (k : ℂ) - k + 1 = -(-τ - 1 - n) := by ring
    rw [harg, TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
      TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
      ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer, hshift]
    ring
  have hF := ordinaryHypergeometric_neg_shift_eq τ n k ((Real.tanh (t / 2) : ℂ) ^ 2)
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [boostMatrixElement_swap_eq_neg_shift,
    boostMatrixElement_add_natCast_eq_ordinaryHypergeometric,
    boostMatrixElement_add_natCast_eq_ordinaryHypergeometric, hM, hF]
  linear_combination Ring.multichoose (-(-τ - 1 - n)) k * (-(Real.tanh (t / 2) : ℂ)) ^ k * hCF -
    (Real.cosh (t / 2) : ℂ) ^ (2 * τ) * Ring.multichoose (-(-τ - 1 - n)) k *
      (-(Real.tanh (t / 2) : ℂ)) ^ k *
        ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2) * hsign

/-- Reflection of the degree with exchanged weights, without Gamma factors. This identity holds
also at the Gamma poles. -/
theorem boostMatrixElement_reflect_swap (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement (-τ - 1) (n + k) n t =
      (-1 : ℂ) ^ k * boostMatrixElement τ n (n + k) t := by
  obtain ⟨l, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa only [Int.cast_natCast, zpow_natCast] using
      boostMatrixElement_reflect_swap_natCast τ n l t
  · have h := boostMatrixElement_reflect_swap_natCast τ (-n) l t
    have hm : -n + (l : ℝ) = -(n + ((-l : ℤ) : ℝ)) := by push_cast; ring
    have hn : -n = -(n + ((-l : ℤ) : ℝ) + (l : ℤ)) := by push_cast; ring
    rw [hm, boostMatrixElement_neg_neg] at h
    rw [hn, boostMatrixElement_neg_neg] at h
    simpa only [Int.cast_natCast, Int.cast_neg, neg_add_cancel_right, ← zpow_natCast,
      ← Int.cast_negOnePow, Int.negOnePow_neg] using h

/-- **Reflection of the degree** (Vilenkin–Klimyk, §6.5.5): for `τ ∈ ℂ`, real `n`, `m = n + k`
with `k ∈ ℤ`, and real `t`,
`𝔓^{−τ−1}_{mn} / (Γ(τ − m + 1) Γ(τ + m + 1)) = (−1)^k 𝔓^τ_{mn} / (Γ(τ − n + 1) Γ(τ + n + 1))`,
with reciprocal Gamma functions, so that both sides vanish at the poles. -/
theorem boostMatrixElement_reflect (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement (-τ - 1) (n + k) n t *
        ((Gamma (τ - (n + k : ℝ) + 1))⁻¹ * (Gamma (τ + (n + k : ℝ) + 1))⁻¹) =
      (-1 : ℂ) ^ k * boostMatrixElement τ (n + k) n t *
        ((Gamma (τ - n + 1))⁻¹ * (Gamma (τ + n + 1))⁻¹) := by
  rw [boostMatrixElement_reflect_swap]
  have h := boostMatrixElement_swap τ n k t
  linear_combination -(-1 : ℂ) ^ k * h

/-- On the principal line `Re τ = −1/2`, conjugation transposes the weights up to a sign:
`conj 𝔓^τ_{n+k,n}(cosh t) = (−1)^k 𝔓^τ_{n,n+k}(cosh t)` for real `n` and `k ∈ ℤ`, since there
`conj τ = −τ − 1`. -/
theorem conj_boostMatrixElement_of_degree_re_eq_neg_half {τ : ℂ} (hτ : τ.re = -1 / 2) (n : ℝ)
    (k : ℤ) (t : ℝ) :
    conj (boostMatrixElement τ (n + k) n t) = (-1 : ℂ) ^ k * boostMatrixElement τ n (n + k) t := by
  have hconj : conj τ = -τ - 1 := Complex.ext
    (by simp only [conj_re, sub_re, neg_re, one_re]; linarith)
    (by simp only [conj_im, sub_im, neg_im, one_im, sub_zero])
  rw [conj_boostMatrixElement, hconj, boostMatrixElement_reflect_swap]

/-- On the principal line `Re τ = −1/2`, the diagonal matrix elements `𝔓^τ_{nn}(cosh t)`
are real. -/
@[simp]
theorem boostMatrixElement_diagonal_im_eq_zero_of_degree_re_eq_neg_half {τ : ℂ}
    (hτ : τ.re = -1 / 2) (n t : ℝ) : (boostMatrixElement τ n n t).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  simpa only [Int.cast_zero, add_zero, zpow_zero, one_mul] using
    conj_boostMatrixElement_of_degree_re_eq_neg_half hτ n 0 t

end TauCeti.SU11
