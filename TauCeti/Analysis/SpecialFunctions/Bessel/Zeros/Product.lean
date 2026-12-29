/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Normalized
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zeros.Basic
import TauCeti.Analysis.Complex.CanonicalProduct.Quadratic.Divisor
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.Analysis.SpecialFunctions.Bessel.LommelIntegral
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.GrowthOrder

/-!
# The product of `J_ν` over its positive zeros

For real `ν > -1` all zeros of `J_ν` are real, and the normalized Bessel function
`𝔧_ν(z) = Γ(ν + 1) (z/2)^{-ν} J_ν(z)` is the product over the positive zeros `j_{ν,1}, j_{ν,2}, …`

`𝔧_ν(z) = ∏ₖ (1 - z² / j_{ν,k}²)`,

for all complex `z` (DLMF 10.21.15).

*Reality.* If `z` is a zero that is neither real nor imaginary, then `z² ≠ (conj z)²`, and the
orthogonality relation at the two zeros `z` and `conj z` gives `∫₀¹ t |J_ν(zt)|² dt = 0`. This is
impossible, since `J_ν` has finitely many zeros in a disc. On the imaginary axis all terms of the
series of `𝔧_ν` are positive.

*Product.* `𝔧_ν` is an even entire function of order at most one with `𝔧_ν(0) = 1`, so Hadamard's
factorization has no exponential factor. Its zeros are the points `±j_{ν,k}`, all simple, and the
factors at opposite zeros are multiplied together.

## Main results

* `Complex.im_eq_zero_of_besselJ_eq_zero`: for real `ν > -1` the zeros of `J_ν` are real.
* `TauCeti.orderLE_besselJNormalized`: `𝔧_ν` has order at most one, for every complex `ν`.
* `TauCeti.deriv_besselJNormalized_ne_zero_of_eq_zero`: the zeros of `𝔧_ν` are simple, for every
  complex `ν` that is not a negative integer.
* `TauCeti.besselJNormalized_ofReal_eq_zero_iff`: for real `ν > -1` the zeros of `𝔧_ν` are the
  points `±j_{ν,k}`.
* `TauCeti.hasProd_besselJNormalized`: `𝔧_ν(z) = ∏ₖ (1 - z² / j_{ν,k}²)` for real `ν > -1` and all
  complex `z`.
* `Real.hasProd_besselJ`: the same product for `Γ(ν + 1) J_ν(z) / (z/2)^ν`, `z ≠ 0`.

## References

* NIST *Digital Library of Mathematical Functions*, 10.21.15, <https://dlmf.nist.gov/10.21>.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §4.14,
  (4.14.4), p. 228.

The proof of the product is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Bessel/CanonicalProduct.lean`; the reality of
the zeros is `im_eq_zero_of_besselJ_eq_zero` in `DLMF/Bessel/DiniZeros.lean` there.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

/-! ### The zeros of `J_ν` are real for `ν > -1` -/

namespace Complex

/-- The normalized Bessel function is nonzero on the imaginary axis, for real `ν > -1`. -/
private theorem besselJNormalized_ofReal_mul_I_ne_zero {ν : ℝ} (hν : -1 < ν) (y : ℝ) :
    TauCeti.besselJNormalized ν (y * I) ≠ 0 := by
  have hν1 : 0 < ν + 1 := by linarith
  have h := regularizedHGFun_zero_singleton_ofReal_re_pos hν1 (sq_nonneg (y / 2))
  have hcast : -((y : ℂ) * I / 2) ^ 2 = ((y / 2) ^ 2 : ℝ) := by
    push_cast
    linear_combination -(y : ℂ) ^ 2 / 4 * I_sq
  rw [TauCeti.besselJNormalized_def, hcast, ← ofReal_one, ← ofReal_add]
  refine mul_ne_zero (Gamma_ne_zero_of_re_pos (by simpa using hν1)) fun h0 ↦ h.ne' ?_
  rw [h0, zero_re]

/-- For `z ≠ 0`, the integral `∫₀¹ t |J_ν(zt)|² dt` is positive when it converges. -/
private theorem integral_mul_norm_besselJ_sq_pos {ν z : ℂ} (hz : z ≠ 0)
    (hi : IntervalIntegrable (fun t : ℝ ↦ t * ‖besselJ ν (z * t)‖ ^ 2) volume 0 1) :
    0 < ∫ t in (0 : ℝ)..1, t * ‖besselJ ν (z * t)‖ ^ 2 := by
  -- The integrand vanishes at finitely many points of `(0, 1)` only.
  have hfin : {t : ℝ | t ∈ Ioo 0 1 ∧ besselJ ν (z * t) = 0}.Finite := by
    refine ((finite_setOf_norm_le_and_besselJ_eq_zero ν ‖z‖).preimage
      ((mul_right_injective₀ hz).comp ofReal_injective).injOn).subset fun t ht ↦ ⟨?_, ht.2⟩
    rw [Function.comp_apply, norm_mul, norm_real, Real.norm_of_nonneg ht.1.1.le]
    exact mul_le_of_le_one_right (norm_nonneg z) ht.1.2.le
  refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
    ((ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ ?_) hi).2 ⟨one_pos, ?_⟩
  · rw [uIoc_of_le zero_le_one] at ht
    exact mul_nonneg ht.1.le (sq_nonneg _)
  · have hsub : Ioo (0 : ℝ) 1 \ {t : ℝ | t ∈ Ioo 0 1 ∧ besselJ ν (z * t) = 0} ⊆
        Function.support (fun t : ℝ ↦ t * ‖besselJ ν (z * t)‖ ^ 2) ∩ Ioc 0 1 := fun t ht ↦
      ⟨mul_ne_zero ht.1.1.ne' (pow_ne_zero 2 (norm_ne_zero_iff.2 fun h ↦ ht.2 ⟨ht.1, h⟩)),
        Ioo_subset_Ioc_self ht.1⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_sdiff_null (hfin.measure_zero _), Real.volume_Ioo]
    simp

/-- For real `ν > -1` all zeros of `J_ν` are real (DLMF §10.21(i)). For `ν < -1` that is not an
integer, `J_ν` can have zeros off the real axis. -/
theorem im_eq_zero_of_besselJ_eq_zero {ν : ℝ} (hν : -1 < ν) {z : ℂ} (h : besselJ ν z = 0) :
    z.im = 0 := by
  by_contra him
  have hz0 : z ≠ 0 := fun h0 ↦ him (by rw [h0, zero_im])
  rcases eq_or_ne z.re 0 with hre | hre
  · have hzI : z = z.im * I := by simpa [hre] using (re_add_im z).symm
    refine besselJNormalized_ofReal_mul_I_ne_zero hν z.im ?_
    rw [← hzI, TauCeti.besselJNormalized_eq_mul_besselJ _ hz0, h, mul_zero]
  -- `J_ν(z t)` and `J_ν(conj z t)` are conjugate, so orthogonality at `z` and `conj z` applies.
  have hconj {t : ℝ} (ht : 0 < t) : besselJ ν (conj z * t) = conj (besselJ ν (z * t)) := by
    rw [← besselJ_ofReal_conj ν fun harg ↦ ?_, map_mul, conj_ofReal]
    have := (arg_eq_pi_iff.1 harg).2
    simp [him, ht.ne'] at this
  have hint : EqOn (fun t : ℝ ↦ (t : ℂ) * besselJ ν (z * t) * besselJ ν (conj z * t))
      (fun t : ℝ ↦ ((t * ‖besselJ ν (z * t)‖ ^ 2 : ℝ) : ℂ)) (uIoc 0 1) := fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    simp only [hconj ht.1, mul_assoc, mul_conj, normSq_eq_norm_sq, ofReal_mul]
  have hsq : z ^ 2 ≠ conj z ^ 2 := by
    rw [Ne, sq_eq_sq_iff_eq_or_eq_neg, not_or]
    refine ⟨fun h' ↦ him (conj_eq_iff_im.1 h'.symm), fun h' ↦ hre ?_⟩
    have := congrArg re h'
    simp only [neg_re, conj_re] at this
    linarith
  have hi := (intervalIntegrable_mul_besselJ_mul_besselJ (ν := ν)
    (Or.inl (by simpa using hν)) z (conj z) 1).congr hint
  have h0 := integral_mul_besselJ_mul_besselJ_eq_zero (x := 1) hsq (by simpa using h)
    (by simpa [h] using hconj one_pos)
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦
      hint (Ioo_subset_Ioc_self.trans Ioc_subset_uIoc ht), intervalIntegral.integral_ofReal,
    ofReal_eq_zero] at h0
  exact (integral_mul_norm_besselJ_sq_pos hz0
    ⟨by simpa only [RCLike.re_to_complex, ofReal_re] using hi.1.re,
      by simpa only [RCLike.re_to_complex, ofReal_re] using hi.2.re⟩).ne' h0

end Complex

namespace TauCeti

/-! ### Order and zeros of the normalized Bessel function -/

/-- The normalized Bessel function `𝔧_ν` has order at most one, for every complex `ν`. -/
theorem orderLE_besselJNormalized (ν : ℂ) : OrderLE (besselJNormalized ν) 1 := by
  have h := (((orderLE_regularizedHGFun_zero_singleton (ν + 1)).comp_mul_add (-4⁻¹) 0).comp_pow
    2).const_mul (Gamma (ν + 1))
  convert h using 1
  · funext z
    rw [besselJNormalized_def]
    ring_nf
  · norm_num

/-- The zeros of `𝔧_ν` are simple, for every complex `ν` that is not a negative integer. -/
theorem deriv_besselJNormalized_ne_zero_of_eq_zero {ν z : ℂ} (hν : Gamma (ν + 1) ≠ 0)
    (h : besselJNormalized ν z = 0) : deriv (besselJNormalized ν) z ≠ 0 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact one_ne_zero ((besselJNormalized_zero_right hν).symm.trans h)
  have hν1 : ν + 1 ≠ 0 := fun h0 ↦ hν (by rw [h0, Gamma_zero])
  have hν2 : Gamma (ν + 1 + 1) ≠ 0 := by
    rw [Gamma_add_one _ hν1]
    exact mul_ne_zero hν1 hν
  have hJ := besselJ_add_one_ne_zero_of_eq_zero hz ((besselJNormalized_eq_zero_iff hν hz).1 h)
  rw [deriv_besselJNormalized]
  exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero hz (mul_ne_zero two_ne_zero hν1)))
    ((besselJNormalized_eq_zero_iff hν2 hz).not.2 hJ)

private theorem Gamma_ofReal_add_one_ne_zero {ν : ℝ} (hν : -1 < ν) : Gamma ((ν : ℂ) + 1) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simpa using neg_lt_iff_pos_add.1 hν)

/-- For real `ν > -1` the zeros of `𝔧_ν` are the points `±j_{ν,k}`, `k ≥ 1`. -/
theorem besselJNormalized_ofReal_eq_zero_iff {ν : ℝ} (hν : -1 < ν) {z : ℂ} :
    besselJNormalized ν z = 0 ↔ ∃ k : ℕ, (Real.besselJZero ν (k + 1) : ℂ) ^ 2 = z ^ 2 := by
  have hΓ := Gamma_ofReal_add_one_ne_zero hν
  -- For real `x > 0` the zeros of `𝔧_ν` are those of the real function `J_ν`.
  have hreal {x : ℝ} (hx : 0 < x) : besselJNormalized ν x = 0 ↔ Real.besselJ ν x = 0 := by
    rw [besselJNormalized_eq_zero_iff hΓ (ofReal_ne_zero.2 hx.ne'),
      Real.besselJ_eq_zero_iff ν hx.le]
  constructor
  · intro h
    have hz : z ≠ 0 := by
      rintro rfl
      exact one_ne_zero ((besselJNormalized_zero_right hΓ).symm.trans h)
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, conj_eq_iff_re.1 (conj_eq_iff_im.2
      (im_eq_zero_of_besselJ_eq_zero hν ((besselJNormalized_eq_zero_iff hΓ hz).1 h)))⟩
    have hx : 0 < |x| := abs_pos.2 (ofReal_ne_zero.1 hz)
    have habs : besselJNormalized ν (|x| : ℝ) = 0 := by
      rcases abs_choice x with hx' | hx' <;> simp [hx', h]
    obtain ⟨m, hm, hxm⟩ := Real.exists_eq_besselJZero hx ((hreal hx).1 habs)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact ⟨k, by rw [← hxm, ← ofReal_pow, sq_abs, ofReal_pow]⟩
  · rintro ⟨k, hk⟩
    have h0 := (hreal (Real.besselJZero_pos ν (k + 1))).2 (Real.besselJ_besselJZero ν (k + 1))
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with hk | hk
    · rwa [← hk]
    · rwa [hk, besselJNormalized_neg] at h0

/-! ### The product -/

/-- **The infinite product of the normalized Bessel function**: for real `ν > -1` and all complex
`z`, `𝔧_ν(z) = ∏ₖ (1 - z² / j_{ν,k}²)`, the product over the positive zeros of `J_ν`. -/
theorem hasProd_besselJNormalized {ν : ℝ} (hν : -1 < ν) (z : ℂ) :
    HasProd (fun k : ℕ ↦ 1 - z ^ 2 / (Real.besselJZero ν (k + 1) : ℂ) ^ 2)
      (besselJNormalized ν z) := by
  have hΓ := Gamma_ofReal_add_one_ne_zero hν
  have h1 := besselJNormalized_zero_right hΓ
  have hf := differentiable_besselJNormalized (ν : ℂ)
  have hford := orderLE_besselJNormalized (ν : ℂ)
  have hfa : AnalyticOnNhd ℂ (besselJNormalized ν) univ := fun w _ ↦ hf.analyticAt w
  have heven : (besselJNormalized ν).Even := besselJNormalized_neg ν
  have h0 : besselJNormalized ν 0 ≠ 0 := h1.symm ▸ one_ne_zero
  have hprod := hasProd_divisorProductOne_of_neg_eq (hfa.divisor_neg_eq_of_even heven)
    (hford.summable_divisor_toNat_mul_norm_inv_sq hf one_lt_two)
    (a := fun k : ℕ ↦ (Real.besselJZero ν (k + 1) : ℂ)) (fun k l h ↦ ?_)
    (fun ρ hρ _ ↦ (besselJNormalized_ofReal_eq_zero_iff hν).1 ?_) z
  · rw [hford.eq_mul_divisorProductOne_of_even hf h0 heven, h1, one_mul]
    refine hprod.congr_fun fun k ↦ ?_
    -- The zeros are simple, so every factor has multiplicity one.
    have hzero := (besselJNormalized_ofReal_eq_zero_iff hν).2 ⟨k, rfl⟩
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hfa.meromorphicOn (hfa _ (mem_univ _))
      (mem_univ _), analyticOrderNatAt,
      (hfa _ (mem_univ _)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero
        (deriv_besselJNormalized_ne_zero_of_eq_zero hΓ hzero)]
    simp
  · have h' : Real.besselJZero ν (k + 1) ^ 2 = Real.besselJZero ν (l + 1) ^ 2 := by
      dsimp only at h
      exact_mod_cast h
    exact (Real.strictMono_besselJZero_add_one ν).injective ((sq_eq_sq₀
      (Real.besselJZero_pos ν _).le (Real.besselJZero_pos ν _).le).1 h')
  · by_contra hne
    exact hρ ((hf.analyticAt ρ).divisor_apply_eq_zero hne)

end TauCeti

namespace Real

/-- **The infinite product of `J_ν`** (DLMF 10.21.15): for real `ν > -1` and complex `z ≠ 0`,
`Γ(ν + 1) J_ν(z) / (z/2)^ν = ∏ₖ (1 - z² / j_{ν,k}²)`, with the principal power. -/
theorem hasProd_besselJ {ν : ℝ} (hν : -1 < ν) {z : ℂ} (hz : z ≠ 0) :
    HasProd (fun k : ℕ ↦ 1 - z ^ 2 / (besselJZero ν (k + 1) : ℂ) ^ 2)
      (Complex.Gamma (ν + 1) * Complex.besselJ ν z / (z / 2) ^ (ν : ℂ)) := by
  rw [← TauCeti.cpow_mul_besselJNormalized,
    mul_div_cancel_left₀ _ (by simp [cpow_eq_zero_iff, hz])]
  exact TauCeti.hasProd_besselJNormalized hν z

end Real
