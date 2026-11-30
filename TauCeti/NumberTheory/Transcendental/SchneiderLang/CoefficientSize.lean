/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.House
public import TauCeti.NumberTheory.Transcendental.SchneiderLang.Auxiliary
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.NumberTheory.Height.House
import TauCeti.NumberTheory.NumberField.House
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Arithmetic of the Taylor coefficients of the Schneider–Lang auxiliary family

Let `x i` be the generators of the frequencies of the Schneider–Lang auxiliary family and let
`y j` be points of `ℂⁿ`. Suppose that the coordinates of the `x i`, the first `d₀` coordinates of
the `y j` and the numbers `exp (x i · y j)` are the images, under an embedding `ι₀ : K →+* ℂ` of a
number field, of elements whose multiples by a natural number `δ` are algebraic integers of house
at most `G`. For an auxiliary function `F` with integer coefficients of absolute value at most
`exp N`, a point `s · y = ∑ j, s j • y j` with `s j ≤ S₁` and an order `σ` of total degree `M`,
the number `σ! · mvTaylorCoeff F (s · y) σ` is then the image of some `θ ∈ K` for which
`δ ^ a (M) * θ` is an algebraic integer of house at most `H (M)`. Liouville's inequality bounds a
nonzero coefficient from below: `1 ≤ Λ (M) * ‖mvTaylorCoeff F (s · y) σ‖`.

## Main definitions

* `TauCeti.SchneiderLang.auxiliaryDenomExponent`: the exponent `a (M) = d₀ T + M + d₁ n T S₁`.
* `TauCeti.SchneiderLang.auxiliaryHouseBound`: the bound `H (M)` for the house.
* `TauCeti.SchneiderLang.auxiliaryLiouvilleBound`: the factor
  `Λ (M) = M ^ M δ ^ a (M) H (M) ^ (D - 1)` of Liouville's inequality, where `D = [K : ℚ]`.

## Main results

* `TauCeti.SchneiderLang.exists_map_eq_factorial_mul_mvTaylorCoeff_auxiliaryFunction`: the Taylor
  coefficients at `s · y` are algebraic, of size `(a (M), H (M))`.
* `TauCeti.SchneiderLang.one_le_auxiliaryLiouvilleBound_mul_norm_mvTaylorCoeff`: Liouville's
  inequality for these coefficients.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren 326,
  Springer, 2000, §4.6, step 2, with Lemma 4.9 and inequality (4.14).
* M. Karatarakis, `mkaratarakis/mathlib4`, branch `baker`, commit `1d51891b5b`,
  `Mathlib/NumberTheory/Transcendental/Baker/Criterion.lean` (Apache 2.0), for the value `thetaK`
  of the coefficients in the number field and its size.
-/

public section

open Finset NumberField
open scoped Nat

namespace TauCeti.SchneiderLang

variable {n d₀ d₁ T S₁ : ℕ}

/-! ### The exponent of the denominator and the bound for the house -/

/-- The exponent `a (M) = d₀ T + M + d₁ n T S₁` of the common denominator that clears the
denominators of the Taylor coefficients of total degree `M`, at the points `s · y` with
`s j ≤ S₁`, of an auxiliary function with cutoff `T`. -/
def auxiliaryDenomExponent (n d₀ d₁ T S₁ M : ℕ) : ℕ :=
  d₀ * T + M + d₁ * n * T * S₁

theorem auxiliaryDenomExponent_def (n d₀ d₁ T S₁ M : ℕ) :
    auxiliaryDenomExponent n d₀ d₁ T S₁ M = d₀ * T + M + d₁ * n * T * S₁ := (rfl)

@[simp]
theorem auxiliaryDenomExponent_zero (n d₀ d₁ T S₁ : ℕ) :
    auxiliaryDenomExponent n d₀ d₁ T S₁ 0 = d₀ * T + d₁ * n * T * S₁ := (rfl)

/-- One more derivative costs one more power of the denominator. -/
theorem auxiliaryDenomExponent_succ (n d₀ d₁ T S₁ M : ℕ) :
    auxiliaryDenomExponent n d₀ d₁ T S₁ (M + 1) = auxiliaryDenomExponent n d₀ d₁ T S₁ M + 1 := by
  simp only [auxiliaryDenomExponent_def]
  ring

theorem auxiliaryDenomExponent_mono (n d₀ d₁ T S₁ : ℕ) :
    Monotone (auxiliaryDenomExponent n d₀ d₁ T S₁) := fun M M' hM ↦ by
  simp only [auxiliaryDenomExponent_def]
  gcongr

/-- The bound `H (M)` for the house of `δ ^ a (M)` times the Taylor coefficients of total degree
`M`, at the points `s · y` with `s j ≤ S₁`, of an auxiliary function with cutoff `T` and integer
coefficients of absolute value at most `exp N`; the data have denominator `δ` and houses at most
`G`. -/
noncomputable def auxiliaryHouseBound (n d₀ d₁ T S₁ δ : ℕ) (G N : ℝ) (M : ℕ) : ℝ :=
  ((T : ℝ) + 1) ^ (d₀ + d₁) * (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ M * Real.exp N *
    ((δ : ℝ) ^ 2 * M + n * S₁ * G + 1) ^ (d₀ * T) * (d₁ * T * G + 1) ^ M *
      G ^ (d₁ * n * T * S₁)

theorem auxiliaryHouseBound_def (n d₀ d₁ T S₁ δ : ℕ) (G N : ℝ) (M : ℕ) :
    auxiliaryHouseBound n d₀ d₁ T S₁ δ G N M =
      ((T : ℝ) + 1) ^ (d₀ + d₁) * (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ M * Real.exp N *
        ((δ : ℝ) ^ 2 * M + n * S₁ * G + 1) ^ (d₀ * T) * (d₁ * T * G + 1) ^ M *
          G ^ (d₁ * n * T * S₁) := (rfl)

/-- For nonnegative `G` the bound `H (M)` is nonnegative. -/
theorem auxiliaryHouseBound_nonneg (n d₀ d₁ T S₁ δ : ℕ) {G : ℝ} (hG : 0 ≤ G) (N : ℝ) (M : ℕ) :
    0 ≤ auxiliaryHouseBound n d₀ d₁ T S₁ δ G N M := by
  rw [auxiliaryHouseBound_def]
  positivity

/-- For a positive denominator and nonnegative `G` the bound `H (M)` is nondecreasing in `M`. -/
theorem auxiliaryHouseBound_mono (n d₀ d₁ T S₁ : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) {G : ℝ} (hG : 0 ≤ G)
    (N : ℝ) : Monotone (auxiliaryHouseBound n d₀ d₁ T S₁ δ G N) := fun M M' hM ↦ by
  have hδ' : (1 : ℝ) ≤ δ := mod_cast hδ
  have ha := auxiliaryDenomExponent_mono n d₀ d₁ T S₁ hM
  have hW : (1 : ℝ) ≤ d₁ * T * G + 1 := le_add_of_nonneg_left (by positivity)
  simp only [auxiliaryHouseBound_def]
  gcongr

/-- For a positive denominator, `G ≥ 1` and `N ≥ 0` the bound `H (M)` is at least `1`. -/
theorem one_le_auxiliaryHouseBound (n d₀ d₁ T S₁ : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) {G N : ℝ}
    (hG : 1 ≤ G) (hN : 0 ≤ N) (M : ℕ) : 1 ≤ auxiliaryHouseBound n d₀ d₁ T S₁ δ G N M := by
  have hδ' : (1 : ℝ) ≤ δ := mod_cast hδ
  have : 0 ≤ G := zero_le_one.trans hG
  have h₁ : (1 : ℝ) ≤ ((T : ℝ) + 1) ^ (d₀ + d₁) :=
    one_le_pow₀ (le_add_of_nonneg_left T.cast_nonneg)
  have h₂ : (1 : ℝ) ≤ ((δ : ℝ) ^ 2 * M + n * S₁ * G + 1) ^ (d₀ * T) :=
    one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have h₃ : (1 : ℝ) ≤ (d₁ * T * G + 1) ^ M := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  rw [auxiliaryHouseBound_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hδ')) (Real.one_le_exp hN)) h₂) h₃)
    (one_le_pow₀ hG)

/-- The factor `Λ (M) = M ^ M δ ^ a (M) H (M) ^ (D - 1)` of Liouville's inequality for the Taylor
coefficients of total degree `M` over a number field of degree `D`. The power `M ^ M` bounds
`σ!`, and `0 ^ 0 = 1`. -/
noncomputable def auxiliaryLiouvilleBound (n d₀ d₁ T S₁ δ : ℕ) (G N : ℝ) (D M : ℕ) : ℝ :=
  (M : ℝ) ^ M * (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ M *
    auxiliaryHouseBound n d₀ d₁ T S₁ δ G N M ^ (D - 1)

theorem auxiliaryLiouvilleBound_def (n d₀ d₁ T S₁ δ : ℕ) (G N : ℝ) (D M : ℕ) :
    auxiliaryLiouvilleBound n d₀ d₁ T S₁ δ G N D M =
      (M : ℝ) ^ M * (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ M *
        auxiliaryHouseBound n d₀ d₁ T S₁ δ G N M ^ (D - 1) := (rfl)

/-- For a positive denominator and nonnegative `G` the factor `Λ (M)` is nondecreasing in `M`. -/
theorem auxiliaryLiouvilleBound_mono (n d₀ d₁ T S₁ : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) {G : ℝ}
    (hG : 0 ≤ G) (N : ℝ) (D : ℕ) :
    Monotone (auxiliaryLiouvilleBound n d₀ d₁ T S₁ δ G N D) := fun M M' hM ↦ by
  have hδ' : (1 : ℝ) ≤ δ := mod_cast hδ
  have ha := auxiliaryDenomExponent_mono n d₀ d₁ T S₁ hM
  have hH := auxiliaryHouseBound_mono n d₀ d₁ T S₁ hδ hG N hM
  have hH₀ := auxiliaryHouseBound_nonneg n d₀ d₁ T S₁ δ hG N M
  have hpow : (M : ℝ) ^ M ≤ (M' : ℝ) ^ M' := mod_cast Nat.pow_self_mono hM
  simp only [auxiliaryLiouvilleBound_def]
  exact mul_le_mul (mul_le_mul hpow (pow_le_pow_right₀ hδ' ha) (by positivity) (by positivity))
    (pow_le_pow_left₀ hH₀ hH _) (pow_nonneg hH₀ _) (by positivity)

/-- For a positive denominator, `G ≥ 1` and `N ≥ 0` the factor `Λ (M)` is at least `1`. -/
theorem one_le_auxiliaryLiouvilleBound (n d₀ d₁ T S₁ : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) {G N : ℝ}
    (hG : 1 ≤ G) (hN : 0 ≤ N) (D M : ℕ) :
    1 ≤ auxiliaryLiouvilleBound n d₀ d₁ T S₁ δ G N D M := by
  have hδ' : (1 : ℝ) ≤ δ := mod_cast hδ
  have hpow : (1 : ℝ) ≤ (M : ℝ) ^ M := mod_cast Nat.pow_self_pos
  rw [auxiliaryLiouvilleBound_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpow (one_le_pow₀ hδ'))
    (one_le_pow₀ (one_le_auxiliaryHouseBound n d₀ d₁ T S₁ hδ hG hN M))

/-! ### The Taylor coefficients at `s · y`, computed in a field -/

/-- At the point `s · y` the exponential of an auxiliary frequency is a product of powers of the
numbers `exp (x i · y j)`. -/
private theorem cexp_sum_auxiliaryFrequency_mul (x : Fin d₁ → Fin n → ℂ) (y : Fin n → Fin n → ℂ)
    (t : Fin d₁ → Fin (T + 1)) (s : Fin n → ℕ) :
    Complex.exp (∑ v, auxiliaryFrequency x t v * (∑ j, s j • y j) v) =
      ∏ i, ∏ j, Complex.exp (∑ v, x i v * y j v) ^ ((t i : ℕ) * s j) := by
  simp only [← Complex.exp_natCast_mul, ← Complex.exp_sum]
  congr 1
  simp only [auxiliaryFrequency_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply, Nat.cast_mul, sum_mul, mul_sum]
  refine (sum_comm.trans (sum_congr rfl fun j _ ↦ sum_comm)).trans (sum_comm.trans ?_)
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun v _ ↦ by ring

/-- Multiplying a Taylor coefficient of a one-variable exponential monomial by `σ!` removes its
denominators. -/
private theorem factorial_mul_sum_choose_mul_pow (τ σ : ℕ) (ξ w : ℂ) :
    (σ ! : ℂ) * ∑ k ∈ range (σ + 1), (τ.choose k : ℂ) * ξ ^ (τ - k) * (w ^ (σ - k) / (σ - k)!) =
      ∑ k ∈ range (σ + 1), ((τ.choose k * σ.descFactorial k : ℕ) : ℂ) * ξ ^ (τ - k) *
        w ^ (σ - k) := by
  rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hfac : (σ ! : ℂ) = ((σ - k)! : ℂ) * σ.descFactorial k := mod_cast
    (Nat.factorial_mul_descFactorial (Nat.lt_succ_iff.1 (mem_range.1 hk))).symm
  have hne : ((σ - k)! : ℂ) ≠ 0 := mod_cast (Nat.factorial_pos _).ne'
  rw [hfac]
  push_cast
  field_simp

variable {K : Type*} [Field K]

/-- The number `σ! · mvTaylorCoeff F (s · y) σ` computed in a field `K`, for the auxiliary function
`F` with integer coefficients `p`: the `X i v` stand for the coordinates of the generators of the
frequencies, the `E i j` for the numbers `exp (x i · y j)`, and `P v` for the coordinates of the
point `s · y`. -/
private noncomputable def coeffValue (h : d₀ ≤ n) (X E : Fin d₁ → Fin n → K) (P : Fin n → K)
    (p : AuxiliaryIndex d₀ d₁ T → ℤ) (s σ : Fin n → ℕ) : K :=
  ∑ a, (p a : K) * ((∏ i, ∏ j, E i j ^ ((a.2 i : ℕ) * s j)) *
    ∏ v, ∑ k ∈ range (σ v + 1),
      (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : K) *
        P v ^ (auxiliaryExponent h a.1 v - k) * (∑ i, ((a.2 i : ℕ) : K) * X i v) ^ (σ v - k))

/-- Under a ring homomorphism to `ℂ` that sends the data to the coordinates of the `x i`, to the
numbers `exp (x i · y j)` and to the first `d₀` coordinates of `s · y`, the value `coeffValue` is
sent to `σ!` times the Taylor coefficient of order `σ` at `s · y`. -/
private theorem map_coeffValue (ι₀ : K →+* ℂ) (h : d₀ ≤ n) {x : Fin d₁ → Fin n → ℂ}
    {y : Fin n → Fin n → ℂ} {X E : Fin d₁ → Fin n → K} {P : Fin n → K} {s : Fin n → ℕ}
    (hX : ∀ i v, ι₀ (X i v) = x i v)
    (hE : ∀ i j, ι₀ (E i j) = Complex.exp (∑ v, x i v * y j v))
    (hP : ∀ v : Fin n, (v : ℕ) < d₀ → ι₀ (P v) = (∑ j, s j • y j) v)
    (p : AuxiliaryIndex d₀ d₁ T → ℤ) (σ : Fin n → ℕ) :
    ι₀ (coeffValue h X E P p s σ) = (∏ v, ((σ v)! : ℂ)) *
      mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ := by
  rw [mvTaylorCoeff_auxiliaryFunction, mul_sum, coeffValue, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  have hV (v : Fin n) : ∑ k ∈ range (σ v + 1),
      (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : ℂ) *
        ι₀ (P v) ^ (auxiliaryExponent h a.1 v - k) *
          (∑ i, ((a.2 i : ℕ) : ℂ) * x i v) ^ (σ v - k) =
      ((σ v)! : ℂ) * ∑ k ∈ range (σ v + 1), ((auxiliaryExponent h a.1 v).choose k : ℂ) *
        (∑ j, s j • y j) v ^ (auxiliaryExponent h a.1 v - k) *
          (auxiliaryFrequency x a.2 v ^ (σ v - k) / (σ v - k)!) := by
    rw [factorial_mul_sum_choose_mul_pow, auxiliaryFrequency_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    obtain hv | hv := lt_or_ge (v : ℕ) d₀
    · rw [hP v hv]
    · rw [auxiliaryExponent_eq_zero_of_le h _ hv, Nat.zero_sub, pow_zero, pow_zero]
  simp only [map_mul, map_intCast, map_prod, map_pow, hE, map_sum, map_natCast, hX, hV,
    prod_mul_distrib, cexp_sum_auxiliaryFrequency_mul]
  ring

/-! ### The size of the Taylor coefficients at `s · y` -/

section Size

variable [NumberField K] {δ : ℕ} {G : ℝ}

/-- The sum that bounds the house of one coordinate factor of a Taylor coefficient. -/
private theorem sum_choose_mul_descFactorial_mul_pow_le {τ σ M : ℕ} {B W : ℝ} (hB : 0 ≤ B)
    (hW : 1 ≤ W) (hσ : σ ≤ M) :
    ∑ k ∈ range (σ + 1), ((τ.choose k * σ.descFactorial k * δ ^ (2 * k) : ℕ) : ℝ) *
        (B ^ (τ - k) * W ^ (σ - k)) ≤ ((δ : ℝ) ^ 2 * M + B) ^ τ * W ^ σ := by
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hterm : ∀ k ∈ range (σ + 1), ((τ.choose k * σ.descFactorial k * δ ^ (2 * k) : ℕ) : ℝ) *
      (B ^ (τ - k) * W ^ (σ - k)) ≤ ((δ : ℝ) ^ 2 * M) ^ k * B ^ (τ - k) * τ.choose k * W ^ σ := by
    intro k _
    have hdesc : (σ.descFactorial k : ℝ) ≤ (M : ℝ) ^ k := mod_cast
      (Nat.descFactorial_le_pow σ k).trans (Nat.pow_le_pow_left hσ k)
    have hWk : W ^ (σ - k) ≤ W ^ σ := pow_le_pow_right₀ hW (Nat.sub_le σ k)
    push_cast
    calc (τ.choose k : ℝ) * σ.descFactorial k * (δ : ℝ) ^ (2 * k) * (B ^ (τ - k) * W ^ (σ - k))
        ≤ (τ.choose k : ℝ) * (M : ℝ) ^ k * (δ : ℝ) ^ (2 * k) * (B ^ (τ - k) * W ^ σ) := by
          gcongr
      _ = _ := by ring
  have hzero : ∀ k ∈ range (σ + 1),
      ((δ : ℝ) ^ 2 * M) ^ k * B ^ (τ - k) * τ.choose k ≠ 0 → k ≤ τ := fun k _ hk ↦ by
    by_contra hkτ
    exact hk (by simp [Nat.choose_eq_zero_of_lt (not_le.1 hkτ)])
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_mul, add_pow, ← sum_filter_of_ne hzero]
  refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
    fun _ _ _ ↦ by positivity) (pow_nonneg hW₀ σ)
  simp only [mem_filter, mem_range] at hk ⊢
  omega

/-- One coordinate factor of a Taylor coefficient: if `δ ξ` and `δ w` are algebraic integers of
houses at most `B` and `W`, then `δ ^ (τ + σ)` clears the denominator of the factor of order `σ`
for the exponent `τ`, and the house of the product is at most `(δ² M + B) ^ τ W ^ σ` for
`σ ≤ M`. -/
private theorem isIntegral_house_coordFactor_le {ξ w : K} {B W : ℝ}
    (hξ : IsIntegral ℤ ((δ : K) * ξ) ∧ NumberField.house ((δ : K) * ξ) ≤ B)
    (hw : IsIntegral ℤ ((δ : K) * w) ∧ NumberField.house ((δ : K) * w) ≤ W) (hW : 1 ≤ W) (τ : ℕ)
    {σ M : ℕ} (hσ : σ ≤ M) :
    IsIntegral ℤ ((δ : K) ^ (τ + σ) * ∑ k ∈ range (σ + 1),
        ((τ.choose k * σ.descFactorial k : ℕ) : K) * ξ ^ (τ - k) * w ^ (σ - k)) ∧
      NumberField.house ((δ : K) ^ (τ + σ) * ∑ k ∈ range (σ + 1),
        ((τ.choose k * σ.descFactorial k : ℕ) : K) * ξ ^ (τ - k) * w ^ (σ - k)) ≤
        ((δ : ℝ) ^ 2 * M + B) ^ τ * W ^ σ := by
  have hB : 0 ≤ B := (NumberField.house_nonneg _).trans hξ.2
  have hterm : ∀ k ∈ range (σ + 1), (δ : K) ^ (τ + σ) *
      (((τ.choose k * σ.descFactorial k : ℕ) : K) * ξ ^ (τ - k) * w ^ (σ - k)) =
        ((τ.choose k * σ.descFactorial k * δ ^ (2 * k) : ℕ) : K) *
          (((δ : K) * ξ) ^ (τ - k) * ((δ : K) * w) ^ (σ - k)) := by
    intro k hk
    obtain hkτ | hkτ := le_or_gt k τ
    · have hτ : τ + σ = 2 * k + (τ - k) + (σ - k) := by
        have := Nat.lt_succ_iff.1 (mem_range.1 hk)
        omega
      rw [hτ]
      push_cast
      ring
    · simp [Nat.choose_eq_zero_of_lt hkτ]
  refine ⟨IsIntegral.pow_mul_sum fun k hk ↦ ?_,
    (NumberField.house_pow_mul_sum_le fun k hk ↦ ?_).trans
      (sum_choose_mul_descFactorial_mul_pow_le hB hW hσ)⟩
  · rw [hterm k hk]
    exact (isIntegral_natCast _).mul ((hξ.1.pow _).mul (hw.1.pow _))
  · rw [hterm k hk, NumberField.house_nat_mul]
    exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le_of_le
      (NumberField.house_pow_le_of_le hξ.2 _) (NumberField.house_pow_le_of_le hw.2 _))
      (Nat.cast_nonneg _)

/-- A frequency coordinate `∑ i, t i * X i v` with `t i ≤ T` has denominator `δ` and house at most
`d₁ T G + 1`. -/
private theorem isIntegral_house_frequency_le {X : Fin d₁ → Fin n → K}
    (hX : ∀ i v, IsIntegral ℤ ((δ : K) * X i v) ∧ NumberField.house ((δ : K) * X i v) ≤ G)
    (t : Fin d₁ → Fin (T + 1)) (v : Fin n) :
    IsIntegral ℤ ((δ : K) * ∑ i, ((t i : ℕ) : K) * X i v) ∧
      NumberField.house ((δ : K) * ∑ i, ((t i : ℕ) : K) * X i v) ≤ d₁ * T * G + 1 := by
  have hterm (i : Fin d₁) : (δ : K) * (((t i : ℕ) : K) * X i v) =
      ((t i : ℕ) : K) * ((δ : K) * X i v) := mul_left_comm _ _ _
  simp only [mul_sum, hterm]
  refine ⟨IsIntegral.sum _ fun i _ ↦ (isIntegral_natCast _).mul (hX i v).1,
    (NumberField.house_sum_le_sum_house _ _).trans ?_⟩
  calc ∑ i, NumberField.house (((t i : ℕ) : K) * ((δ : K) * X i v)) ≤ ∑ _i : Fin d₁, (T : ℝ) * G :=
        sum_le_sum fun i _ ↦ by
          rw [NumberField.house_nat_mul]
          exact mul_le_mul (mod_cast Nat.lt_succ_iff.1 (t i).isLt) (hX i v).2
            (NumberField.house_nonneg _) T.cast_nonneg
    _ ≤ d₁ * T * G + 1 := by simp [mul_assoc]

/-- The product of the powers of the `E i j` in a Taylor coefficient at `s · y` with `s j ≤ S₁`:
some power `δ ^ e` with `e ≤ d₁ n T S₁` clears its denominator, and the house of the product is
at most `G ^ (d₁ n T S₁)`. -/
private theorem exists_isIntegral_house_prod_pow_le (hG : 1 ≤ G) {E : Fin d₁ → Fin n → K}
    (hE : ∀ i j, IsIntegral ℤ ((δ : K) * E i j) ∧ NumberField.house ((δ : K) * E i j) ≤ G)
    (t : Fin d₁ → Fin (T + 1)) {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S₁) :
    ∃ e ≤ d₁ * n * T * S₁,
      IsIntegral ℤ ((δ : K) ^ e * ∏ i, ∏ j, E i j ^ ((t i : ℕ) * s j)) ∧
        NumberField.house ((δ : K) ^ e * ∏ i, ∏ j, E i j ^ ((t i : ℕ) * s j)) ≤
          G ^ (d₁ * n * T * S₁) := by
  have he : ∑ i, ∑ j, (t i : ℕ) * s j ≤ d₁ * n * T * S₁ :=
    calc ∑ i, ∑ j, (t i : ℕ) * s j ≤ ∑ _i : Fin d₁, ∑ _j : Fin n, T * S₁ :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
            Nat.mul_le_mul (Nat.lt_succ_iff.1 (t i).isLt) (hs j)
      _ = d₁ * n * T * S₁ := by simp [mul_assoc]
  have hpow (i : Fin d₁) (j : Fin n) : (δ : K) ^ ((t i : ℕ) * s j) * E i j ^ ((t i : ℕ) * s j) =
      ((δ : K) * E i j) ^ ((t i : ℕ) * s j) := (mul_pow _ _ _).symm
  refine ⟨∑ i, ∑ j, (t i : ℕ) * s j, he,
    IsIntegral.pow_sum_mul_prod fun i _ ↦ IsIntegral.pow_sum_mul_prod fun j _ ↦ ?_,
    (NumberField.house_pow_sum_mul_prod_le (H := fun i ↦ ∏ j, G ^ ((t i : ℕ) * s j)) fun i _ ↦
      NumberField.house_pow_sum_mul_prod_le (H := fun j ↦ G ^ ((t i : ℕ) * s j))
        fun j _ ↦ ?_).trans ?_⟩
  · rw [hpow]
    exact (hE i j).1.pow _
  · rw [hpow]
    exact NumberField.house_pow_le_of_le (hE i j).2 _
  · simp only [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ hG he

/-- The product over the coordinates of the factors of a Taylor coefficient of order `σ` at a point
with coordinates `P v` of denominator `δ` and house at most `B`: some power `δ ^ e` with
`e ≤ d₀ T + |σ|` clears its denominator, and the house of the product is at most
`(δ² |σ| + B + 1) ^ (d₀ T) (d₁ T G + 1) ^ |σ|`. -/
private theorem exists_isIntegral_house_prod_coordFactor_le (h : d₀ ≤ n)
    {X : Fin d₁ → Fin n → K} {P : Fin n → K} {B : ℝ}
    (hX : ∀ i v, IsIntegral ℤ ((δ : K) * X i v) ∧ NumberField.house ((δ : K) * X i v) ≤ G)
    (hP : ∀ v, IsIntegral ℤ ((δ : K) * P v) ∧ NumberField.house ((δ : K) * P v) ≤ B)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (a : AuxiliaryIndex d₀ d₁ T) (σ : Fin n → ℕ) :
    ∃ e ≤ d₀ * T + ∑ v, σ v,
      IsIntegral ℤ ((δ : K) ^ e * ∏ v, ∑ k ∈ range (σ v + 1),
        (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : K) *
          P v ^ (auxiliaryExponent h a.1 v - k) * (∑ i, ((a.2 i : ℕ) : K) * X i v) ^ (σ v - k)) ∧
        NumberField.house ((δ : K) ^ e * ∏ v, ∑ k ∈ range (σ v + 1),
          (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : K) *
            P v ^ (auxiliaryExponent h a.1 v - k) *
              (∑ i, ((a.2 i : ℕ) : K) * X i v) ^ (σ v - k)) ≤
          ((δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + B + 1) ^ (d₀ * T) *
            (d₁ * T * G + 1) ^ ∑ v, σ v := by
  have hW : (1 : ℝ) ≤ d₁ * T * G + 1 := le_add_of_nonneg_left (by positivity)
  have hfac (v : Fin n) := isIntegral_house_coordFactor_le (hP v)
    (isIntegral_house_frequency_le hX a.2 v) hW (auxiliaryExponent h a.1 v)
    (single_le_sum (fun w _ ↦ Nat.zero_le (σ w)) (mem_univ v))
  refine ⟨∑ v, (auxiliaryExponent h a.1 v + σ v), ?_,
    IsIntegral.pow_sum_mul_prod fun v _ ↦ (hfac v).1,
    (NumberField.house_pow_sum_mul_prod_le fun v _ ↦ (hfac v).2).trans ?_⟩
  · rw [sum_add_distrib]
    exact Nat.add_le_add_right (sum_auxiliaryExponent_le h a.1) _
  · rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
    have h₁ : (1 : ℝ) ≤ (δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + B + 1 :=
      le_add_of_nonneg_left (by positivity)
    have h₂ : (δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + B ≤ (δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + B + 1 :=
      le_add_of_nonneg_right zero_le_one
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) h₂ _).trans
      (pow_le_pow_right₀ h₁ (sum_auxiliaryExponent_le h a.1))) (by positivity)

/-- One term of `coeffValue`: `δ ^ a (M)` clears its denominator, and the house of the product is
at most `H (M)` divided by the number of terms. -/
private theorem isIntegral_house_coeffValue_term_le (h : d₀ ≤ n) (hδ : 1 ≤ δ) (hG : 1 ≤ G)
    {X E : Fin d₁ → Fin n → K} {P : Fin n → K}
    (hX : ∀ i v, IsIntegral ℤ ((δ : K) * X i v) ∧ NumberField.house ((δ : K) * X i v) ≤ G)
    (hE : ∀ i j, IsIntegral ℤ ((δ : K) * E i j) ∧ NumberField.house ((δ : K) * E i j) ≤ G)
    (hP : ∀ v, IsIntegral ℤ ((δ : K) * P v) ∧ NumberField.house ((δ : K) * P v) ≤ n * S₁ * G)
    {p : AuxiliaryIndex d₀ d₁ T → ℤ} {N : ℝ} (hp : ∀ a, |(p a : ℝ)| ≤ Real.exp N)
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S₁) (σ : Fin n → ℕ) (a : AuxiliaryIndex d₀ d₁ T) :
    IsIntegral ℤ ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        ((p a : K) * ((∏ i, ∏ j, E i j ^ ((a.2 i : ℕ) * s j)) * ∏ v, ∑ k ∈ range (σ v + 1),
          (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : K) *
            P v ^ (auxiliaryExponent h a.1 v - k) *
              (∑ i, ((a.2 i : ℕ) : K) * X i v) ^ (σ v - k)))) ∧
      NumberField.house ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        ((p a : K) * ((∏ i, ∏ j, E i j ^ ((a.2 i : ℕ) * s j)) * ∏ v, ∑ k ∈ range (σ v + 1),
          (((auxiliaryExponent h a.1 v).choose k * (σ v).descFactorial k : ℕ) : K) *
            P v ^ (auxiliaryExponent h a.1 v - k) *
              (∑ i, ((a.2 i : ℕ) : K) * X i v) ^ (σ v - k)))) ≤
        (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) * Real.exp N *
          ((δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + n * S₁ * G + 1) ^ (d₀ * T) *
            (d₁ * T * G + 1) ^ (∑ v, σ v) * G ^ (d₁ * n * T * S₁) := by
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hδ' : (1 : ℝ) ≤ δ := mod_cast hδ
  obtain ⟨e₁, he₁, hE₁, hE₂⟩ := exists_isIntegral_house_prod_pow_le hG hE a.2 hs
  obtain ⟨e₂, he₂, hV₁, hV₂⟩ := exists_isIntegral_house_prod_coordFactor_le h hX hP hG₀
    (by positivity) a σ
  have he : e₁ + e₂ ≤ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) := by
    rw [auxiliaryDenomExponent_def]
    omega
  have hpa : NumberField.house (p a : K) ≤ Real.exp N := by
    rw [NumberField.house_intCast]
    exact mod_cast hp a
  have hpow : (δ : ℝ) ^ (auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) - (e₁ + e₂)) ≤
      (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) :=
    pow_le_pow_right₀ hδ' (Nat.sub_le _ _)
  rw [mul_left_comm]
  refine ⟨(isIntegral_intCast _).mul
      ((hE₁.pow_add_mul_mul hV₁).pow_mul_of_le (isIntegral_natCast _) he),
    (NumberField.house_mul_le_of_le hpa (NumberField.house_natCast_pow_mul_le_of_le he le_rfl
      (NumberField.house_pow_add_mul_mul_le hE₂ hV₂))).trans ?_⟩
  calc Real.exp N * ((δ : ℝ) ^ (auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) - (e₁ + e₂)) *
        (G ^ (d₁ * n * T * S₁) * (((δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + n * S₁ * G + 1) ^ (d₀ * T) *
          (d₁ * T * G + 1) ^ ∑ v, σ v)))
      ≤ Real.exp N * ((δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        (G ^ (d₁ * n * T * S₁) * (((δ : ℝ) ^ 2 * (∑ v, σ v : ℕ) + n * S₁ * G + 1) ^ (d₀ * T) *
          (d₁ * T * G + 1) ^ ∑ v, σ v))) := by
        gcongr
    _ = _ := by ring

/-- **The size of `coeffValue`.** If the data have denominator `δ` and houses at most `G`, then
`δ ^ a (M)` clears the denominator of `coeffValue`, and the house of the product is at most
`H (M)`, where `M` is the total degree of `σ`. -/
private theorem isIntegral_house_coeffValue_le (h : d₀ ≤ n) (hδ : 1 ≤ δ) (hG : 1 ≤ G)
    {X E : Fin d₁ → Fin n → K} {P : Fin n → K}
    (hX : ∀ i v, IsIntegral ℤ ((δ : K) * X i v) ∧ NumberField.house ((δ : K) * X i v) ≤ G)
    (hE : ∀ i j, IsIntegral ℤ ((δ : K) * E i j) ∧ NumberField.house ((δ : K) * E i j) ≤ G)
    (hP : ∀ v, IsIntegral ℤ ((δ : K) * P v) ∧ NumberField.house ((δ : K) * P v) ≤ n * S₁ * G)
    {p : AuxiliaryIndex d₀ d₁ T → ℤ} {N : ℝ} (hp : ∀ a, |(p a : ℝ)| ≤ Real.exp N)
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S₁) (σ : Fin n → ℕ) :
    IsIntegral ℤ ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        coeffValue h X E P p s σ) ∧
      NumberField.house ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        coeffValue h X E P p s σ) ≤ auxiliaryHouseBound n d₀ d₁ T S₁ δ G N (∑ v, σ v) := by
  have hterm := isIntegral_house_coeffValue_term_le h hδ hG hX hE hP hp hs σ
  rw [coeffValue]
  refine ⟨IsIntegral.pow_mul_sum fun a _ ↦ (hterm a).1,
    (NumberField.house_pow_mul_sum_le fun a _ ↦ (hterm a).2).trans_eq ?_⟩
  rw [sum_const, card_univ, card_auxiliaryIndex, nsmul_eq_mul, auxiliaryHouseBound_def]
  push_cast
  ring

/-- **The Taylor coefficients at `s · y` are algebraic, of explicit size.** Let the coordinates
of the `x i`, the first `d₀` coordinates of the `y j` and the numbers `exp (x i · y j)` be the
images under `ι₀ : K →+* ℂ` of elements of a number field `K` whose multiples by `δ ≥ 1` are
algebraic integers of house at most `G ≥ 1`. For integers `p a` of absolute value at most
`exp N`, for `s j ≤ S₁` and for `σ` of total degree `M`, the number
`σ! · mvTaylorCoeff F (s · y) σ` is `ι₀ θ` for some `θ ∈ K` such that `δ ^ a (M) * θ` is an
algebraic integer of house at most `H (M)`. -/
theorem exists_map_eq_factorial_mul_mvTaylorCoeff_auxiliaryFunction (ι₀ : K →+* ℂ) (h : d₀ ≤ n)
    {x : Fin d₁ → Fin n → ℂ} {y : Fin n → Fin n → ℂ} (hδ : 1 ≤ δ) (hG : 1 ≤ G)
    (hx : ∀ i v, ∃ X : K, ι₀ X = x i v ∧
      IsIntegral ℤ ((δ : K) * X) ∧ NumberField.house ((δ : K) * X) ≤ G)
    (hy : ∀ j (v : Fin n), (v : ℕ) < d₀ → ∃ Y : K, ι₀ Y = y j v ∧
      IsIntegral ℤ ((δ : K) * Y) ∧ NumberField.house ((δ : K) * Y) ≤ G)
    (he : ∀ i j, ∃ E : K, ι₀ E = Complex.exp (∑ v, x i v * y j v) ∧
      IsIntegral ℤ ((δ : K) * E) ∧ NumberField.house ((δ : K) * E) ≤ G)
    {p : AuxiliaryIndex d₀ d₁ T → ℤ} {N : ℝ} (hp : ∀ a, |(p a : ℝ)| ≤ Real.exp N)
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S₁) (σ : Fin n → ℕ) :
    ∃ θ : K, ι₀ θ = (∏ v, ((σ v)! : ℂ)) *
        mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ ∧
      IsIntegral ℤ ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) * θ) ∧
      NumberField.house ((δ : K) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) * θ) ≤
        auxiliaryHouseBound n d₀ d₁ T S₁ δ G N (∑ v, σ v) := by
  choose X hX hXs using hx
  choose Y hY hYs using hy
  choose E hE hEs using he
  have : 0 ≤ G := zero_le_one.trans hG
  let P : Fin n → K := fun v ↦ if hv : (v : ℕ) < d₀ then ∑ j, (s j : K) * Y j v hv else 0
  have hP (v : Fin n) (hv : (v : ℕ) < d₀) : ι₀ (P v) = (∑ j, s j • y j) v := by
    simp [P, hv, hY]
  have hPs (v : Fin n) :
      IsIntegral ℤ ((δ : K) * P v) ∧ NumberField.house ((δ : K) * P v) ≤ n * S₁ * G := by
    by_cases hv : (v : ℕ) < d₀
    · have hterm (j : Fin n) : (δ : K) * ((s j : K) * Y j v hv) =
          (s j : K) * ((δ : K) * Y j v hv) := mul_left_comm _ _ _
      simp only [P, hv, ↓reduceDIte, mul_sum, hterm]
      refine ⟨IsIntegral.sum _ fun j _ ↦ (isIntegral_natCast _).mul (hYs j v hv).1,
        (NumberField.house_sum_le_sum_house _ _).trans ?_⟩
      calc ∑ j, NumberField.house ((s j : K) * ((δ : K) * Y j v hv)) ≤ ∑ _j : Fin n, (S₁ : ℝ) * G :=
            sum_le_sum fun j _ ↦ by
              rw [NumberField.house_nat_mul]
              exact mul_le_mul (mod_cast hs j) (hYs j v hv).2 (NumberField.house_nonneg _)
                S₁.cast_nonneg
        _ = n * S₁ * G := by simp [mul_assoc]
    · simp only [P, hv, ↓reduceDIte, mul_zero]
      refine ⟨isIntegral_zero, ?_⟩
      rw [show NumberField.house (0 : K) = 0 by simp [NumberField.house]]
      positivity
  exact ⟨coeffValue h X E P p s σ, map_coeffValue ι₀ h hX hE hP p σ,
    isIntegral_house_coeffValue_le h hδ hG hXs hEs hPs hp hs σ⟩

/-- **Liouville's inequality for the Taylor coefficients at `s · y`.** With the data of
`exists_map_eq_factorial_mul_mvTaylorCoeff_auxiliaryFunction`, a nonzero Taylor coefficient `c` of
total degree `M` at `s · y` satisfies `1 ≤ Λ (M) * ‖c‖`, where
`Λ (M) = M ^ M δ ^ a (M) H (M) ^ ([K : ℚ] - 1)`. -/
theorem one_le_auxiliaryLiouvilleBound_mul_norm_mvTaylorCoeff (ι₀ : K →+* ℂ) (h : d₀ ≤ n)
    {x : Fin d₁ → Fin n → ℂ} {y : Fin n → Fin n → ℂ} (hδ : 1 ≤ δ) (hG : 1 ≤ G)
    (hx : ∀ i v, ∃ X : K, ι₀ X = x i v ∧
      IsIntegral ℤ ((δ : K) * X) ∧ NumberField.house ((δ : K) * X) ≤ G)
    (hy : ∀ j (v : Fin n), (v : ℕ) < d₀ → ∃ Y : K, ι₀ Y = y j v ∧
      IsIntegral ℤ ((δ : K) * Y) ∧ NumberField.house ((δ : K) * Y) ≤ G)
    (he : ∀ i j, ∃ E : K, ι₀ E = Complex.exp (∑ v, x i v * y j v) ∧
      IsIntegral ℤ ((δ : K) * E) ∧ NumberField.house ((δ : K) * E) ≤ G)
    {p : AuxiliaryIndex d₀ d₁ T → ℤ} {N : ℝ} (hp : ∀ a, |(p a : ℝ)| ≤ Real.exp N)
    {s : Fin n → ℕ} (hs : ∀ j, s j ≤ S₁) {σ : Fin n → ℕ}
    (hne : mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ ≠ 0) :
    1 ≤ auxiliaryLiouvilleBound n d₀ d₁ T S₁ δ G N (Module.finrank ℚ K) (∑ v, σ v) *
      ‖mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ‖ := by
  obtain ⟨θ, hθ, hint, hhouse⟩ :=
    exists_map_eq_factorial_mul_mvTaylorCoeff_auxiliaryFunction ι₀ h hδ hG hx hy he hp hs σ
  have hfac : (∏ v, ((σ v)! : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun v _ ↦ mod_cast (Nat.factorial_pos _).ne'
  have hθ₀ : θ ≠ 0 := fun h0 ↦ mul_ne_zero hfac hne (by rw [← hθ, h0, map_zero])
  have hδ₀ : (δ : K) ≠ 0 := mod_cast (Nat.one_le_iff_ne_zero.1 hδ)
  have hL := one_le_pow_mul_norm_embedding_mul_pow hδ₀ hθ₀ hint hhouse ι₀
  have hfac_le : ‖∏ v, ((σ v)! : ℂ)‖ ≤ ((∑ v, σ v : ℕ) : ℝ) ^ ∑ v, σ v := by
    rw [← Nat.cast_prod, Complex.norm_natCast]
    exact mod_cast Nat.prod_factorial_le_sum_pow_sum univ σ
  rw [hθ, norm_mul, map_natCast, Complex.norm_natCast] at hL
  refine hL.trans ?_
  rw [auxiliaryLiouvilleBound_def]
  have hH₀ := auxiliaryHouseBound_nonneg n d₀ d₁ T S₁ δ (zero_le_one.trans hG) N (∑ v, σ v)
  calc (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) * (‖∏ v, ((σ v)! : ℂ)‖ *
        ‖mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ‖) *
          auxiliaryHouseBound n d₀ d₁ T S₁ δ G N (∑ v, σ v) ^ (Module.finrank ℚ K - 1)
      ≤ (δ : ℝ) ^ auxiliaryDenomExponent n d₀ d₁ T S₁ (∑ v, σ v) *
        (((∑ v, σ v : ℕ) : ℝ) ^ (∑ v, σ v) *
          ‖mvTaylorCoeff (auxiliaryFunction h x fun a ↦ (p a : ℂ)) (∑ j, s j • y j) σ‖) *
            auxiliaryHouseBound n d₀ d₁ T S₁ δ G N (∑ v, σ v) ^ (Module.finrank ℚ K - 1) := by
        gcongr
    _ = _ := by ring

end Size

end TauCeti.SchneiderLang
